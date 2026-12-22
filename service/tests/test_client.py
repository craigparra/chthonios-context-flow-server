import httpx
import pytest
import yaml

from flow_service.client import PAGE, Chthonios

API = "flow.chthonios.org/v1"


def client(handler):
    return Chthonios("http://chthonios/iac/", http=httpx.Client(transport=httpx.MockTransport(handler)))


def pages(total, size, says_continue):
    """A server that holds `total` items and gives at most `size` at a time."""
    asked = []

    def handler(request):
        offset, limit = int(request.url.params["offset"]), int(request.url.params["limit"])
        asked.append(offset)
        items = list(range(total))[offset:offset + min(size, limit)]
        meta = {"continue": offset + len(items) < total} if says_continue else {}
        return httpx.Response(200, json={"metadata": meta, "spec": {"items": items}})

    return handler, asked


def test_list_goes_on_while_the_server_says_continue_even_after_a_short_page():
    handler, asked = pages(total=25, size=10, says_continue=True)
    assert client(handler).list(API, "ns", "Node") == list(range(25))
    assert asked == [0, 10, 20]


def test_list_goes_on_after_a_full_page_when_the_server_says_nothing():
    handler, asked = pages(total=PAGE + 1, size=PAGE, says_continue=False)
    assert len(client(handler).list(API, "ns", "Node")) == PAGE + 1
    assert asked == [0, PAGE]


def test_list_stops_at_an_empty_page_whatever_the_server_says():
    def handler(request):
        return httpx.Response(200, json={"metadata": {"continue": True}, "spec": {"items": []}})
    assert client(handler).list(API, "ns", "Node") == []


def test_list_fails_when_the_server_does():
    with pytest.raises(httpx.HTTPStatusError):
        client(lambda r: httpx.Response(500)).list(API, "ns", "Node")


def test_requests_name_the_api_version_and_quote_names():
    seen = []

    def handler(request):
        seen.append((request.method, request.url.raw_path.decode()))
        return httpx.Response(200, json={"kind": "Flow"})
    c = client(handler)
    c.get(API, "ns", "Flow", "a/b")
    c.delete(API, "ns", "FlowCheck", "x-check")
    assert seen == [("GET", "/iac/namespaces/ns/Flow/a%2Fb?apiVersion=flow.chthonios.org%2Fv1"),
                    ("DELETE", "/iac/namespaces/ns/FlowCheck/x-check?apiVersion=flow.chthonios.org%2Fv1")]


def test_a_missing_resource_is_none_and_deleting_one_is_no_failure():
    c = client(lambda r: httpx.Response(404))
    assert c.get(API, "ns", "Flow", "ghost") is None
    c.delete(API, "ns", "Flow", "ghost")


def test_apply_posts_yaml_and_fails_when_refused():
    bodies = []

    def handler(request):
        bodies.append(request.content.decode())
        return httpx.Response(400 if len(bodies) > 1 else 200, json={})
    c = client(handler)
    docs = [{"kind": "FlowCheck", "metadata": {"name": "é"}, "text": "1e3"}, {"kind": "FlowCheck", "text": "a: b\n- c"}]
    c.apply(docs)
    assert list(yaml.safe_load_all(bodies[0])) == docs
    assert '"1e3"' in bodies[0], "text is always quoted, because YAML readers differ on what is a number"
    with pytest.raises(httpx.HTTPStatusError):
        c.apply([{"kind": "FlowCheck"}])
