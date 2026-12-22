"""Tests for the flow service's Route template and its rendering. From the repository root:
.venv/bin/python -I deploy/test_render.py"""
import re
import subprocess
import unittest
from pathlib import Path

import yaml

HERE = Path(__file__).resolve().parent
IDS = ["flow-events-forward", "flow-events-topic", "flow-verbs"]


def walk(value, key):
    """Every value under `key`, anywhere inside `value`."""
    if isinstance(value, dict):
        for k, v in value.items():
            if k == key:
                yield v
            yield from walk(v, key)
    elif isinstance(value, list):
        for v in value:
            yield from walk(v, key)


class RenderTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.text = subprocess.run([str(HERE / "render.sh"), str(HERE / "standalone.env")], check=True, capture_output=True, text=True).stdout
        cls.resources = [d for d in yaml.safe_load_all(cls.text) if d]
        cls.routes = {r["route"]["id"]: r["route"] for d in cls.resources for r in d["spec"]["definition"]}

    def test_no_variable_is_left_and_the_routes_own_expressions_survive(self):
        self.assertNotRegex(self.text, r"\$\{?FLOW_")
        self.assertIn("${header[x-chth-iac-event-verb]}", self.text)
        self.assertIn("${body}", self.text)

    def test_one_route_in_each_resource_named_by_its_id(self):
        # Chthonios finds, replaces and removes a Route's Camel route by spec.id.
        self.assertEqual(sorted(d["metadata"]["name"] for d in self.resources), IDS)
        for d in self.resources:
            self.assertEqual((d["apiVersion"], d["kind"], d["metadata"]["namespace"]), ("iac.chthonios.org/v1", "Route", "flow"))
            self.assertEqual(len(d["spec"]["definition"]), 1)
            self.assertEqual({d["metadata"]["name"], d["spec"]["id"], d["spec"]["definition"][0]["route"]["id"]}, {d["metadata"]["name"]})

    def test_the_endpoints(self):
        topic, forward, verbs = (self.routes[i] for i in ("flow-events-topic", "flow-events-forward", "flow-verbs"))
        self.assertEqual(topic["from"]["uri"], "disruptor:PRIVILEGED.TOPIC.SERVICE.IAC.V1.EVENT?multipleConsumers=true")
        self.assertEqual({t["uri"] for t in walk(topic, "to")}, {"seda:FLOW.EVENTS.V1"})
        self.assertEqual(forward["from"]["uri"], "seda:FLOW.EVENTS.V1")
        self.assertEqual([t["uri"] for t in walk(forward, "to")], ["http://flow:8000/events?httpMethod=POST"])
        self.assertEqual(verbs["from"]["uri"], "direct:flow-verbs")
        self.assertEqual([t["uri"] for t in walk(verbs, "to")], ["http://flow:8000/verbs?httpMethod=POST&bridgeEndpoint=true"])

    def test_the_topic_route_passes_writes_of_the_parts_of_a_flow(self):
        rules = list(walk(self.routes["flow-events-topic"], "simple"))
        self.assertIn("${header[x-chth-iac-event-verb]} in 'create,update,patch,delete'", rules)
        parts = [r for r in rules if "flow.chthonios.org/v1" in r]
        self.assertEqual(len(parts), 1)
        kinds = re.search(r"event-kind]} in '([^']*)'", parts[0]).group(1)
        self.assertEqual(kinds.split(","), ["Flow", "Node", "Edge", "Proof"])
        statements = [r for r in rules if "'Statement'" in r]
        self.assertEqual(len(statements), 1)
        self.assertIn("'context.chthonios.org/v1'", statements[0])
        self.assertIn('${body} contains \'"kind":"Flow"\'', statements[0])

    def test_no_route_passes_a_flow_check(self):
        for route in self.routes.values():
            for rule in walk(route, "simple"):
                self.assertNotIn("FlowCheck", rule)

    def test_every_route_removes_who_called(self):
        for name, route in self.routes.items():
            with self.subTest(name):
                self.assertIn("x-chth-iam*", [r["pattern"] for r in walk(route, "removeHeaders")])

    def test_the_event_headers_reach_the_service(self):
        for route in self.routes.values():
            for r in walk(route, "removeHeaders"):
                self.assertFalse("x-chth-iac-event-verb".startswith(r["pattern"].rstrip("*")), r["pattern"])


if __name__ == "__main__":
    unittest.main()
