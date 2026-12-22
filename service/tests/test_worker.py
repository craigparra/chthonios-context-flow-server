import threading
import time

from flow_service.worker import Debouncer


def test_a_burst_for_one_namespace_is_one_call():
    calls, done = [], threading.Event()
    d = Debouncer(0.1, lambda ns: (calls.append(ns), done.set()))
    d.start()
    for _ in range(39):
        d.add("context-flows")
    assert d.pending() == 1
    assert done.wait(5)
    time.sleep(0.3)
    d.stop()
    assert calls == ["context-flows"]


def test_each_namespace_is_called():
    calls = []
    d = Debouncer(60, calls.append)
    d.add("a"), d.add("b"), d.add("a")
    d.flush()
    assert sorted(calls) == ["a", "b"] and d.pending() == 0


def test_a_failure_is_logged_and_the_next_event_still_works(caplog):
    done = threading.Event()

    def handle(ns):
        if ns == "bad":
            raise RuntimeError("chthonios isn't ready")
        done.set()
    d = Debouncer(0.02, handle)
    d.start()
    d.add("bad")
    time.sleep(0.2)
    d.add("good")
    assert done.wait(5)
    d.stop()
    assert "bad" in caplog.text and "chthonios isn't ready" in caplog.text
