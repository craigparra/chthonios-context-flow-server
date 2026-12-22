"""Waits for quiet: a burst of events about one namespace becomes one check, `delay` seconds after the last."""

from __future__ import annotations

import logging
import threading
import time
from collections.abc import Callable

log = logging.getLogger("flow.worker")


class Debouncer:
    def __init__(self, delay: float, handle: Callable[[str], object]):
        self.delay, self.handle = delay, handle
        self._due: dict[str, float] = {}
        self._lock = threading.Lock()
        self._stop = threading.Event()
        self._thread: threading.Thread | None = None

    def add(self, namespace: str) -> None:
        with self._lock:
            self._due[namespace] = time.monotonic() + self.delay

    def pending(self) -> int:
        with self._lock:
            return len(self._due)

    def _take(self, everything: bool) -> list[str]:
        now = time.monotonic()
        with self._lock:
            ready = [ns for ns, due in self._due.items() if everything or due <= now]
            for ns in ready:
                del self._due[ns]
            return ready

    def _run(self, namespaces: list[str]) -> None:
        for ns in namespaces:
            try:
                self.handle(ns)
            except Exception:
                log.exception("checking %s failed; the check verb repairs it", ns)

    def flush(self) -> None:
        self._run(self._take(everything=True))

    def start(self) -> None:
        if self._thread:
            return
        self._stop.clear()

        def loop():
            while not self._stop.wait(min(0.1, max(self.delay / 2, 0.01))):
                self._run(self._take(everything=False))

        self._thread = threading.Thread(target=loop, name="flow-debouncer", daemon=True)
        self._thread.start()

    def stop(self) -> None:
        self._stop.set()
        if self._thread:
            self._thread.join(timeout=5)
            self._thread = None
