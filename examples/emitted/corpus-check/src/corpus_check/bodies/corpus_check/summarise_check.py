# Made once by flow emit, and never written again. This file is yours: write the body of summarise-check here.
from __future__ import annotations

from ...types import SummariseCheckOutput, SummariseValue


def summarise_check(input: SummariseValue) -> SummariseCheckOutput | None:
    """The effect node summarise-check of corpus-check. Return None when there is no answer.

    Directions, from the binding corpus-check-python:
    - flow-bind-py:standard-library-only: Write the body with Python's standard library alone. Use nothing that has to be installed.
    - flow-bind-py:idempotent: Running the body twice with one input leaves the world as running it once does, and gives the same output both times.
    """
    raise NotImplementedError("summarise-check of corpus-check has no body yet")
