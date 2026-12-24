# Made once by flow emit, and never written again. This file is yours: write the body of check-unit here.
from __future__ import annotations

from ...types import CheckClaimOutput, ClaimValue


def check_unit(input: ClaimValue) -> CheckClaimOutput | None:
    """The effect node check-unit of check-item. Return None when there is no answer.

    Directions, from the binding corpus-check-python:
    - flow-bind-py:standard-library-only: Write the body with Python's standard library alone. Use nothing that has to be installed.
    """
    raise NotImplementedError("check-unit of check-item has no body yet")
