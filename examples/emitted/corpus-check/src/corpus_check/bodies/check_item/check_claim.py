# Made once by flow emit, and never written again. This file is yours: write the body of check-claim here.
from __future__ import annotations

from ...types import CheckClaimOutput, ClaimValue


def check_claim(input: ClaimValue) -> CheckClaimOutput | None:
    """The effect node check-claim of check-item. Return None when there is no answer.

    Directions, from the binding corpus-check-python:
    - flow-bind-py:standard-library-only: Write the body with Python's standard library alone. Use nothing that has to be installed.
    - flow-bind-py:no-network: The body opens no network connection of any kind and looks up no host name. Whatever it needs from outside arrives in its input.
    """
    raise NotImplementedError("check-claim of check-item has no body yet")
