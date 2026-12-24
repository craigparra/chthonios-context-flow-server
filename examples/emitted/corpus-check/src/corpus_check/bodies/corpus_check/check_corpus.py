# Made once by flow emit, and never written again. This file is yours: write the body of check-corpus here.
from __future__ import annotations

from ...types import CheckCorpusInput, CheckCorpusOutput


def check_corpus(input: CheckCorpusInput) -> CheckCorpusOutput | None:
    """The effect node check-corpus of corpus-check. Return None when there is no answer.

    Directions, from the binding corpus-check-python:
    - flow-bind-py:standard-library-only: Write the body with Python's standard library alone. Use nothing that has to be installed.
    """
    raise NotImplementedError("check-corpus of corpus-check has no body yet")
