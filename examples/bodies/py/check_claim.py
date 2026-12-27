# A body for check-claim of check-item, written by hand to try the judge with. It passes every example in
# examples/examples/check-claim.json. The rule is made up: a claim's number, divided by three, decides its verdict.
# It doesn't name its output's type, which the generator calls by the first node that has it: a stored flow gives its
# nodes in another order than the file does, and so another name.
from __future__ import annotations

from ...types import ClaimValue, Failed, Failed2, Failed2Value, Judged, JudgedValue, Passed, Unsure


def check_claim(input: ClaimValue):
    if input.id == "":
        return Failed2(Failed2Value("no claim id"))
    if not input.id.startswith("claim-"):
        return Failed2(Failed2Value("not a claim: " + input.id))
    number = input.id.removeprefix("claim-")
    if not (number.isascii() and number.isdigit()):
        return None
    rest = int(number) % 3
    if rest == 1:
        return Judged(JudgedValue(Passed()))
    if rest == 2:
        return Judged(JudgedValue(Failed()))
    return Judged(JudgedValue(Unsure()))
