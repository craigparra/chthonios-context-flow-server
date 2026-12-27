"""Breaks each judged body in small ways, one at a time, and runs the examples on each.

A break that every example still passes is a survivor: the examples don't tell that body from the right one. It works
in a copy of the package and writes nothing here. The last line it prints is {"breaks", "survivors"}, for a judge.
With FLOW_JUDGE_ONLY, a judged node as <flow>/<node>, it breaks that node's body alone.
"""
import ast
import copy
import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
# Each node that has examples, as <flow>/<node>, and its body file. Nothing else is broken.
BODIES = [
__BODIES__
]
ONLY = os.environ.get("FLOW_JUDGE_ONLY")
if ONLY:
    BODIES = [body for body in BODIES if body[0] == ONLY]
SECONDS = 30

COMPARE = {ast.Eq: ast.NotEq, ast.NotEq: ast.Eq, ast.Lt: ast.GtE, ast.GtE: ast.Lt, ast.Gt: ast.LtE, ast.LtE: ast.Gt,
           ast.Is: ast.IsNot, ast.IsNot: ast.Is, ast.In: ast.NotIn, ast.NotIn: ast.In}
ARITHMETIC = {ast.Add: ast.Sub, ast.Sub: ast.Add, ast.Mult: ast.Add, ast.FloorDiv: ast.Mult, ast.Mod: ast.FloorDiv}
SIGN = {ast.Eq: "==", ast.NotEq: "!=", ast.Lt: "<", ast.GtE: ">=", ast.Gt: ">", ast.LtE: "<=", ast.Is: "is", ast.IsNot: "is not",
        ast.In: "in", ast.NotIn: "not in", ast.Add: "+", ast.Sub: "-", ast.Mult: "*", ast.FloorDiv: "//", ast.Mod: "%"}


def _places(tree: ast.AST) -> list:
    """Every node inside a function's statements, without its docstring or annotations, in a fixed order."""
    found, seen = [], set()
    for function in ast.walk(tree):
        if not isinstance(function, (ast.FunctionDef, ast.AsyncFunctionDef)):
            continue
        body = function.body
        if body and isinstance(body[0], ast.Expr) and isinstance(body[0].value, ast.Constant) and isinstance(body[0].value.value, str):
            body = body[1:]
        for statement in body:
            for node in ast.walk(statement):
                if id(node) not in seen and not isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.arguments, ast.arg)):
                    seen.add(id(node))
                    found.append(node)
    return found


def _changes(node: ast.AST) -> list:
    """The ways to break one node: each is what it is called, and what makes it in a copy of the node."""
    out = []
    if isinstance(node, ast.Compare):
        for k, op in enumerate(node.ops):
            if type(op) in COMPARE:
                def swap(n, k=k, to=COMPARE[type(op)]):
                    n.ops[k] = to()
                out.append((f"{SIGN[type(op)]} to {SIGN[COMPARE[type(op)]]}", swap))
    if isinstance(node, ast.BoolOp):
        def flip(n):
            n.op = ast.Or() if isinstance(n.op, ast.And) else ast.And()
        out.append(("and to or" if isinstance(node.op, ast.And) else "or to and", flip))
    if isinstance(node, ast.BinOp) and type(node.op) in ARITHMETIC:
        def other(n, to=ARITHMETIC[type(node.op)]):
            n.op = to()
        out.append((f"{SIGN[type(node.op)]} to {SIGN[ARITHMETIC[type(node.op)]]}", other))
    if isinstance(node, ast.Constant):
        value = node.value
        if isinstance(value, bool):
            out.append((f"{value} to {not value}", lambda n: setattr(n, "value", not n.value)))
        elif isinstance(value, int):
            out.append((f"{value} to {value + 1}", lambda n: setattr(n, "value", n.value + 1)))
        elif isinstance(value, str):
            out.append((f"{value!r} to {'x' if value == '' else ''!r}"[:80], lambda n: setattr(n, "value", "x" if n.value == "" else "")))
    if isinstance(node, (ast.If, ast.While, ast.IfExp)):
        out.append(("the condition to its opposite", lambda n: setattr(n, "test", ast.UnaryOp(op=ast.Not(), operand=n.test))))
    if isinstance(node, ast.Return) and node.value is not None and not (isinstance(node.value, ast.Constant) and node.value.value is None):
        out.append(("the return to None", lambda n: setattr(n, "value", ast.Constant(value=None))))
    return out


def breaks(source: str) -> list:
    """Each break of a body's source: the line, what was changed, and the broken source. They are in order of line."""
    tree = ast.parse(source)
    plain = ast.unparse(tree)
    out = []
    for at, node in enumerate(_places(tree)):
        for k, (change, _) in enumerate(_changes(node)):
            broken = copy.deepcopy(tree)
            target = _places(broken)[at]
            _changes(target)[k][1](target)
            text = ast.unparse(ast.fix_missing_locations(broken))
            if text != plain:
                out.append((getattr(node, "lineno", 0), change, text + "\n"))
    return sorted(out, key=lambda b: b[0])


def _examples(folder: Path) -> dict | None:
    """What the examples give in `folder`, or None when they don't finish or print no result."""
    try:
        done = subprocess.run([sys.executable, "-I", "-B", "tests/examples.py", "examples"], cwd=folder, capture_output=True, text=True, timeout=SECONDS)
        lines = done.stdout.strip().splitlines()
        return json.loads(lines[-1]) if lines else None
    except (subprocess.TimeoutExpired, ValueError, OSError):
        return None


def run() -> dict | None:
    with tempfile.TemporaryDirectory() as work:
        folder = Path(work) / "package"
        shutil.copytree(ROOT, folder, ignore=shutil.ignore_patterns("__pycache__", ".git", "*.pyc"))
        whole = _examples(folder)
        if not isinstance(whole, dict) or whole.get("failed") or not whole.get("of"):
            return None
        count, survivors = 0, []
        for _, path in BODIES:
            source = (folder / path).read_text(encoding="utf-8")
            for line, change, text in breaks(source):
                count += 1
                (folder / path).write_text(text, encoding="utf-8")
                found = _examples(folder)
                if isinstance(found, dict) and not found.get("failed") and found.get("of") == whole["of"]:
                    survivors.append({"file": path, "line": line, "change": change})
            (folder / path).write_text(source, encoding="utf-8")
        return {"breaks": count, "survivors": survivors}


if __name__ == "__main__":
    if not BODIES:
        print(json.dumps({"error": f"{ONLY} is no node of this package that has examples"}))
        sys.exit(2)
    result = run()
    if result is None:
        print("the examples don't all pass as the body is, so there is nothing to break", file=sys.stderr)
        sys.exit(2)
    print(json.dumps(result))
