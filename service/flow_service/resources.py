"""
Turns flows stored as Chthonios resources into the file that `flow check` reads.

    python3 tools/flow_resources.py --file flows.yaml [--flow NAME ...]
    python3 tools/flow_resources.py --base URL --namespace NS [--flow NAME ...] [--header 'Name: value' ...]

A flow is stored as Flow, Node and Edge resources (flow.chthonios.org/v1) and as Statements that have the Flow as
their context: `<edge> flow:from <node>` and `<edge> flow:to <node>`. This reads them and prints
{"flows": [...]} as JSON. With --proofs it prints the stored Proof resources instead, as {"proofs": [...]}.

It reshapes and nothing more. It never reads the flow language: every text field is copied as it is, and only
the Lean program gives it meaning.

Exit 0 with the JSON on stdout, 1 with the reason on stderr when the stored graph is malformed or can't be read,
and 2 for usage. `--file` needs PyYAML.

It uses nothing outside Python's own library, and runs on Python 3.9, so that tools/check-stored.sh needs no install.
"""
import argparse
import json
import sys
import urllib.error
import urllib.parse
import urllib.request

FLOW_API = "flow.chthonios.org/v1"
STATEMENT_API = "context.chthonios.org/v1"
NODE_FIELDS = ["kind", "in", "out", "ends", "transform", "ensures", "examples"]
EDGE_FIELDS = ["case", "guard", "bind", "each", "bound"]
# Every field a resource of each kind may have. Anything else is refused, so a misspelt field isn't dropped.
ALLOWED = {"Flow": ["start", "types"], "Node": NODE_FIELDS + ["gathers", "runs"], "Edge": EDGE_FIELDS + ["via", "otherwise"]}


class FlowExportError(Exception):
    """The stored graph can't be turned into a flow. The message names the flow and the node or edge."""


def _name(value):
    """The name a reference gives, lower-cased, because Chthonios names ignore case."""
    if isinstance(value, dict) and isinstance(value.get("name"), str):
        return value["name"].lower()
    return None


def _is(doc, kind):
    return isinstance(doc, dict) and doc.get("kind") == kind and doc.get("apiVersion") == (STATEMENT_API if kind == "Statement" else FLOW_API)


def _fields(doc):
    spec = doc.get("spec") or {}
    return spec.get("flow") or {}


def _predicate(statement):
    """`from` or `to` when the Statement's predicate is that flow property, else None."""
    p = (statement.get("spec") or {}).get("predicate")
    if isinstance(p, str):
        return p[len("flow:"):] if p in ("flow:from", "flow:to") else None
    if isinstance(p, dict) and p.get("namespace", "flow") == "flow" and p.get("name") in ("from", "to"):
        return p["name"]
    return None


def _context(statement):
    """The name of the Flow that is the Statement's context, or None."""
    c = (statement.get("spec") or {}).get("context")
    if isinstance(c, dict) and c.get("kind") == "Flow" and c.get("apiVersion", FLOW_API) == FLOW_API:
        return _name(c)
    return None


def _only_fields(flow_name, kind, name, doc):
    f = _fields(doc)
    if not isinstance(f, dict):
        raise FlowExportError(f"flow {flow_name}, {kind.lower()} {name}: spec.flow must be an object")
    for field in f:
        if field not in ALLOWED[kind]:
            where = f"flow {flow_name}" if kind == "Flow" else f"flow {flow_name}, {kind.lower()} {name}"
            raise FlowExportError(f"{where}: {field} isn't a field of {'an' if kind == 'Edge' else 'a'} {kind}. "
                                  f"The fields are {', '.join(ALLOWED[kind])}")


def _copy(source, names):
    return {n: source[n] for n in names if source.get(n) is not None}


def _node(name, doc):
    f = _fields(doc)
    out = {"name": name, **_copy(f, NODE_FIELDS)}
    if "ends" in out and not isinstance(out["ends"], list):
        out["ends"] = [out["ends"]]
    if f.get("gathers") is not None:
        out["gathers"] = _name(f["gathers"])
    if f.get("runs") is not None:
        out["flow"] = _name(f["runs"])
    return out


def _edge(name, doc, src, dst):
    f = _fields(doc)
    out = {"name": name, "from": src, "to": dst, **_copy(f, EDGE_FIELDS)}
    if f.get("via") is not None:
        out["via"] = _name(f["via"])
    if f.get("otherwise") is not None:
        out["otherwise"] = _name(f["otherwise"])
    # Keep the order the Lean loader's messages and the examples use.
    order = ["name", "from", "to", "case", "guard", "each", "via", "bind", "bound", "otherwise"]
    return {k: out[k] for k in order if k in out}


def export(resources, flows=None):
    """The flows among `resources`, in the shape `flow check` loads.

    `flows` names the ones wanted, and each brings the stored flows it runs, through `runs` and `via`. None means all.
    """
    by = {"Flow": {}, "Node": {}, "Edge": {}}
    statements = []
    for doc in resources:
        for kind in by:
            if _is(doc, kind):
                by[kind][doc["metadata"]["name"].lower()] = doc
        if _is(doc, "Statement"):
            statements.append(doc)

    wanted = sorted(by["Flow"]) if flows is None else [f.lower() for f in flows]
    result = []
    for flow_name in wanted:  # grows as flows name the flows they run
        if flow_name not in by["Flow"]:
            raise FlowExportError(f"no flow is called {flow_name}")
        _only_fields(flow_name, "Flow", flow_name, by["Flow"][flow_name])
        fields = _fields(by["Flow"][flow_name])
        ends = {}  # edge -> {"from": [nodes], "to": [nodes]}
        for s in statements:
            which = _predicate(s)
            if which is None or _context(s) != flow_name:
                continue
            spec = s["spec"]
            edge, node = _name(spec.get("subject")), _name(spec.get("object"))
            if edge is None or node is None:
                raise FlowExportError(f"flow {flow_name}: the Statement {s['metadata']['name']} needs a reference as its subject and its object")
            ends.setdefault(edge, {"from": [], "to": []})[which].append(node)

        start = _name(fields.get("start"))
        if start is None:
            raise FlowExportError(f"flow {flow_name}: it has no start")
        node_names = {start}
        edges = []
        for edge in sorted(ends):
            if edge not in by["Edge"]:
                raise FlowExportError(f"flow {flow_name}, edge {edge}: Statements place it in the flow, and no Edge has that name")
            for which in ("from", "to"):
                found = ends[edge][which]
                if len(found) != 1:
                    raise FlowExportError(
                        f"flow {flow_name}, edge {edge}: it needs exactly one Statement flow:{which} in this flow, and has {len(found)}")
            _only_fields(flow_name, "Edge", edge, by["Edge"][edge])
            src, dst = ends[edge]["from"][0], ends[edge]["to"][0]
            node_names |= {src, dst}
            made = _edge(edge, by["Edge"][edge], src, dst)
            if "otherwise" in made:
                node_names.add(made["otherwise"])
            edges.append(made)
        for node in sorted(node_names):
            if node not in by["Node"]:
                raise FlowExportError(f"flow {flow_name}: it names the node {node}, and no Node has that name")
            _only_fields(flow_name, "Node", node, by["Node"][node])
        one = {"name": flow_name, "start": start}
        if fields.get("types") is not None:
            one["types"] = fields["types"]
        one["nodes"] = [_node(n, by["Node"][n]) for n in sorted(node_names)]
        one["edges"] = edges
        result.append(one)
        # A flow that is run must be in the file too. One that isn't stored is left out, and Lean reports it.
        for run in [n.get("flow") for n in one["nodes"]] + [e.get("via") for e in edges]:
            if run is not None and run in by["Flow"] and run not in wanted:
                wanted.append(run)
    return {"flows": result}


def proofs(resources):
    """Each stored Proof as {name, flow, obligation, lean}, in name order. The tactics are copied as they are."""
    found = []
    for doc in resources:
        if not _is(doc, "Proof"):
            continue
        f = _fields(doc)
        flow = _name(f.get("proves")) if isinstance(f, dict) else None
        if flow is None or not isinstance(f.get("obligation"), str) or not isinstance(f.get("lean"), str):
            continue  # the schema refuses such a Proof when it is written
        found.append({"name": doc["metadata"]["name"], "flow": flow, "obligation": f["obligation"], "lean": f["lean"]})
    return sorted(found, key=lambda p: p["name"])


def _ref(kind, name):
    return {"apiVersion": FLOW_API, "kind": kind, "name": name}


def to_resources(flows, namespace, proofs=()):
    """The resources and Statements that store the flows of a flow file, and its proofs: what `export` and `proofs`
    read back. The flows of a namespace share its names, so a node that two flows name must be the same in both."""
    out = {}

    def add(api, kind, name, spec):
        doc = {"apiVersion": api, "kind": kind, "metadata": {"name": name, "namespace": namespace}, "spec": spec}
        if out.setdefault((kind, name.lower()), doc)["spec"] != spec:
            raise FlowExportError(f"two {kind.lower()}s are called {name} and differ: the flows of a namespace share its names")

    for f in flows["flows"]:
        fields = {"start": _ref("Node", f["start"])}
        if "types" in f:
            fields["types"] = f["types"]
        add(FLOW_API, "Flow", f["name"], {"flow": fields})
        for n in f["nodes"]:
            fields = {k: v for k, v in n.items() if k not in ("name", "gathers", "flow")}
            if "gathers" in n:
                fields["gathers"] = _ref("Edge", n["gathers"])
            if "flow" in n:
                fields["runs"] = _ref("Flow", n["flow"])
            add(FLOW_API, "Node", n["name"], {"flow": fields})
        for e in f["edges"]:
            fields = {k: v for k, v in e.items() if k not in ("name", "from", "to", "via", "otherwise")}
            if "via" in e:
                fields["via"] = _ref("Flow", e["via"])
            if "otherwise" in e:
                fields["otherwise"] = _ref("Node", e["otherwise"])
            add(FLOW_API, "Edge", e["name"], {"flow": fields})
            for which in ("from", "to"):
                add(STATEMENT_API, "Statement", f"{f['name']}-{e['name']}-{which}", {
                    "context": _ref("Flow", f["name"]), "subject": _ref("Edge", e["name"]),
                    "predicate": {"apiVersion": "owl.chthonios.org/v1", "kind": "ObjectProperty", "namespace": "flow", "name": which},
                    "object": _ref("Node", e[which])})
    for p in proofs:
        add(FLOW_API, "Proof", p["name"], {"flow": {
            "proves": _ref("Flow", p["flow"]), "obligation": p["obligation"], "lean": p["lean"]}})
    return list(out.values())


def read_file(path):
    try:
        import yaml
    except ImportError:
        raise FlowExportError("--file needs PyYAML: python3 -m venv .venv && .venv/bin/pip install pyyaml")
    with open(path, encoding="utf-8") as f:
        return [d for d in yaml.safe_load_all(f) if d]


def read_server(base, namespace, headers):
    """Every Flow, Node, Edge, Proof and Statement in the namespace."""
    docs = []
    for api, kind in [(FLOW_API, "Flow"), (FLOW_API, "Node"), (FLOW_API, "Edge"), (FLOW_API, "Proof"), (STATEMENT_API, "Statement")]:
        offset = 0
        while True:
            url = f"{base.rstrip('/')}/namespaces/{urllib.parse.quote(namespace)}/{kind}?apiVersion={urllib.parse.quote(api, safe='')}&limit=500&offset={offset}"
            try:
                with urllib.request.urlopen(urllib.request.Request(url, headers=headers), timeout=60) as reply:
                    items = json.load(reply)["spec"]["items"]
            except (urllib.error.URLError, KeyError, ValueError) as e:
                raise FlowExportError(f"couldn't list {kind} in {namespace} at {base}: {e}")
            docs += items
            if len(items) < 500:
                break
            offset += 500
    return docs


def main(argv):
    parser = argparse.ArgumentParser(description="Print stored flows as the JSON that `flow check` reads.")
    parser.add_argument("--file", help="a YAML file of Flow, Node, Edge and Statement documents")
    parser.add_argument("--base", help="a Chthonios server, such as http://127.0.0.1:18080/iac")
    parser.add_argument("--namespace", help="with --base, the namespace the flows are in")
    parser.add_argument("--flow", action="append", help="a flow to export; repeat for several; all without it")
    parser.add_argument("--header", action="append", default=[], help="a header for every request, as 'Name: value'")
    parser.add_argument("--proofs", action="store_true", help="print the stored proofs, as the file `flow check --proofs` reads")
    args = parser.parse_args(argv)
    if bool(args.file) == bool(args.base) or (args.base and not args.namespace):
        parser.error("give --file, or --base with --namespace")
    headers = {}
    for h in args.header:
        if ":" not in h:
            parser.error(f"--header takes 'Name: value', not {h}")
        headers[h.split(":", 1)[0].strip()] = h.split(":", 1)[1].strip()
    try:
        docs = read_file(args.file) if args.file else read_server(args.base, args.namespace, headers)
        if args.proofs:
            wanted = None if args.flow is None else {f.lower() for f in args.flow}
            print(json.dumps({"proofs": [p for p in proofs(docs) if wanted is None or p["flow"] in wanted]}, indent=2, ensure_ascii=False))
            return 0
        exported = export(docs, args.flow)
        if not exported["flows"]:
            where = args.file if args.file else f"the namespace {args.namespace} at {args.base}"
            raise FlowExportError(f"no flows in {where}")
        print(json.dumps(exported, indent=2, ensure_ascii=False))
    except FlowExportError as e:
        print(e, file=sys.stderr)
        return 1
    except OSError as e:
        print(e, file=sys.stderr)
        return 1
    return 0
