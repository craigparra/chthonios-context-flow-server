#!/usr/bin/env python3
"""Prints the resources that store a flow file, and its proofs, in a namespace of a Chthonios server.

    python3 tools/flow_store.py examples/fading-echo.json --namespace context-flows-echo \\
        [--proofs examples/fading-echo.proofs.json] [--binding examples/bindings/fading-echo.json] \\
        [--apply http://127.0.0.1:18080/iac]

It prints one JSON document to a line, the Namespace first, which is also YAML that the server's /resources takes.
With --binding it adds the Profile and the Binding that store an exported binding, in the same namespace. The
Directions they name are the binding vocabularies' own, which the pack installs. A direction of another namespace,
which only an example has, is stored too, with its namespace. With --apply it sends them instead. It is the exporter's inverse, and like the exporter it reshapes and nothing
more: `tools/flow_resources.py` reads back the same file.

Exit 0, 1 with the reason on stderr when the file can't be stored or the server refuses it, and 2 for usage.
"""
import argparse
import json
import sys
import urllib.error
import urllib.request
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "service"))
from flow_service.resources import FlowExportError, binding_resources, direction_resources, examples_resources, to_resources  # noqa: E402

# The binding vocabularies, whose Directions the pack installs.
VOCABULARIES = ("flow-bind", "flow-bind-py")


def main(argv):
    parser = argparse.ArgumentParser(description="Print or apply the resources that store a flow file.")
    parser.add_argument("file", help="a flow file, as `flow check` reads it")
    parser.add_argument("--namespace", required=True, help="the namespace to store it in")
    parser.add_argument("--proofs", help="a file of proofs, as `flow check --proofs` reads it")
    parser.add_argument("--binding", action="append", default=[], help="an exported binding, as `flow emit --binding` reads it; repeat for several")
    parser.add_argument("--apply", metavar="BASE", help="send the resources to this Chthonios server")
    args = parser.parse_args(argv)
    try:
        flows = json.loads(Path(args.file).read_text(encoding="utf-8"))
        proofs = json.loads(Path(args.proofs).read_text(encoding="utf-8"))["proofs"] if args.proofs else []
        namespace = {"apiVersion": "iac.chthonios.org/v1", "kind": "Namespace", "metadata": {"name": args.namespace}, "spec": {}}
        docs = [namespace] + to_resources(flows, args.namespace, proofs)
        for path in args.binding:
            exported = json.loads(Path(path).read_text(encoding="utf-8"))
            for d in direction_resources(exported):
                if d["metadata"]["namespace"] not in VOCABULARIES:
                    own = {"apiVersion": "iac.chthonios.org/v1", "kind": "Namespace", "metadata": {"name": d["metadata"]["namespace"]}, "spec": {}}
                    docs += [x for x in (own, d) if x not in docs]
            docs += [d for d in examples_resources(exported, args.namespace) + binding_resources(exported, args.namespace) if d not in docs]
    except (OSError, ValueError, KeyError, TypeError, FlowExportError) as e:
        print(f"{args.file}: {e}", file=sys.stderr)
        return 1
    text = "\n---\n".join(json.dumps(d, ensure_ascii=False) for d in docs) + "\n"
    if not args.apply:
        sys.stdout.write(text)
        return 0
    request = urllib.request.Request(f"{args.apply.rstrip('/')}/resources", data=text.encode("utf-8"),
                                     headers={"Content-Type": "application/yaml"}, method="POST")
    try:
        with urllib.request.urlopen(request, timeout=60):
            pass
    except urllib.error.HTTPError as e:
        print(f"{args.apply} refused them: HTTP {e.code}: {e.read().decode('utf-8', 'replace')[:2000]}", file=sys.stderr)
        return 1
    except urllib.error.URLError as e:
        print(f"couldn't reach {args.apply}: {e.reason}", file=sys.stderr)
        return 1
    print(f"stored {len(docs) - 1} resources in {args.namespace}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
