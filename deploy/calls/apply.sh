#!/bin/sh
# Puts the example Producers beside the flows of one namespace, and their four Routes in the namespace flow:
#   deploy/calls/apply.sh http://127.0.0.1:18080/iac deploy/calls/in-process.env context-flows
# Run it again with the other env file to change where the queues are. Routes are deleted and created, never updated.
set -eu
[ $# -eq 3 ] || { echo "usage: $0 <base> <env-file> <namespace>" >&2; exit 64; }
here=$(dirname "$0")
said=$(mktemp); trap 'rm -f "$said"' EXIT
docs=$(set -a; . "$2"; set +a; NAMESPACE=$3 exec python3 -I -c '
import os, re, sys
if not re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9._-]*", os.environ["NAMESPACE"]):
    sys.exit("this is not the name of a namespace")
text = "\n---\n".join(open(path, encoding="utf-8").read() for path in sys.argv[1:])
for name in ("CALLS_REQUESTS_URI", "CALLS_REPLIES_URI", "CALLS_REPLIES_FROM", "CALLS_URI", "CALLS_TIMEOUT_MS", "CHTHONIOS_URI", "NAMESPACE"):
    if not os.environ.get(name):
        sys.exit(f"{name} is not set")
    text = text.replace("$" + name, os.environ[name])
print(text)' "$here/routes.yaml.tmpl" "$here/producers.yaml.tmpl")
curl -s -o /dev/null "$1/kinds/Namespace?limit=1" || { echo "no Chthonios server at $1" >&2; exit 1; }
for name in calls-now calls-later calls-worker calls-answer; do
  code=$(curl -s -o /dev/null -w '%{http_code}' -X DELETE "$1/namespaces/flow/Route/$name?apiVersion=iac.chthonios.org/v1")
  case $code in 2??|404) ;; *) echo "Route flow/$name can't be deleted: $code" >&2; exit 1 ;; esac
done
printf '%s\n' "$docs" | curl -sS -w '\n%{http_code}' -X POST "$1/resources" -H 'Content-Type: application/yaml' --data-binary @- > "$said"
[ "$(tail -n 1 "$said")" = 200 ] || { echo "the server refused them, and the old Routes are gone:" >&2; cat "$said" >&2; exit 1; }
echo "created four Routes in flow, and the Producers judge-now and judge-later in $3"
