#!/bin/sh
# Puts the flow service's Routes on a Chthonios server that has the flow vocabulary:
#   deploy/apply-routes.sh http://127.0.0.1:18080/iac deploy/standalone.env
#
# Routes are deleted and created, never updated. Chthonios handles a Route update twice, and restarting a route that
# consumes the event topic from the topic's own thread holds up the topic for 45 seconds.
set -eu
[ $# -eq 2 ] || { echo "usage: $0 <base> <env-file>" >&2; exit 64; }
routes=$("$(dirname "$0")/render.sh" "$2")
for name in flow-events-topic flow-events-forward flow-verbs; do
  code=$(curl -s -o /dev/null -w '%{http_code}' -X DELETE "$1/namespaces/flow/Route/$name?apiVersion=iac.chthonios.org/v1")
  echo "delete Route flow/$name: $code"
done
printf '%s\n' "$routes" | curl -sS --fail-with-body -o /dev/null -X POST "$1/resources" -H 'Content-Type: application/yaml' --data-binary @-
echo "created the three Routes"
