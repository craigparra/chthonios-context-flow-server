#!/usr/bin/env bash
# Gives a stored Binding another Profile, of the same language, in the same namespace:
#
#   deploy/change-profile.sh BINDING PROFILE [namespace] [base]
#
# The namespace defaults to context-flows-zones and the base to http://127.0.0.1:18080/iac, the demo stack. It reads the
# Binding, changes the name its profile reference holds, and applies it. Nothing is emitted: ask the Binding to check,
# and emit again.
set -euo pipefail
binding="${1:?usage: deploy/change-profile.sh BINDING PROFILE [namespace] [base]}"
profile="${2:?usage: deploy/change-profile.sh BINDING PROFILE [namespace] [base]}"
ns="${3:-context-flows-zones}"
base="${4:-http://127.0.0.1:18080/iac}"
curl -sS --fail-with-body "$base/namespaces/$ns/Binding/$binding?apiVersion=flow-bind.chthonios.org/v1" | python3 -I -c '
import json, sys
doc = json.load(sys.stdin)
doc["spec"]["flow-bind"]["profile"]["name"] = sys.argv[1]
print(json.dumps({"apiVersion": doc["apiVersion"], "kind": doc["kind"],
                  "metadata": {"name": doc["metadata"]["name"], "namespace": doc["metadata"]["namespace"]}, "spec": doc["spec"]}))' "$profile" \
  | curl -sS --fail-with-body -o /dev/null -X POST "$base/resources" -H 'Content-Type: application/yaml' --data-binary @-
echo "$binding in $ns now follows the profile $profile"
