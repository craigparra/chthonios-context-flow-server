#!/bin/sh
# Renders the flow service's Routes for one deployment: deploy/render.sh deploy/standalone.env > routes.yaml
# Only the three FLOW_ variables are replaced, so the Routes' own ${header[...]} and ${body} survive.
set -eu
[ $# -eq 1 ] || { echo "usage: $0 <env-file>" >&2; exit 64; }
set -a; . "$1"; set +a
exec envsubst '$FLOW_TOPIC_URI $FLOW_QUEUE_URI $FLOW_URI' < "$(dirname "$0")/routes.yaml.tmpl"
