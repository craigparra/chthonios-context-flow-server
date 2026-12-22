#!/usr/bin/env python3
"""The exporter's command. The exporter itself is service/flow_service/resources.py, which the service uses too.

    python3 tools/flow_resources.py --file flows.yaml [--flow NAME ...]
    python3 tools/flow_resources.py --base URL --namespace NS [--flow NAME ...] [--header 'Name: value' ...]
"""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "service"))
from flow_service.resources import FlowExportError, export, main, read_file, read_server  # noqa: E402, F401

if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
