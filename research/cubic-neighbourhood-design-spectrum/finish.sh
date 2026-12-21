#!/bin/bash
set -euo pipefail
for id in "$@"; do
 while test -d "/proc/$id"; do sleep 5; done
done
date -u
python3 -B certify.py build
python3 -B -u replay.py check audit-run
date -u
