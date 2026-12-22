#!/bin/bash
set -eu
export PYTHONDONTWRITEBYTECODE=1
cd "$(dirname "$0")"
# Explicit inventory so that a missing file cannot silently bypass a check.
python3 check.py cert/{P12,P13,C19,C22,C23,C24,C27,C28,C29,C31,D5,D20,D21,D25,D26,D31,D32,D33,D34,D35,D36,D37,D38,D39,D40,D41,D43,D44,D45,D47,D51,D52,D53,D58,D59,D60,D61}.txt
python3 mutate.py
python3 partial.py
python3 inputs.py
python3 partial19.py
python3 obstruction.py
bash verify19.sh
python3 inspect19.py
