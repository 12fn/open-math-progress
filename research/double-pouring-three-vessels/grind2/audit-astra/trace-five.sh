#!/bin/bash
# Optional instrumentation of a disposable copy of the submitted checker.
# Only adds output immediately before its intersection, no test logic changes.
set -eu
cd "$(dirname "$0")"
export TMPDIR="$PWD"
temp=$(mktemp -d "$PWD/probe-XXXXXX")
trap 'find "$temp" -mindepth 1 -maxdepth 1 -type f -delete && rmdir "$temp"' EXIT
cp ../check_four.py "$temp/"
sed '/^                common = failures/i\                print(q, mu, h, str(maximum), sorted((str(x/64 if not isinstance(x,int) else x//64), str(y)) for x,y,m in failures),flush=True)' ../check_five.py > "$temp/probe.py"
python3 -B "$temp/probe.py" ./reference ../five.txt > trace.log
python3 -B - <<'PY'
import ast
expected={}
for row in open('phases.log').read().split("before intersect 8 pairs")[1].splitlines():
    if row.startswith("Q mu h"):
        label,forms=row.split(' forms ')
        expected[tuple(label.split()[-4:])]=sorted(ast.literal_eval(forms))
observed={}
for row in open("trace.log"):
    if row.startswith("Verified"):continue
    *key,forms=row.split(maxsplit=4)
    observed[tuple(key)]=ast.literal_eval(forms)
assert expected==observed
print('Independent and submitted pre-intersection outputs agree',len(expected))
PY
