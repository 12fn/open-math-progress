#!/bin/bash
# From the distribution root. No inputs from the discovery programs.
set -euo pipefail
ulimit -c 0
export PYTHONDONTWRITEBYTECODE=1
export TMPDIR=$PWD
if [ "${1:-}" = lean ]; then exec bash lean/check.sh; fi
temp=$(mktemp -d ./verify.XXXXXXXX)
trap 'rm -r -- "$temp"' EXIT
python3 rebuild.py
python3 verify.py
python3 tally.py
g++ -O3 -std=c++17 cover.cpp -o "$temp/cover"
gzip -dc cert/kernels/k4.gz > "$temp/k4"
cp mutate.py verify.py check.py "$temp"
ln -s "$PWD/cert" "$temp/"
(cd "$temp" && python3 mutate.py)
case "${1:-small}" in
  small) exit 0 ;;
  sample) python3 samplecheck.py | diff - cert/sample.txt; echo 'sample verified'; exit 0 ;;
  degree) top=12 ;;
  all) top=20 ;;
  *) echo 'Expected small, lean, degree, sample or all' >&2; exit 1 ;;
esac
for k in $(seq 2 2 "$top"); do gzip -dc "cert/kernels/k$k.gz" > "$temp/k$k"; done
(cd "$temp" && python3 ../mass.py "$top") | tee "$temp/mass"
head -n $((top/2)) cert/mass.txt | diff - "$temp/mass"
g++ -O3 -std=c++17 degree.cpp -o "$temp/degree"
for k in {2..12..2}; do "$temp/degree" "$k" < "$temp/k$k" || exit 1; done | tee "$temp/degree.log"
diff cert/degree.txt "$temp/degree.log"
if [ "$1" = all ]; then
  g++ -O3 -std=c++17 exclude.cpp -o "$temp/exclude"
  for k in {2..20..2}; do "$temp/exclude" "$k" 21 < "$temp/k$k" || exit 1; done | tee "$temp/exclusion"
  diff cert/exclusion.txt "$temp/exclusion"
fi
