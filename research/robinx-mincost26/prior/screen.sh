#!/bin/bash
# Optional. Reads public prior-work pages and bibliographic records.
set -euo pipefail
mkdir -p .tmp/prior-rerun
cd .tmp/prior-rerun
fetch_source() {
  curl --fail --silent --show-error --location --max-time 60 --max-filesize 30000000 --output "$1" "$2"
}
fetch_source oeis 'https://oeis.org/search?q=MinCost26'
fetch_source mo 'https://mathoverflow.net/search?q=MinCost26'
grep -Ei 'terms do not match|0 results' oeis mo | cut -c1-160 || true
fetch_source arm 'https://raw.githubusercontent.com/incrediblecrab/armchair-mathematics/main/results/arxiv-sweeps/all_conjectures.json'
fetch_source tru https://www.trureturing.org/conjectures
fetch_source its https://itsdavis.com/solved-conjectures/
fetch_source claimed 'https://isitsolved.com/posed?status=claimed'
fetch_source solved 'https://isitsolved.com/posed?status=solved'
fetch_source left https://lefttosolve.com/sitemap.xml
for url in $(grep -Eo 'https://lefttosolve.com/sitemaps/problems-[0-9]+\.xml' left); do
  fetch_source "${url##*/}" "$url"
done
if LC_ALL=C grep -Eio 'min[ _-]?cost[ _-]?26|robinx|srrmvp|cost[ _-]?26\b|2210[.]08292|cost.minimal.round|round[ -]robin.{0,30}cost' arm tru its solved claimed problems-*.xml; then
  echo "Review hits above"
else
  echo "No target strings found in the downloaded lists"
fi
for doi in 10.1177/0258042X20912108 10.1007/978-3-540-87527-7_23 10.1016/j.ejor.2019.07.023 10.1016/j.ejor.2023.02.017; do
  fetch_source "${doi##*/}.json" "https://api.semanticscholar.org/graph/v1/paper/DOI:$doi?fields=title,citations.title,citations.year"
  fetch_source "${doi##*/}.oc" "https://api.opencitations.net/index/v2/citations/doi:$doi"
done
python3 - <<'PY' > citers.tsv
import glob, json
for path in sorted(glob.glob("*.json")):
    record=json.load(open(path))
    for r in record["citations"]:
        print(record["title"], r["year"], r["title"], r["paperId"], sep="\t")
PY
diff -u ../../prior/citers.tsv citers.tsv || true
