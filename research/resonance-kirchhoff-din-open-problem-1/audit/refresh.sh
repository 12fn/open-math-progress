#!/usr/bin/env bash
# Optional. Only read bibliographic records, prior-work pages and papers.
set -eu
cd "$(dirname "$0")"
mkdir -p refresh
while IFS=$'\t' read -r name url; do
  if [[ "$url" == https://export.arxiv.org/* ]]; then sleep 4; fi
  curl -LsS --max-time 40 "$url" -o "refresh/$name" -w "%{http_code} $name\n" || echo "unavailable $name"
done < queries.tsv
