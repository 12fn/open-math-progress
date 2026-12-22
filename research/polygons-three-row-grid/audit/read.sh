#!/bin/bash
set -eu
cd "$(dirname "$0")"
mkdir -p pages
while read -r key url; do
  if test -f "pages/$key"; then rm "pages/$key"; fi
  curl -LsS --max-time 16 --max-filesize 80000000 "$url" -o "pages/$key" -w "$key %{http_code} %{size_download}\n" || true
done < urls.txt
