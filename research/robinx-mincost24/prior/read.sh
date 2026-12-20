#!/bin/bash
set -u
while read -r name url; do
  curl --max-time 35 -LsS --compressed -o "prior/$name" -w "$name %{http_code} %{size_download}\n" "$url"
done < "$1"
