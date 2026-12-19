#!/usr/bin/env bash
# In audit-astra/, rebuild the two tools from archived tarballs.
set -eu
export TMPDIR="$PWD" HOME="$PWD"
head -2 tools.sha256 | sha256sum --check -
stage=$(mktemp -d "$PWD/build.XXXXXXXX")
tar xzf cadical.tgz -C "$stage"
tar xzf drat.tgz -C "$stage"
(
    cd "$stage/cadical-rel-2.1.3"
    printf '#!/bin/sh\nexit 0\n' > scripts/get-git-id.sh
    ./configure
    make -j4
)
gcc -std=gnu11 -O3 -DNDEBUG "$stage/drat-trim-master/drat-trim.c" -o "$stage/drat-trim"
mv -T "$stage/cadical-rel-2.1.3/build/cadical" cadical
mv -T "$stage/drat-trim" drat-trim
echo "Build sources remain in $stage"
