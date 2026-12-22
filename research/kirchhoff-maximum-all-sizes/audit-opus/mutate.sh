#!/bin/bash
# Mutate a throwaway copy of the author's folder and see whether run.sh notices. Usage: mutate.sh COPY WORKDIR
set -u
src=$1; work=$2; out() { echo "$@"; }
try() { # name file perl-substitution
  rm -rf "$work/m"; mkdir -p "$work/m"; cp -r "$src/." "$work/m/"
  perl -0pi -e "$3" "$work/m/$2"
  if cmp -s "$src/$2" "$work/m/$2"; then out "NOT APPLIED  $1"; return; fi
  (cd "$work/m" && systemd-run --user --scope -q -p MemoryMax=4G taskset -c 0 bash run.sh >"$work/o" 2>&1); r=$?
  if [ $r -ne 0 ]; then out "caught       $1 :: $(tail -1 "$work/o" | cut -c1-110)"; else out "SURVIVED     $1"; fi
}
try "control: comment only" check.py 's/total = 0/total = 0  # x/'
try "bounds.txt value +1 at h=60" bounds.txt 's/66521727|(?<=\n60 )(\d+)/$1+1/e'
try "bounds.txt row dropped" bounds.txt 's/\n77 \d+//'
try "DP: turns dropped (v from 1)" bounds.cpp 's/for \(int v=0; v<=s\/2/for (int v=1; v<=s\/2/'
try "DP: branches dropped (v only 0)" bounds.cpp 's/v<=s\/2/v<=0/'
try "DP: child length j stops at u-1" bounds.cpp 's/j<=u; \+\+j/j<u||j==1; ++j/'
try "DP: adjacent-node doubling removed" bounds.cpp 's/\(1\+\(k==1 && t>k\)\)/1/'
try "DP: internal ladder l=k" bounds.cpp 's/terminal \? k : k-1/k/'
try "DP: final cut loses k=1" bounds.cpp 's/Integer best=0;\n    for \(int k=1/Integer best=0;\n    for (int k=2/'
try "DP: cube weight 24->23" bounds.cpp 's/24\*/23*/'
try "winner formula trace sign" base/formula.py 's/tr\+rp\/T/tr-rp\/T/'
try "winner formula T=3M->2M" base/formula.py 's/T = 3\*M/T = 2*M/'
try "winner unbalanced for all h" check.py 's/\(h-1\+i\)\/\/3 for i in range\(3\)/(h-1+2*i)\/\/4 for i in range(3)/'
try "balanced triples not excluded" check.py 's/z-x <= 1/z-x <= 0/'
try "small.py: wrong matching count" small.py 's/return 1\n/return 2\n/'
try "small.py: balanced flag on wrong extension" small.py 's/pos == 3\)/pos == 2)/'
try "star bound: B 2/3 -> 3/5 (makes bound too small)" check.py 's/F\(2\*p\*M,3\)/F(3*p*M,5)/'
try "star bound: L omitted" check.py 's/B\+L\+n\*trace/B+n*trace/'
try "star bound: extreme triples skipped (x from 2)" check.py 's/for x in range\(1,m\/\/3\+1\)/for x in range(2,m\/\/3+1)/'
