#!/bin/bash
# Damages the Lean file in eight ways. None of the results may compile.
# Needs lean on the path and FC as in ../lean/check.sh. Works in a temporary folder.
set -u
cd "$(dirname "$0")/../lean"
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
bash check.sh > "$tmp/log" 2>&1 || { echo "The original file does not pass, so the test says nothing."; exit 1; }
bad=0
t(){
  sed "$2" Aloha.lean > "$tmp/m.lean"
  if cmp -s "$tmp/m.lean" Aloha.lean; then echo "$1: NO CHANGE MADE"; bad=1; return; fi
  if bash check.sh "$tmp/m.lean" > "$tmp/log" 2>&1; then echo "$1: ACCEPTED"; bad=1
  else echo "$1: rejected ($(grep -c 'error' "$tmp/log") errors)"; fi
}
t "bound 17/80->18/80" 's#17/80#18/80#g'
t "rate 33/160->31/160" 's#33/160#31/160#g'
t "arrival prob 1/4->1/3 in late" 's#(3\*f i + f (i-1))/4#(2*f i + f (i-1))/3#'
t "shared bit replaced by independent" 's#(given F 0 0 i j + given F 1 1 i j)/2#(given F 0 1 i j + given F 1 0 i j)/2#'
t "user 3 may succeed in company" 's# \&\& !t.1 \&\& !t.2.1##'
t "decoder not nested" 's#t.2.2 \&\& u.2.2 \&\& !t.1 \&\& !t.2.1#t.2.2 \&\& u.2.2 \&\& t.1#'
t "early-arrival recursion in solution" 's#max (backlog A S t - S t) 0 + A t#max (backlog A S t - S t + A t) 0#'
t "coalesce without drift sign" 's#(A k - S k)) atTop atBot) :#(A k - S k)) atTop atTop) :#'

exit $bad
