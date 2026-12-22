#!/bin/sh
# usage: corrupt.sh WORK_COPY MY_BINARY   (WORK_COPY is a disposable copy of the project)
cd "$1" || exit 1
B="$2"
try(){ # label file awk-edit
  cp "$2" keep.tmp; python3 - "$2" "$3" "$4" <<'P'
import sys
f,i,j=sys.argv[1],int(sys.argv[2]),int(sys.argv[3])
L=open(f).read().split('\n')
r=9 if f=='rows.txt' else 0
w=L[r].split(); w[i],w[j]=w[j],w[i]; L[r]=' '.join(w); open(f,'w').write('\n'.join(L))
P
  python3 check.py rows.txt 17 33 >/dev/null 2>e1; a=$?; python3 auxiliary.py >/dev/null 2>e2; b=$?
  "$B" . short 243 729 > e3; c=$?
  echo "$1: author check.py exit $a, auxiliary.py exit $b; referee exit $c ($(tail -1 e3))"
  cp keep.tmp "$2"; }
try "rows.txt order 26, two entries swapped" rows.txt 5 6
try "strong.txt, two entries swapped" strong.txt 100 101
try "nine.txt, two images swapped" nine.txt 10 20
try "join.txt, two images swapped" join.txt 10 20
cd lean
# (a) damaged row 26 through the author's translator, so word and inverse tables are both regenerated
cp ../rows.txt k.tmp; python3 - <<'P'
L=open('../rows.txt').read().split('\n');w=L[9].split();w[5],w[6]=w[6],w[5];L[9]=' '.join(w);open('../rows.txt','w').write('\n'.join(L))
P
python3 make.py > Bad1.lean; cp k.tmp ../rows.txt
# (b) one hex digit of the stored word of order 18 changed
sed '/^def order18 :=/s/0x\(.\{20\}\)./0x\1f/' Examples.lean > Bad2.lean
# (c) one hex digit of the p27 permutation changed
sed '/^def p27 :=/s/0x\(.\{40\}\)./0x\1f/' Examples.lean > Bad3.lean
for i in 1 2 3; do cmp -s Examples.lean Bad$i.lean && echo "Bad$i unchanged!"
 LEAN_PATH=. lean -j1 -M3000 -s65536 Bad$i.lean > bad$i.log 2>&1; echo "Lean Bad$i exit $?; errors: $(grep -c 'error' bad$i.log)"
 grep error bad$i.log | cut -c1-150 | head -4; grep sorryAx bad$i.log | head -2; done
