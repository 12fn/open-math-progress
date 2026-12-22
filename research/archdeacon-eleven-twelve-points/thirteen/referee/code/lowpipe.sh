# lowpipe.sh n T a b src(order n-2 text table) srcbound : their code, two-pass scheme at a small order n
set -e; n=$1 T=$2 a=$3 b=$4 src=$5 sb=$6; d=../lo/$n-$T-$a-$b; rm -rf $d; mkdir -p $d; m=$((n-1)); S=./search6
$S prepare $m $src $d/f $sb text >/dev/null
$S join $m $d/f $d/hA $a >/dev/null; $S dedup $m $d/hA $d/A
$S parity-join $m $d/f $d/hB $b $b 0 - 2 >/dev/null; $S dedup $m $d/hB $d/B
$S prepare $n $d/A $d/fA $a packed >/dev/null; $S prepare $n $d/B $d/fB $b packed >/dev/null
$S join $n $d/fA $d/h1 $T >/dev/null; $S dedup $n $d/h1 $d/p1
$S delta $n $d/fA $d/h2 $T 0 $b $d/fB >/dev/null; $S dedup $n $d/h2 $d/p2
$S export $n $d/p1 | cut -d' ' -f2- > $d/p1.txt;  $S export $n $d/p2 | cut -d' ' -f2- > $d/p2.txt
