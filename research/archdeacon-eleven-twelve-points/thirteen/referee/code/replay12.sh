set -e; export OMP_THREAD_LIMIT=6 TMPDIR=$PWD/tmp; S=./search6
$S prepare 12 n11.txt r/flags12 102 text
$S join 12 r/flags12 r/hits12 154; $S dedup 12 r/hits12 r/table12
$S parity-join 12 r/flags12 r/hits12wide 155 155 0 - 1; $S dedup 12 r/hits12wide r/table12wide
