set -e; export OMP_THREAD_LIMIT=6 TMPDIR=$PWD/tmp; S=./search6
$S prepare 13 r/table12 r/flags13 154 packed; $S prepare 13 r/table12wide r/flags13wide 155 packed
$S join 13 r/flags13 r/hits13 224; $S delta 13 r/flags13 r/hits13wide 224 224 155 r/flags13wide
