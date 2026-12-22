set -eu
unset PYTHONOPTIMIZE
python3 -B quadrature.py 68 > quad.txt
python3 -B make_sampler.py
g++ -std=c++17 -O3 -Wall sample.cpp -l:libgmp.so.10 -o sample
mkdir -p data
python3 -B schedule.py "$@"
