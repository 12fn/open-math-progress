#!/bin/bash
# Extra observation only. Stop as soon as evidence for the descriptive
# guard claim is available. This is NOT a theorem search.
set -eu
ulimit -v 1100000
ulimit -c 0
sed -e 's/int end\[2\];/int end[2]{};/' -e 's/stats\["GUARD"\]++;/if (++stats["GUARD"]==(orient?2500:10)){fprintf(stderr,"stopping at %ld size guard hits on %ld calls\\n",stats["GUARD"],stats["nodes"]);exit(0);}/' paper/audit-opus/enumerate.cpp >tmp/stop.cpp
g++ -O2 -std=c++17 tmp/stop.cpp -o tmp/stop
tmp/stop 0.08698 n strip - 40 1 >logs/stop-n 2>&1
tmp/stop 0.0894 o strip - 40 1 >logs/stop-o 2>&1
