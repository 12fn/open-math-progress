#!/bin/bash
# Kernel-evaluate all level checks (4 in parallel); logs in logs/run_*.log
cd $(cd "$(dirname "$0")/." && pwd)
ls Mehiri2/Run/*.lean | xargs -P 4 -I{} bash -c 'f={}; b=$(basename $f .lean); /usr/bin/time -f "%e s" ./lc.sh $f --olean > logs/run_$b.log 2>&1; echo "$b exit=$?" >> logs/run_status.txt'
