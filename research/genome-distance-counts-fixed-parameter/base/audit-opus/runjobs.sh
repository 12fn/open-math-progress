#!/bin/bash
cd "$(dirname "$0")"
xargs -P 4 -L 1 bash -c './bfs $0 $1 | sort | uniq -c > out/bfs_$0_$1.txt' < jobs.txt
echo DONE > out/ALLDONE
