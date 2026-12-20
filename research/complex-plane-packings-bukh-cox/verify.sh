#!/bin/bash
set -eu
python3 check8.py eight.txt
python3 check12.py twelve.txt
python3 angles.py intervals.txt
python3 mutate.py
