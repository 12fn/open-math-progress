#!/bin/sh
# about 15 seconds, Python 3.9 or later, no packages
cd "$(dirname "$0")" && python3 check.py > check.tmp && cmp check.tmp check.out && rm check.tmp && echo "check.out reproduced"
