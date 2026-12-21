#!/usr/bin/env bash
# Run from the project root under the user memory scope in README.md.
set -eu
python3 check_free.py
python3 check_entropy.py
python3 mutate.py
