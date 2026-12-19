#!/bin/bash
set -eu
cd "$(dirname "$0")"
export TMPDIR="$PWD" PYTHONDONTWRITEBYTECODE=1
export FC="${FC:-$HOME/lean/formal-conjectures}"
taskset -c 0-3 python3 lean/check.py
taskset -c 0 python3 checks/mutation_test.py
