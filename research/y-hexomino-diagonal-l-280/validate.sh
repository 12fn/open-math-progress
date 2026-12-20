#!/bin/bash
set -euo pipefail
./run ./build
./run python mutation.py
./run python verify_all.py
./run python mutation_cross.py
./run python crosscheck.py
