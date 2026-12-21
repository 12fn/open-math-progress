#!/usr/bin/env bash
set -eu
export FC="${FC:-$HOME/lean/formal-conjectures}"
python3 -B check.py
bash run-lean.sh --version
bash run-lean.sh -DwarningAsError=true Decay.lean
