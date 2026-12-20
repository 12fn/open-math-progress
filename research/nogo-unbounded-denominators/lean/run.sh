#!/bin/sh
set -eu
FC=${FC:-"$HOME/lean/formal-conjectures"}
export ELAN_TOOLCHAIN="$(cat "$FC/lean-toolchain")"
lean --version
lean -j2 lean/NoGo.lean
