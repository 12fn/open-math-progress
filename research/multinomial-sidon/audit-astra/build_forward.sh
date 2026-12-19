#!/bin/bash
set -eu
export TMPDIR="$PWD"
sed '/^int main(/,$d' cover.cpp > core.hpp
g++ -std=c++17 -O3 -mcpu=native -Wall -Wextra -fopenmp forward.cpp -o forward
