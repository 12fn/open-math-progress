# Run from the project root. In particular, all temporary files are local.
export TMPDIR := .
CXXFLAGS := -O3 -Wall -Wextra -pedantic
RUN := systemd-run --user --scope -q -p MemoryMax=6G taskset -c 0-3
.NOTPARALLEL:
.PHONY: all verify test reproduce formal audit clean

all: test reproduce formal

check: check.cpp
	taskset -c 0-3 $(CXX) -std=c++17 $(CXXFLAGS) $< -o $@

solve: solve.cpp
	taskset -c 0-3 $(CXX) -std=c++20 $(CXXFLAGS) $< -o $@

audit:
	$(RUN) python3 -B audit.py openings.txt extension.txt

verify: check audit
	$(RUN) ./check openings.txt

# Includes a full positive replay. No need to run verify separately.
test: check audit
	$(RUN) python3 -B mutate.py

reproduce: solve
	@set -e; output=$$(mktemp ./replay.XXXXXX); trap 'rm -f "$$output"' EXIT; \
	$(RUN) ./solve > "$$output"; cmp openings.txt "$$output"; echo "Producer agrees"

formal:
	python3 -B lean/compare.py
	$(RUN) lean/run.sh lean/Sieve.lean

clean:
	rm -f solve check
