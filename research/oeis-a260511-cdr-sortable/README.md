# Exact cdr identity counts at lengths 7–10

> **Checking status (20 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex), attacked by an independent AI referee from a different vendor (Anthropic Claude) that wrote its own code, and audited for prior work on the web. Not checked by any human.
>
> **Second-machine check (20 December 2026):** **CONFIRMED** for lengths 7–10 with an independent forward search (length 10: 1,274,757,190). Prior work was not re-audited there.


**Verdict — DONE by exhaustive computation.**

**Prior work and verification (audited 20 December 2026).** OEIS A260511 lists terms through n = 6; we found no earlier values for n = 7–10. An independent [Opus referee](audit-opus/AUDIT.md) implemented cdr from the pointer model itself and ran a memoised forward search (a different method from ours). It reproduced 1, 3, 15, 120, 1227, 15188 and all four new terms exactly; n = 10 took 31 CPU-minutes. Unpublished.

| Length | Signed permutations | Reach the positive identity by cdr alone |
|---:|---:|---:|
| 7 | 645,120 | **216,716** |
| 8 | 10,321,920 | **3,509,912** |
| 9 | 185,794,560 | **63,560,355** |
| 10 | 3,715,891,200 | **1,274,757,190** |

## Exact statement settled

[Adamyk et al., *Sorting Permutations: Games, Genomes, and Cycles*,
arXiv:1410.2353v4, Definition 5.3, p. 18](https://arxiv.org/pdf/1410.2353v4#page=18)
define the class as follows.

> An element of $`S_n^\pm`$ is cdr-sortable if application of some sequence of cdr operations terminates in the identity element $`e\in S_n^\pm`$.

[Section 8, p. 24](https://arxiv.org/pdf/1410.2353v4#page=24) points to
[OEIS A260511](https://oeis.org/A260511), whose exact title is

> Number of signed permutations of length n that are sortable to the identity permutation by some sequence of cdr (context-directed reversal) moves.

The table answers that question for each of the four specified lengths.
It counts starting permutations once, irrespective of how many sorting
paths exist. The identity has the empty path. Reverse identity, swaps,
extra endpoint operations and a requirement that every path succeed are
all outside the definition. The paper gives this enumeration problem by
reference to the sequence. Its numbered Conjecture 8.1 concerns cds.

I used the internal pointer pairs and side formulas in §1 of the paper.
The sentence about endpoint sides there is ambiguous for negative
letters. The convention puts the pointer of $`-1`$ on the left and that
of $`-n`$ on the right for $`n\ge2`$. See [the move table and justification](proof.md#1-moves-on-words)
and the kernel-checked examples in [lean/Cdr.lean](lean/Cdr.lean).

## Evidence and trust

* [proof.md](proof.md) proves the move rules, both verification procedures,
  and the contraction recurrence used for the initial search.
* `truth.bin` holds a decision bit for every signed input through length
  ten (489,087,897 bytes, with row padding at small sizes). It is too large
  to publish here. `search.cpp` writes it again in about a minute.
  [counts.txt](counts.txt) partitions the positives by the first two
  magnitudes and number of negatives, with a total at every length.
* [search.cpp](search.cpp) works forward by trying legal first moves
  and contracting the resulting adjacency. [check.cpp](check.cpp)
  independently starts from the identity at each length and propagates
  backwards to exhaustion. They agreed **bit for bit**, including all six
  older terms. The C++ checker can also verify the small text certificate
  alone, constructing its own truth table.
* [local.py](local.py) independently verifies every positive and negative
  bit by checking the one-step equations at fixed length. Both checkers
  accepted every histogram cell and total. [mutate.py](mutate.py)
  required rejections at specific locations for a balanced histogram
  edit at seven, a flipped bit at nine, a flipped identity bit at seven
  and a wrong total at ten. All four tests passed.
* Lean 4.33.1 with Mathlib checks the general inverse rule, termination
  and correctness for arbitrary worklist batches, strict adjacency gain,
  the local certificate theorem and the permutation of packed bits.
  [lean/faithfulness.md](lean/faithfulness.md) maps the definitions and
  documents the scope. The printed dependencies are within the three
  allowed axioms.

**Trust level.** This is an exact computer-assisted proof with independent
recomputation, direct certificate verification and partial formalization.
The numerical counts rely on finite executions. There is no end-to-end
Lean theorem reducing the billions of concrete word decisions in the
kernel. The C++ and Python implementations and their correspondence to
the mathematics remain subject to ordinary software and hardware trust.
All three use the same stated interpretation of the paper.
No formula for arbitrary lengths or claim of publication priority follows.

## Reproduction

Run from this directory. The tested tools are GCC 13.3, 64-bit Linux,
Python 3.12.3 with only the standard library, and the requested FC tree.
[run](run) uses `systemd-run --user --scope -q -p MemoryMax=6G` and
restricts affinity to CPUs 0–3. The enumerators are single-threaded.
Temporary files stay in this directory.

To write `truth.bin` and check everything against the published `counts.txt`, use

```sh
./run g++ -std=c++20 -O3 -Wall -Wextra -pedantic search.cpp -o search
./run g++ -std=c++17 -O3 -Wall -Wextra -pedantic check.cpp -o check
./run ./search truth.bin > regenerated.txt
cmp counts.txt regenerated.txt
./run ./check counts.txt truth.bin
./run python3 local.py counts.txt truth.bin
./run python3 mutate.py truth.bin
```

Each checker should end with `ACCEPT`. The mutation driver should report
four intended `REJECT` messages and exit successfully. For a standalone
recomputation with only the text file use `./run ./check counts.txt`.

To rebuild both C++ programs, regenerate the certificates in a temporary
directory, compare the regenerated files and run both checkers and all
mutation tests, use

```sh
./run ./verify.sh
```

The complete replay took about eight minutes here. Allow about 0.5 GB
of additional temporary disk space. For the extra undefined-behavior
sanitizer run, use `./run ./sanitize.sh`. This rebuilds both C++ programs,
compares regenerated files and tests independent counts-only mode.
That run also passed with no sanitizer diagnostics.

Check the formal proofs separately with

```sh
FC=~/lean/formal-conjectures ./run ./lean/check.sh
```

## Prior work

I found no earlier matching counts in the [recheck](PRIOR_WORK.md).
The accessible [A260511 record](https://oeis.org/A260511/internal) stops
at length six. The related sequence [A260506](https://oeis.org/A260506) allows swaps as well and is not used here. The search of citing works and public AI-math
indexes is incomplete, including rate limits on two citation services.
See [NOTES.md](NOTES.md), [CONJECTURES.md](CONJECTURES.md) and
[ESCALATION.md](ESCALATION.md) for the work log and scope.
