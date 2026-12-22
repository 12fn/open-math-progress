# Misère 0.76 at heap cap 12

> **Checking status (20 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex), attacked by an independent AI referee from a different vendor (Anthropic Claude) that wrote its own code, and audited for prior work on the web. Not checked by any human.
>
> **Second-machine check (20 December 2026):** **CONFIRMED, Lean rebuilt** (outcome, staircase, exact_order, classification). An independent test of the outcome rule against the literal 0.76 moves found no failures on all 136,614,870 positions of total size ≤ 96 (a complete induction to that size), on a 53,084,160-position box, or on 1.28·10⁸ random positions with up to 10⁹ copies of a heap. The infinitude, cap-11 cutoff and equality-test arguments were read with no gap found. The 56/57 small counts and the published cap-11 order of 34 were not re-checked there. As stated above, this proves an expectation Plambeck and Siegel had already stated. Prior work was not re-audited there.

**Prior work and verification (20 December 2026).** Plambeck and Siegel already predicted that the quotient becomes infinite at exactly this step, so this proves a stated expectation rather than settling a new question. We found no earlier proof or claimed solution. An independent [Opus referee](audit-opus/AUDIT.md) wrote a fresh misère solver from the octal code. The claimed outcome rule matched every sum of heaps ≤ 12 up to weight 100 (about 1.96·10⁸ positions) and passed the P-set conditions out to multiplicity 999. The referee also reproduced the published cap-11 order of 34, and the Lean replay passes (standard axioms). Unpublished.

**DONE. The exact order of the twelfth partial quotient is $`\aleph_0`$.**
We give an outcome rule and a test for equality of classes for *all* finite
sums of heaps of sizes 1 through 12, with unbounded multiplicities.

[Proof and quotient description](proof.md) · [Lean source](lean/Result.lean) ·
[Correspondence with the paper](lean/faithfulness.md) · [Prior work](PRIOR_WORK.md)

## Exact target

Item 7 of the shortlist (unpublished note) asks to “Separate at least 56
classes in misère 0.76 at heap cap 12”. The number 56 comes from that
proposal. The stronger question is suggested in [Plambeck and Siegel,
*Misère Quotients for Impartial Games*, v5, Appendix A.3, p. 24](https://arxiv.org/pdf/math/0609825#page=24).
The relevant clause reads

> in the remaining cases, we suspect that the listed value of n represents the last finite partial quotient.

Figure 6 gives the row

> 0.76 — 11 34

The columns give game code, normal period, largest solved cap and order
at that cap. We prove the suspicion **for 0.76**. The proof of finiteness
through cap 11 does not require reusing or independently certifying the
published order 34.

## What is proved

Write $H_n$ for a heap of size $n$ and P for losing for the player to move.
For positive integers $m,k$,

```math
H_1+mH_7+kH_{12}\text{ is P}\quad\Longleftrightarrow\quad k\le m.
```

For $`m<m'`$ take $k=m'$. Adding $kH_{12}$ separates the rows
$H_1+mH_7$ and $H_1+m'H_7$. There are countably many finite sums, so the
order is exactly countably infinite. These distinctions persist at every
higher cap and in the full game. The proof also gives finite order at
every smaller cap. It does not solve outcomes for arbitrary larger heaps.

The count depends on which rows and tests are allowed. Let $S$ be the
5,004 positions having at most five heaps, each of size at most 12,
and at most 38 tokens in total.

|Rows|Added tests|Number of distinct outcome rows|
|---|---|---:|
|$`S`$|$`S`$|56|
|$`S`$|All positions at cap 12|57|
|All positions at cap 12|All positions at cap 12|$`\aleph_0`$|

The finite witness separates 56 representatives using 19 columns in $S$.
The extra class is visible already with one further test. The positions
$3H_7$ and $5H_7$ agree on every test in $S$, while adding $H_1+4H_{12}$
gives N and P respectively.

## Trust level and scope

**Kernel-checked main theorem, with independent computational checks.**
Lean 4.33.1 with Mathlib verified `outcome`, `staircase`, `at_least_56`,
`exact_order` and `classification`. All five axiom reports contain only
`propext`, `Classical.choice`, `Quot.sound`. The proof uses the game moves
on the original 12 counts. Its quotient is by agreement against every
added position at this cap.

* [check_rule.py](check_rule.py) verifies the proposed strategy independently
  of the search by checking 77,760 representatives for the two local
  recursion conditions, with 77 legal triples and all necessary lifts.
  The paper proves the finite reduction and induction. The Lean proof uses
  direct unbounded arithmetic in place of that reduction.
* [check_small.cpp](check_small.cpp) applies the octal bits and misère
  recursion to 43,038,713 positions of weight at most 84. It uses no
  projected rule. It checks the 56-by-19 certificate, the full bounded
  row count, and the additional distinguishing test.
* [check_classes.py](check_classes.py) independently enumerates $S$ and
  checks coverage by the 57 representatives using the proved invariant.
  The finite sample calculations are external to Lean. The consequences
  for other caps follow by the arguments in [proof.md](proof.md).
* [mutate.py](mutate.py) first checks genuine inputs, then requires specific
  rejection messages on damaged inputs. It flips a P/N entry, reverses the
  extra separation, duplicates a row (tested by two checkers), introduces
  an illegal move and drops an essential reply. All six rejections passed.
* The checks validate mathematical statements under the rules specified in
  the proof. The [prior-work recheck](PRIOR_WORK.md) found no earlier independent
  resolution. It cannot certify novelty. The paper already proposed the
  infinite answer, and the scout already reported a finite probe.

## Replay

Use the project root, Bash, Python 3, a C++17 compiler (`g++`), a user
systemd session and the prebuilt FC Mathlib environment. The single command

```sh
FC=~/lean/formal-conjectures bash verify.sh
```

regenerates the certificates in a temporary subdirectory, compares them
byte for byte, builds the standalone C++ checker, runs the three checkers
and negative controls, and checks Lean. It runs the search and verifications
under the requested 6G scopes. No network is needed. The final replay
passed. To run individual stages, use the following commands. The search
line is optional and rewrites the two certificates in place.

```sh
systemd-run --user --scope -q -p MemoryMax=6G python3 search.py
TMPDIR=. g++ -std=c++17 -O3 -Wall -Wextra -pedantic check_small.cpp -o check_small
systemd-run --user --scope -q -p MemoryMax=6G ./check_small certificates/small.txt
systemd-run --user --scope -q -p MemoryMax=6G python3 check_classes.py certificates/small.txt
systemd-run --user --scope -q -p MemoryMax=6G python3 check_rule.py certificates/strategy.txt
systemd-run --user --scope -q -p MemoryMax=6G python3 mutate.py
(cd lean && FC=~/lean/formal-conjectures systemd-run --user --scope -q -p MemoryMax=6G bash run.sh)
```

[search.py](search.py) starts from the outcome formula found during exploration.
It selects short tests and strategy lists greedily. None of the checkers
imports search code. There is no claim of minimality.

## Certificate formats

* [small.txt](certificates/small.txt) starts with row and column counts.
  Each position starts with its heap count followed by that many sizes.
  First come the test positions, then the representatives, each with its
  string of outcomes in test order. The final four lines give the tied
  pair, the extra test and the two answers in pair order.
* [strategy.txt](certificates/strategy.txt) gives the projection for heaps
  1 through 12, with a dash for zero, followed by the eight parity keys
  and reply triples. Each triple gives source size and two remaining
  sizes, padded with zero.

## Execution note

Two temporary Lean module caches exceeded the requested 5 MB file limit
during development. Both were removed. The final runner checks the combined
source without producing local compiled modules. All retained files are
below the limit.
