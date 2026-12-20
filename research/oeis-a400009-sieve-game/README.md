# A400009 through 76 — DONE

> **Checking status (20 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex), attacked by an independent AI referee from a different vendor (Anthropic Claude) that wrote its own code, and audited for prior work on the web. Not checked by any human.
>
> **Second-machine check (20 December 2026):** **CONFIRMED.** An independent table solver (different base, no isolated-point shortcut) matches all 2,926 values, with the same winning moves for 66–76; plain recursion agrees through n = 26. It relies on the same cancellation lemma, whose proof was read and accepted. Prior work was not re-audited there.

**Prior work and verification (20 December 2026).** OEIS A400009 ends at n = 65; we found no later terms. An independent [Opus referee](audit-opus/AUDIT.md) regenerated all 76 values and all 2,850 first-move values byte for byte with its own dense solver. It also matched literal brute force through n = 30, and a hash-memo solver through n = 53. Beyond n ≈ 53, both solvers rest on the same cancellation lemma, which the referee checked. Unpublished.

**Verdict.** The eleven Sprague–Grundy values for $n=66,\ldots,76$,
in order, are **18, 19, 21, 16, 17, 16, 17, 16, 21, 6, 1**.
Every one of these starting positions is winning for the first
player. At 68 and 72 there is just one winning first move each.

| n | a(n) | All winning first moves |
|---:|---:|:---|
| 66 | 18 | 7, 8, 34, 36, 38 |
| 67 | 19 | 24, 51, 57 |
| 68 | 21 | 42 |
| 69 | 16 | 10, 15, 68 |
| 70 | 17 | 6, 10, 22 |
| 71 | 16 | 2, 7 |
| 72 | 17 | 2 |
| 73 | 16 | 6, 28 |
| 74 | 21 | 54, 68 |
| 75 | 6 | 29, 31, 37, 52, 66 |
| 76 | 1 | 11, 41, 43, 47, 53, 59, 61, 67, 71, 73, 75 |

## Exact statement settled

Item 6 (unpublished note) says “Extend the divisibility-poset
sieve game” and specifies “A move chooses a surviving number from 2
through n and erases all its surviving multiples, including itself.”
The audit (unpublished note) states the target as “Extend A400009
through 66–76”. The answer confirms the entire candidate vector
already printed in the supplied scout notes.

The source is Pietro Tiaraju Giavarina dos Santos's
[OEIS A400009](https://oeis.org/A400009), “Sprague-Grundy value
of the sieve game on {2, ..., n}”. Play starts with all those numbers
and the last move wins. There is no arXiv statement of this extension
in the supplied references. [Fenner and Rogers](https://arxiv.org/pdf/1505.07416)
give the general poset rule, involution lemma and mex definition.
[Clow and Finbow](https://arxiv.org/pdf/2101.09402) discuss algorithms
for poset games. The question settled here is the finite data extension.

The stronger precise result is that [openings.txt](openings.txt)
contains the exact starting value and every labelled first child's
value for each $1\le n\le76$. Each line is space-separated decimal
integers, terminated by LF. The first two fields are n and a(n).
The remaining fields give the values after playing 2 through n,
in order. Thus the first line is `1 0`. In [extension.txt](extension.txt)
the first two fields have the same meaning and the rest are the
winning labels for that row. See [proof.md](proof.md) for the
argument and implementation details.

## Verification and trust

**High confidence, exact computer-assisted proof.** The small
certificate is verified by full independent recomputation. It does
not store every internal state. No hash, sample or match to the
scout is used as a correctness test.

* [solve.cpp](solve.cpp) uses a 7-smooth base, six-bit cofactor
  profiles, bit toggling and a separate isolated-point adjustment.
  It computed the certificate with 2,085,386,564 table cells.
* [check.cpp](check.cpp) is standalone and shares no code with the
  producer. It uses actual labels, a 5-smooth base, the group
  containing 49, sorted profile pairs, repacking, and explicit
  isolated-point moves. It computed 4,034,266,992 cells, checked
  all 76 root mexes and accepted the certificate including all
  2,850 first children. Both programs use the same mathematical
  symmetry, proved in the paper proof and in Lean.
* [audit.py](audit.py) checks the summary against the full certificate,
  all root mexes and an unreduced, literal third computation of
  roots and first children through 27. Alone it cannot verify the
  larger child values.
* [mutate.py](mutate.py) got acceptance of the original and rejection
  of each of four single-value corruptions, at the correct row. They
  change the root at 66 and the results of playing 11 at 76, 2 at
  68 and 3 at 7. In particular the change from 4 to 5 at (68, 2)
  passes the lightweight mex and winner checks. Full replay catches
  it. The summary check also rejected replacing 42 by 43 at 68.
* [Lean 4.33.1](lean/Sieve.lean) checks the reduction and replay
  theorems, the divisibility rule through 76, the isolated-prime
  steps and the eleven final mexes. **The Lean extension theorem
  is conditional** on a replay satisfying the recurrence and returning
  the listed child values. Evaluating billions of cells in the kernel
  was impractical. The concrete table computations rely on the C++
  implementations, compiler and hardware. See the
  [faithfulness map](lean/faithfulness.md) for the precise boundary.

## Reproduce from this directory

The tested environment has a user systemd manager, taskset with CPUs
0–3 available, GNU Make, g++ 13, Python 3 and the specified built
Lean/Mathlib checkout. The Makefile runs the heavy commands sequentially
under `systemd-run --user --scope -q -p MemoryMax=6G`. All large
tables stay in memory. Individual timed runs took about 61 seconds
for the producer and 194 seconds for the standalone checker, with
peak resident sizes about 2.0 and 3.84 GiB respectively.

```sh
make clean
FC=~/lean/formal-conjectures make all
```

The clean run passed. It includes the following checks, which can
also be run separately.

| Command | Action |
|---|---|
| `make verify` | Compile the independent checker, audit both files, and perform positive replay. No producer needed. |
| `make test` | Run the audit and replay once for both the good file and the mutations. Expected rejections count as success. |
| `make reproduce` | Rebuild the producer if needed, regenerate into a temporary file and compare every byte. |
| `FC=~/lean/formal-conjectures make formal` | Compare the Lean data with the certificate, check the Lean file and print dependencies. Only propext, Classical.choice and Quot.sound occur. |

For direct standalone use with the supplied certificate run

```sh
make check
systemd-run --user --scope -q -p MemoryMax=6G taskset -c 0-3 ./check openings.txt
```

The checker prints `ACCEPT openings.txt` and exits successfully.
For a separate live comparison of the published prefix in Bash,
without storing the downloaded table, run

```bash
set -o pipefail
curl -fsSL https://oeis.org/A400009/b400009.txt |
  awk '/^[0-9]+ / && $1 <= 65 {print $1,$2}' |
  diff - <(head -n 65 openings.txt | cut -d' ' -f1,2)
```

## Prior work and scope

The [20 December 2026 recheck](PRIOR_WORK.md) found the
[OEIS table](https://oeis.org/A400009/b400009.txt) ending at 65,
existing public algorithms and no public extension past 65 in the
sources checked. The methods overlap with published work and the
scout already supplied the numerical prediction. Priority is uncertain.
This result gives no value beyond 76 and no general pattern for future
terms. Nothing was submitted or posted.
