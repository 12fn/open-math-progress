# Exact ranks on seven qubits and improved lower bounds for odd rings

> **Checking status (20 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex), attacked by an independent AI referee from a different vendor (Anthropic Claude) that wrote its own code, and audited for prior work on the web. Not checked by any human.
>
> **Second-machine check (20 December 2026):** **All six 12-term sums CONFIRMED** with independent code. **Rank 12 is CONFIRMED for classes 40, 42 and 44** (cuts recomputed, argument read). **For classes 39, 41 and 45 the independent count reaches only 11;** rank 12 there rests on the leaf argument of §6, which our Opus referee checked but the second machine did not (verify.py replays cleanly). The nine-qubit rows and the ring family were replayed or not checked. Prior work was not re-audited there.


**Verdict — the lower-bound milestone in item 4 is met.** All six target seven-qubit ranks are exactly 12. The stronger question of the exact rank of every odd cycle remains open here.

**Prior work and verification (audited 20 December 2026).** Schatzki, Ma, Solomonik and Chitambar give the upper bounds; in particular the seven-cycle's 12 was already explicit. **New: the matching lower bounds (exact rank 12 for all six classes) and improved odd-ring lower bounds** (11, 22, 43, 86, 170, 339 for m = 3..8, tending to (240/181)·2^m, versus 2^m + 1). An independent [Opus referee](audit-opus/AUDIT.md) checked every 12-term sum in exact Gaussian integers, re-derived the lower-bound certificates via the stabilizer formalism, and reproduced the 165-row census. The class list was re-checked live against Danielsen's entanglement database on 20 December 2026 (164 inputs, IDs and edges match). Unpublished.

## What is settled

The source is [Schatzki, Ma, Solomonik and Chitambar, arXiv:2209.06320v2, §IV, p. 9](https://arxiv.org/pdf/2209.06320#page=9). The exact sentence, typeset with its printed exponent, is

> Based on numerical CP decomposition, we suspect $`\operatorname{rank}(|R_{2n+1}\rangle)=3\cdot2^n`$, but the question remains open.

Their own [Theorem II.1 and Proposition II.2](https://arxiv.org/pdf/2209.06320#page=3) give an upper bound of $`3\cdot 2^{n-1}`$, so the literal guess is already contradicted there. I take the substantive question to be the rank within the proved interval. I establish equality with **the upper bound** for five and seven sites, and improve the lower bound for all larger odd rings. The catalogue target comes from the shortlist, §4 (unpublished note), not a conjecture stated by those authors.

The exact milestone there is

> Seek **at least 10 on all six open seven-qubit rows and at least 18 on most nine-qubit rows with lower endpoint 4**. The bigger prize is a constant-factor gain on the ring family.

I use unrestricted complex tensor rank with one factor per qubit, as in equation (1). There is no restriction to stabilizer products, and no border-rank claim.

| Input | Certified result |
|---|---|
| Five-cycle | 6 |
| Seven-qubit classes 39, 40, 41, 42, 44, 45 | 12 each, including the heptagon 40 |
| Nine-cycle, class 288 | 22–24 |
| All 158 selected nine-site rows, including 288 | 113 at least 22, another 43 at least 21 |
| Remaining 487, 533 | 16–24, with 17 and 19 excluded. See the shared prism reduction in §8. |

For $`m\ge3`$, let $`D_m=4+2(m-1)/(3m-1)+2(m-2)/(3m-4)+16/7`$. Then
```math
r(C_{2m+1})\ \ge\ \frac{3D_m}{2(1+D_m)}\,2^m .
```
The coefficient tends to $`240/181`$, about 1.326. The stronger rounded inequality is (5) of [proof.md](proof.md). The previously published lower bound was $`2^m+1`$. No optimality of this new lower bound is claimed.

The [row-level results](bounds.tsv) have columns ID, proved lower bound, certified upper bound. A dash means no upper certificate submitted. There are 24-term product sums for 115 nine-site rows. [graphs.txt](graphs.txt) identifies the exact inputs as site count, ID, catalogue interval and two-digit edges with zero-based endpoints. These are the minimum-edge representatives from [Danielsen's database](https://www.codetables.de/larsed/entanglement/), selected by the sixth field. The extra ID 8 in the results denotes the standard five-cycle used here.

## Why the bounds hold

A one-qubit contraction killing k product terms leaves a matrix of rank at most half the full rank on suitable cuts. The number k must account for both the rank drop and the linear relations visible on those terms. This forces competing Pauli eigenrays to appear in the same global product decomposition. The heptagon produces a contradiction by propagation around the cycle. On the three leaf graphs a separate argument uses off-diagonal cancellation and a five-qubit obstruction. The infinite proof adds the constraints from chains of overlapping cuts. See [the full proof](proof.md).

## Trust and limitations

This is a mathematical proof with independently checked finite inputs. The checker builds the sign tensor from the edges, verifies orthogonality and Pauli actions directly, and evaluates every upper decomposition using Gaussian integers. The search instead uses binary stabilizer products, vertex covers and local complementations. The upper-bound search is deliberately bounded. No inference of impossibility is made from a search miss.

There is also a **partial Lean 4.33.1 verification** of the rank inequality with binary penalties, arithmetic and heptagon implications, and the binary certificate predicates across the census. The kernel checks are independent of the direct amplitude calculation. They do not formalize the entire CP-rank proof. In particular the connection from product decompositions to the Lean hypotheses, the leaf and prism dimension arguments, the infinite proof and the upper sums rely on the paper proof or standalone checker. See [lean/faithfulness.md](lean/faithfulness.md).

The [prior-work recheck](PRIOR.md) found no result already settling these improvements. Existing ingredients include the ring upper bound, stabilizer marginals and the Lovitz–Petrov splitting theorem. Several indexes restricted access, including the direct Left to Solve catalogue. Priority is not certified.

## Reproduction

Run from this directory. Python 3.12 with the standard library suffices. All check data are local. The full command includes Lean and prints the axiom dependencies. I ran it successfully using the supplied Mathlib checkout. All printed dependencies are subsets of propext, Classical.choice and Quot.sound.

```sh
FC=~/lean/formal-conjectures bash check.sh
```

For the Python checks alone, including eight independently rejected modifications, run

```sh
FC= bash check.sh
```

To reproduce the per-row table, verify the online mapping, or regenerate the search output, the following commands are independent of one another. The two catalogue commands read the published tables in memory. Only the regeneration command rewrites the four generated JSON files. The prism permutation in `prism.json` is supplied directly.

```sh
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
systemd-run --user --scope -q -p MemoryMax=6G python verify.py |
  awk '/^[0-9]+ / {print $1 "\t" $2 "\t" $3}' | cmp - bounds.tsv
python fetch.py | cmp - graphs.txt
python catalogue.py
systemd-run --user --scope -q -p MemoryMax=6G python construct.py
```

Regeneration reproduced `cuts.json`, `heptagon.json`, `leaves.json` and `products.json` byte for byte. The generator prints the preliminary counts from (4) before the four special upgrades. Run the full check again after regeneration. It also recomputes the Lean literals and compares them with `lean/Cases.lean`. The research log, conjecture and follow-up are in [NOTES.md](NOTES.md), [CONJECTURES.md](CONJECTURES.md) and [ESCALATION.md](ESCALATION.md).
