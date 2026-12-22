# A371505 at 15 and 16

> **Checking status (20 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex), then attacked by an independent AI referee from a different vendor (Anthropic Claude) that wrote its own code, plus a web prior-work audit. Re-checked on our other machine (a separate AI session, 2026-12-20: own diagram-level brute force for k ≤ 8, own antichain count for k ≤ 16, clean Lean rebuild); not checked by any human.

**Prior work and verification (20 December 2026).** We found no earlier computation of n₁₅ or n₁₆. One 2025 citing work could not be identified, so priority is not fully certain. An independent [Opus referee](audit-opus/AUDIT.md) built the monoid from the definition and brute-forced n_k for k ≤ 7. It checked the closure structure against the paper's Theorem 3.4 for k ≤ 12, and recomputed with a different recurrence: it reproduces k = 1–14, including the published 29,789,119 and 2,525,655,957, and gives exactly the values for k = 15 and 16. Unpublished.

**Verdict — solved for both requested orders.**

| $k$ | Number $n_k$ of intermediate submonoids |
|---:|---:|
| 15 | **296,674,841,799** |
| 16 | **160,648,537,149,776** |

## Exact target

R. Orellana, F. Saliola, A. Schilling and M. Zabrocki, *The lattice of submonoids of the uniform block permutations containing the symmetric group*, [arXiv:2405.09710v1, §6.3, p. 14](https://arxiv.org/pdf/2405.09710#page=14), define the quantity as

> the number of submonoids of $\mathcal{U}_k$ containing $\mathfrak{S}_k$ (i.e. $`n_k:=\#\{M:\mathfrak{S}_k\subseteq M\subseteq\mathcal{U}_k\}`$)

The [OEIS entry A371505](https://oeis.org/A371505) states

> Number of sub-monoids of the monoid of uniform block permutations of size n that contain the symmetric group S_n.

The paper tabulates $k=1,\ldots,14$. The requested problem extends this table at exactly the next two indices. There is no numbered open question for these indices in the paper. Size means the number of positions. The count is of subsets closed under multiplication, with both endpoints included. There is no quotient by isomorphism.

## Evidence and trust level

* [Proof](proof.md) gives a self-contained paper proof reducing the monoid question to antichains. It explains the weak inequality in Theorem 3.4 despite the strict sign in the summary in Theorem 1.1.
* [C++ generator](count.cpp) builds lower cones by merges, then counts independent sets. The small [15](cert/15.txt) and [16](cert/16.txt) certificates include every lower cone and the subtotals by first antichain member. They require recomputation of the subtotals.
* [Python verifier](check.py) stands alone. It builds integer partitions independently, tests refinement by packing and counts downsets using exact integers. It checks every subtotal and recomputes the full count. The two implementations also agree with the complete published prefix. [Mutation tests](mutate.py) reject five kinds of corruption at each target, including two wrong subtotals with the right sum.
* **Lean 4.33.1 kernel verification** covers the entire finite count for both orders, including the set of types, their order and the counting algorithm. See [Results.lean](lean/Results.lean), [Specification.lean](lean/Specification.lean) and [faithfulness.md](lean/faithfulness.md). The only dependencies reported by `#print axioms` for `UBP.order15`, `UBP.order16` and `UBP.census_spec` are `propext`, `Classical.choice` and `Quot.sound`. Separate [negative tests](lean/negative.py) change a numerical claim in each order and check that Lean rejects it.

The result combines a mathematical proof and a kernel-checked enumeration. The step interpreting the reduced partitions and identifying antichains with submonoids is on paper. There is no Lean formalization of diagram multiplication here. The C++ and Python implementations need not be trusted to accept the Lean count. No extrapolation to higher orders is made.

## Replay

Run from the directory containing this file. The wrapper [run](run) uses `systemd-run --user --scope -q -p MemoryMax=6G`, CPU affinity 0–3 and a local temporary directory. The test environment used Python 3.12, GNU C++ 13, and the requested Lean and prebuilt Mathlib. The checks require no web access.

**One command** runs the standalone checks, regenerates the C++ certificates into temporary files for byte comparisons, rebuilds all Lean proof modules and runs both sets of mutation tests.

```bash
FC=~/lean/formal-conjectures ./run ./replay
```

For the standalone checker alone, only Python with its standard library and the text certificates are needed.

```bash
./run python3 check.py
./run python3 mutate.py
```

For a single case use e.g. `./run python3 check.py 16 cert/16.txt`. The generator alone can be run as follows.

```bash
./run g++ -std=c++20 -O3 -march=native count.cpp -o count
./run ./count 15 | cmp - cert/15.txt
./run ./count 16 | cmp - cert/16.txt
```

For just the Lean verification, use the supplied source files. This rebuilds local object files in dependency order. `env` takes its Mathlib paths from the existing `FC` checkout and runs the pinned Lean version with one worker.

```bash
(
  export FC=~/lean/formal-conjectures
  cd lean
  ../run ./verify
  ../run python3 -B negative.py
)
```

To regenerate the numerical Lean **sources** before verifying, run `(cd lean && ../run python3 -B produce.py)`. This uses the certificates, two fixed permutations and the partition enumerator from the checker. It overwrites the generated graph, label, batch and order modules. All generated information is checked by the proofs. Neither regeneration nor the variable-order optimization is required for checking.

## Prior work and scope

[Prior-work review](PRIOR.md) records the recheck and its limits. I found no earlier answer at either requested order. The reduction to antichains and the smaller table are due to the authors. The local scout had already proposed the number at 15. This work verifies it and supplies the verified count at 16. Priority is uncertain because coverage of citations and public claims is incomplete.
