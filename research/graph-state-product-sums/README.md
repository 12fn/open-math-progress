# Shorter product sums for graph-state classes 19, 586 and 3718

> **Checking status (20 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex), attacked by an independent AI referee from a different vendor (Anthropic Claude) that wrote its own code, and audited for prior work on the web. Not checked by any human.
>
> **Second-machine check (20 December 2026):** **All five sums CONFIRMED exactly.** The class-586 lower bound of 20 and the class identifications were not checked. Prior work was not re-audited there.


**Verdict — DONE for item 6.** All three requested lengths are achieved by explicit exact identities. Two admit still shorter sums. The minimum ranks of the three states remain undetermined here.

**Prior work and verification (audited 20 December 2026).** Published results (Hein–Eisert–Briegel; Schatzki–Ma–Solomonik–Chitambar) already imply product sums of lengths 12, 48 and 96 for classes 19, 586 and 3718. **So class 19's 12 is not new.** The improvements are **32 terms for class 586** and **64 for class 3718**. An independent [Opus referee](audit-opus/AUDIT.md) verified all five sums exactly over the integers on every entry, and showed that corrupting one weight or edge fails the check. It corroborated the class identifications through LC-orbit invariants and re-derived the 586 lower bound of 20. Unpublished.

| Global class | Qubits | Catalogue rank interval | Requested sum | Best sum here | Proved complex rank interval |
|---|---:|---:|---:|---:|---:|
| [19](https://www.codetables.de/larsed/entanglement/entanglement6) | 6 | 8–16 | [12](certificates/19.txt) | [12](certificates/19.txt) | **8–12** |
| [586](https://www.codetables.de/larsed/entanglement/entanglement9) | 9 | 16–64 | [48](certificates/586-single.txt) | [32](certificates/586.txt) | **20–32** |
| [3718](https://www.codetables.de/larsed/entanglement/entanglement10) | 10 | 32–128 | [96](certificates/3718-single.txt) | [64](certificates/3718.txt) | **32–64** |

The best Schmidt-measure upper bounds here are $\log_2 12$, $5$ and $6$. All factors in the five linked sums are real. The lower bound for 586 uses five incompatible Pauli constraints and a dimension lemma for projections of arbitrary products.

## Exact statement settled

SHORTLIST.md, item 6 (unpublished note) says

> Produce explicit product-sum certificates lowering **16 to 12, 64 to 48 and 128 to 96**, respectively.

The numerical challenge is the scout's formulation. The source paper [Cabello et al., Sec. II, p. 3](https://arxiv.org/pdf/1011.5464#page=3) describes the Schmidt-measure field with the words “upper and lower bounds are given where the exact value is unknown”. The corresponding [supplement](https://www.codetables.de/larsed/entanglement/) has these exact row prefixes, with whitespace normalized.

```text
19   2   6  (9,3,1)  - 3<4
586  567 9  (15,4,2) - 4<6
3718 6   10 (21,5,1) - 5<7
```

The two entries around `<` are bounds on the base-two logarithm of product rank. [Adcock et al., Table 2](https://arxiv.org/pdf/1910.03969#page=7) explain this notation. All inequalities in the results table are inclusive.

## How the construction works

Set $F_G(x)=(-1)^{\sum_{uv\in E}x_u x_v}$. For binary parities $s,t$,
```math
F_G=(-1)^{st}F_G+2\,{\bf1}_{s=t=1}F_G .
```
Choosing the two endpoint bits of edge 01 removes that edge from the first summand and pins both bits in the second. Different independent sets give the two product expansions. Choosing two **two-bit** parities instead cancels a whole four-edge subgraph in each of the larger cases. See [proof.md](proof.md) for all five choices, the product formula, the lower bounds and the additional catalogue proof.

Every linked text file above has one integer weight and one word per product. The four letters `0 1 + -` mean $(1,0),(0,1),(1,1),(1,-1)$ respectively, in vertex order from 0. The sum equals $F_G$ exactly. Multiply by $2^{-n/2}$ for the normalized state.

## Additional finite result

I applied these ideas to the supplementary files on 5 through 10 vertices. Of the 932 rows carrying a Schmidt-measure interval, **927 have a certified improvement over the listed upper bound**. In **407** of them the product count matches the exhibited cut rank, certifying the **exact complex rank**. Seven eight-qubit classes have rank 16 and 400 ten-qubit classes have rank 32 by these matching certificates. This comparison is to the specified catalogue, with no assumption that every improvement is new.

* [bounds.csv](certificates/bounds.csv) lists each improved ID and the cut lower bound, old upper bound, certified upper bound and equality flag. The cut column alone does not incorporate the stronger lower bound for 586.
* [batch.txt](certificates/batch.txt) contains the actual products and cuts in the format specified in [proof.md](proof.md#additional-catalogue-calculation). [instances.txt](instances.txt) gives only the derived mathematical inputs. The batch uses its own witnesses and can choose different sums for a given class.
* The five omissions are 574, 578, 582, 583 and 584. No impossibility conclusion follows. No 11- or 12-qubit coverage is asserted.

## Trust and reproduction

**Primary upper bounds — high confidence.** A short algebraic proof, independent exhaustive integer expansion of all five sums and Lean 4.33.1 kernel checks of the corresponding complex existence statements agree. The five declarations use only `propext`, `Classical.choice` and `Quot.sound`. [Lean faithfulness](lean/faithfulness.md) explains the definitions and limits.

**Lower bounds and batch — paper proof with exact finite checks.** [check_lower.py](check_lower.py) verifies the finite premises of the 586 argument. [verify_batch.py](verify_batch.py) checks the Gaussian-integer sums, binary cuts, CSV and totals. These results have no Lean claim. All three mathematical checkers are standalone standard-library programs independent of the search and of one another. The publication-to-input correspondence remains a source transcription question. An independent live audit passed on 20 December 2026.

Run from this directory using Python 3.10 or newer. The following offline command builds the Lean proof and runs all mathematical checks and mutations. It reads the user's existing Mathlib build.

```bash
export FC=~/lean/formal-conjectures
systemd-run --user --scope -q -p MemoryMax=6G ./verify.sh
```

Or run the parts separately, in this order for the Lean mutation.

```bash
python3 check.py
python3 check_lower.py
python3 verify_batch.py
systemd-run --user --scope -q -p MemoryMax=6G lean/run.sh
systemd-run --user --scope -q -p MemoryMax=6G python3 mutate.py --lean
```

The Python-only mutation run is `python3 mutate.py`. It negates every individual weight in each primary file in turn and deletes a product. It corrupts the eigenoperator tests, tests bad graph data, and modifies a coefficient and a cut separately for every batch row. The extra Lean test checks the original 19 declaration and rejects a changed first coefficient.

The optional live audit `python3 audit_sources.py` reads the six published tables in memory, compares all interval inputs and the three primary graph transcriptions and tests a corrupted interval. The proof files and offline checks require no network.

For optional rediscovery with a C++17 compiler, run

```bash
systemd-run --user --scope -q -p MemoryMax=6G ./regenerate.sh
systemd-run --user --scope -q -p MemoryMax=6G ./verify.sh
```

Regeneration rewrites the product files, CSV, search paths and Lean instance source. It prints the five selected lower-bound words and cuts for comparison to [lower586.txt](certificates/lower586.txt), whose eigenvalue signs are checked directly. The regenerated files matched byte for byte here. Search arithmetic and heuristic pruning are outside the trusted checks.

## Priority and limitations

[PRIOR_WORK.md](PRIOR_WORK.md) records the recheck and access limits. I found no source already settling the requested triple. The result for 19 follows readily from [Schatzki et al., Proposition II.2](https://arxiv.org/pdf/2209.06320#page=4) and standard graph operations. That proposition already supplies the same bounds for odd-cycle rows 8, 40 and 288 in the batch. Closest-product measures and a minimum number of terms in a fixed basis do not in general determine unrestricted complex product rank. I make no claim that the three main upper bounds are optimal or that all catalogue comparisons have publication priority.
