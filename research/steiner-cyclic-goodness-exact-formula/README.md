# Exact cyclic goodness of Steiner triple systems

> **Checking status (21 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex) in a deep run, then attacked by an independent, deliberately hostile AI referee from a different vendor (Anthropic Claude) with its own code, plus a web prior-work audit. **Re-checked on our other machine** (21 December 2026) by a separate AI session: a clean Lean rebuild, and its own transcription of the constructions, exact at all 855 orders from 37 to 2,599. It also settled the two small open orders (L_c(25) = 8 and L_c(33) = 10), so the formula holds for **every admissible v ≥ 7**; see [small-orders/](small-orders/README.md). Not checked by any human.

**What is new, and prior work (21 December 2026).** This sharpens our [limit result](../steiner-cyclic-goodness-limit-5-18/README.md), which answered [Blackburn–Etzion Question 5](https://arxiv.org/pdf/2001.09103v3#page=36), to the **exact value L_c(v) = ⌊(5v+19)/18⌋ for every admissible v ≥ 7**: proved on paper and in Lean for v ≥ 37, and checked by computer for 7 ≤ v ≤ 33 ([small-orders/](small-orders/README.md)). The small exact values L_c(7..19) are due to Erskine–Griggs and Stinson–Veitch, with the impossibility of 4 at v = 7 and 9 due to Kreher and Stinson. At v = 21, [Erskine and Griggs](https://arxiv.org/pdf/2204.02732#page=8) had already shown L_c(21) ≥ 6. They tested the six known 4-chromatic systems and 1000 random ones, found none cyclically 7-good, and suggested that such a system may not exist. We found no prior claim of the formula. An independent [Opus referee](audit-opus/AUDIT.md) rebuilt every construction from the prose with its own code, for every admissible v from 37 to 700, with key counts up to v = 22,000, and found zero mismatches. Each construction is a genuine STS whose natural cyclic order is exactly U(v)-good. The referee read the general arguments, including the shift-by-one obstruction at residues 9 and 15, and the Lean proof rebuilt (standard axioms only). The minimality of the shift-3 structure is a paper proof only. Unpublished.

**Proved and checked in Lean 4.33.1.** For every $v\ge37$ congruent to 1 or 3 modulo 6,
```math
\boxed{L_c(v)=\left\lfloor\frac{5v+19}{18}\right\rfloor.}
```
The maximum is over all Steiner triple systems and cyclic orders. All five formerly unequal rows attain the [base upper bound](base/README.md).

| $v=18t+r$, $t\ge2$ | $L_c(v)$ | Smallest possible positive shift preserving the blocks in an optimal order |
|---|---|---|
| $r=1,3$ | $5t+1$ | 1 |
| $r=7$ | $5t+3$ | 1 |
| $r=9$ | $5t+3$ | 3 |
| $r=13$ | $5t+4$ | 1 |
| $r=15$ | $5t+5$ | 3 |

At residues 9 and 15 a shift by one would force the orbit of equally spaced triples. Its weight exceeds the available total at the proposed threshold. Using a shift by three instead lets us classify pairs by distance and starting position modulo three. At most 16 distances need this treatment. The symmetry assertion concerns the maximizing order. It leaves open other labelings of a given system.

## Proof and verification

* [Paper proof](proof.md) with construction tables, including the shift obstruction. [Prior-work screen](PRIOR_WORK.md) with coverage limits. No priority claim is made.
* [Exact.lean](lean/Exact.lean) proves `Cyclic.exact_witness` and `Cyclic.exact_formula`. The [axiom reports](lean/verified.txt) list only `propext`, `Classical.choice` and `Quot.sound`. See [formalization notes](lean/README.md) for scope and generation.
* [certify.py](certify.py) checks the [affine data](formulas.py) for every parameter by coefficient comparisons, endpoint cancellation and exact counts on colored keys. [check_text.py](check_text.py) compares the printed construction tables to the code. [check.py](check.py) separately checks the generator at all 1,188 admissible orders from 37 through 3,597 and develops every triple through order 357. All checks passed.
* [Search notes](discovery/README.md) explain how the substitutions were found. No search result is used as an exclusion.

Run from this directory with Python 3 and the installed Lean toolchain with prebuilt Mathlib.

```bash
export FC="$HOME/lean/formal-conjectures"
bash scope.sh bash lean/check.sh
bash scope.sh python3 certify.py
bash scope.sh python3 check_text.py
bash scope.sh python3 check.py
```

For an explicit witness, use `python3 -B design.py 45` for a starter list or `python3 -B design.py 45 --all` for every block. Replace 45 by any order in the theorem. Starter columns give translation step, number of translations and the three points. The cyclic order is always $0,1,\ldots,v-1$.
