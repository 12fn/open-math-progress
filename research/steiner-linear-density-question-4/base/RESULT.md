# Exact cyclic goodness of Steiner triple systems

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
