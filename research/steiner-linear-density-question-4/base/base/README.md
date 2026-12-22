# Cyclic Steiner sequencings have limiting density 5/18

**Proved and checked in Lean 4.33.1.** Let $L_c(v)$ be the largest
cyclic goodness over all Steiner triple systems of order $v$ and all
orderings. For every $v\equiv1,3\pmod6$ with $v\ge37$,
```math
\left\lfloor\frac{5v+19}{18}\right\rfloor-2
\le L_c(v)\le
\left\lfloor\frac{5v+19}{18}\right\rfloor.
```
In particular $L_c(18t+7)=5t+3$ for every $t\ge2$, and the full limit
through admissible orders is $5/18$. This answers
[Blackburn and Etzion, Question 5](https://arxiv.org/pdf/2001.09103#page=36).
No priority claim is made. See [prior-work check](PRIOR_WORK.md).

The upper bound uses a weight on the shorter distance of each pair.
In an ordering one step beyond the bound, every block would have
nonnegative weight, while the total over pairs is negative. This
works for arbitrary systems. For the lower bound the constructions
are translation-invariant. Permuting the three coordinates of a
distance construction and changing at most six rows to at most six
new ones allows a short orbit at distance $v/3$ when needed.
Two small orders use direct lists. Explicit position pairs complete
both ends of the distance range.

## Finite results

For $v=18t+r$ with $t\ge2$, entries give bounds for $L_c(v)-5t$.
The three rows with matching bounds give exact results.

| $r$ | Condition | Lower | Upper |
|---|---|---:|---:|
| 1 | all | 0 | 1 |
| 3 | all | 1 | 1 |
| 7 | all | 3 | 3 |
| 9 | even $t$ | 1 | 3 |
| 9 | odd $t$ | 2 | 3 |
| 13 | even $t$ | 3 | 4 |
| 13 | odd $t$ | 4 | 4 |
| 15 | all | 3 | 5 |

The unequal rows remain undetermined here. The linear analogue in
Question 4 is outside the theorem.

## Proof and reproduction

* [proof.md](proof.md) contains a self-contained paper proof,
  including the position pairs usually obtained from the Skolem
  and hooked Skolem existence theorems.
* [Main.lean](lean/Main.lean) proves `Cyclic.upper` for arbitrary
  systems and orderings, `Cyclic.bounds` for the attained maximum,
  `Cyclic.exact_progression`, `Cyclic.exact_three`,
  `Cyclic.exact_thirteen` and `Cyclic.full_limit`. The
  [axiom reports](lean/verified.txt) list only `propext`,
  `Classical.choice` and `Quot.sound`. See
  [formalization notes](lean/faithfulness.md).
* [certify.py](certify.py) checks the unbounded families independently
  of Lean using affine expressions, with comparisons valid for every
  nonnegative value of the free variable. Taking first differences
  reduces equality of intervals of step one or two to cancellation
  of endpoints. [check_text.py](check_text.py) checks transcription
  of the main tables from code to prose.
* [check.py](check.py) checks the actual generator on every admissible
  order from 37 through 3597 (1,188 orders), including directed
  difference counts, windows and orbit lengths. It also develops all
  blocks and checks pair coverage through 249. Finite tests and
  [searches](discovery/README.md) are independent of the Lean proof.

Run from this directory using Python 3 and the installed Lean toolchain
with prebuilt Mathlib. The scope wrapper sets the memory and CPU limits.
The Lean check reads a single source file. It requires no build or
network access.

```bash
export FC="$HOME/lean/formal-conjectures"
bash scope.sh bash lean/check.sh
python3 -B certify.py
python3 -B check_text.py
bash scope.sh python3 -B check.py
```

To see a starter list with orbit sizes, run
`python3 -B design.py 43`. To stream every block at order 45, run
`python3 -B design.py 45 --all`. Replace the order by any admissible
$v\ge37$. The point order is always $0,1,\ldots,v-1$ read cyclically.
