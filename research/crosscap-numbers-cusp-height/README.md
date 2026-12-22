# Crosscap numbers from the height of the cusp

> **Checking status (22 December 2026):** computer-assisted proof with interval arithmetic. Written by an AI agent (OpenAI GPT-6.3 Astra, via Codex), then attacked by a separate AI referee from another vendor (Anthropic Claude), which recomputed all heights with its own code, found no mathematical error and asked for corrections to credit, wording and the files shipped, all applied. **Re-checked on our other machine by a separate AI session** (Anthropic Claude) with its own programs: all 573 heights, the link between diagram and cusp for the 22 knots, and all 22 upper bounds, the last without Regina. **No human expert has reviewed it.**

We determine the crosscap numbers of 22 knots with 11 or 12 crossings. In the [KnotInfo](https://knotinfo.org/) tables of 16 December 2026 each of them is only known to lie in a range. The same method raises the lower end of 572 of the 573 crosscap ranges in those tables.

## The result

The **crosscap number** $`C(K)`$ of a knot $`K`$ in the three-sphere is the smallest first Betti number $`b_1`$ of a connected nonorientable surface with boundary $`K`$. A Möbius band has $`b_1=1`$. A disk with $`n`$ bands attached has $`b_1=n`$. It is the nonorientable counterpart of the genus.

**Theorem.**

- $`C=3`$ for 12n_113.
- $`C=4`$ for 11n_179, 12n_140, 12n_201, 12n_206, 12n_227, 12n_266, 12n_364, 12n_365, 12n_669, 12n_671, 12n_682, 12n_698, 12n_766, 12n_771, 12n_781, 12n_788, 12n_819, 12n_847, 12n_865, 12n_882 and 12n_883.

KnotInfo lists 12n_113 as [2,3] and the other 21 as [2,4]. The upper bounds were known. The lower bounds are the new part, as far as we found.

## Method

The complement of a hyperbolic knot has a cusp: a neighborhood of the knot, taken inside the hyperbolic complement, whose boundary is a flat torus. Take any embedded one. Let $`|m|`$ be the length of the meridian on this torus, and put

```math
H=\frac{\text{area of the cusp torus}}{|m|}.
```

This is the height of the torus over the meridian. Every connected surface with boundary $`K`$, orientable or not, satisfies

```math
H\le 6(b_1-1).
```

So $`H>12`$ forces $`b_1\ge4`$, and $`H>6`$ forces $`b_1\ge3`$. For surfaces that are essential, the inequality follows from published results of Agol, Lackenby, Burton and Kalfagianni, and Ichihara. We add the reduction from an arbitrary surface to an essential one, by standard surgery arguments.

KnotInfo lists the maximal cusp volume $`V`$ and the meridian length, and $`H=2V/|m|`$. These numerical values already point to the same 22 knots and the same 572 ranges. For example, they give 12.085 for 11n_179 and 12.469 for 12n_669. But they are floating-point values and prove nothing. Here, for each knot, a certificate made of integers is checked with interval arithmetic, which proves that the hyperbolic structure exists and that $`H`$ lies above the stated bound. For 11n_179 and 12n_669 there is a second certificate that is checked with integer arithmetic alone.

For the upper bounds we give explicit surfaces: state surfaces for nine knots and normal surfaces for thirteen. The full argument is in [proof.md](proof.md).

## The 573 ranges

The table counts the ranges in KnotInfo by their new lower bound.

| Range in KnotInfo | New lower bound 3 | New lower bound 4 | Now exact |
|---|---:|---:|---:|
| [2,3] | 1 | 0 | 1 |
| [2,4] | 242 | 21 | 21 |
| [2,5] | 115 | 183 | 0 |
| [2,6] | 0 | 9 | 0 |
| [3,5] | 1 | 1 | 0 |

The one range that does not improve is 12n_556, already listed as [3,5]. Its largest possible height is between 10.996229 and 10.996232, below 12.

These are 572 improved KnotInfo entries, not 572 bounds that nobody knew. Seong-Jin Lee ([arXiv:2611.04243](https://arxiv.org/abs/2611.04243), Proposition 3.1(a) and Table 3) proved that the nonorientable four-genus of 12n_888 and 12n_626 is 3. The crosscap number is at least as large. So the bound 3 for 12n_888 already followed from Lee's work, and so did the step from 2 to 3 for 12n_626, where we obtain 4.

## Consistency tests

- **Known values.** KnotInfo gives a single crosscap number for 2,397 hyperbolic knots. The bound contradicts none and equals the value 528 times. In 131 of these rows the bound is only 2, which holds for every hyperbolic knot. The other 2,266 rows test a bound of at least 3, and 469 of those are equalities. If the constant 6 were replaced by 5, 25 rows would contradict the crosscap number, and 3 more would contradict twice the genus.
- **Alternating knots with 13 crossings.** We compared the bound with the crosscap numbers of 4,877 hyperbolic knots, computed from state surfaces. There is no contradiction, and there are 336 equalities, 5 of them with a bound of only 2. The table of these crosscap numbers is not new. Bahena, Kindred and Parsley ([arXiv:2512.09887](https://arxiv.org/abs/2512.09887)) published it earlier.

## How to check it

You need Python 3.12, a C++ compiler and the packages in `requirements.txt`. No search has to be repeated. The checks take a few minutes.

```
python3 -m venv .venv
.venv/bin/pip install -r requirements.txt
PYTHON=$PWD/.venv/bin/python ./run.sh
```

| Program | What it checks |
|---|---|
| `check_two_knots.py` | The integer certificates of 11n_179 and 12n_669. Needs only Python. |
| `check.py` | Heights and surfaces of all 22 knots. Uses `check_upper.py`. |
| `check_report.py` | That the table in `proof.md` agrees with the certificates. |
| `mutate_two_knots.py`, `mutate.py` | That damaged certificates are rejected. |
| `pairs.py` | The heights of three pairs of knots to 30 decimals (see [CONJECTURES.md](CONJECTURES.md)). |
| `tables.py` | All 7,847 rows of the three CSV files. Uses `alternating.py` and `states.cpp`. |

The Lean files are checked with the commands in [lean/README.md](lean/README.md). They cover the state surfaces and the arithmetic of the table, and no geometry.

One comparison needs two data files by Thomas Kindred that are not included here. `compare_labels.py` compares our values for alternating 13-crossing knots with an older list by Kindred. Run `download_comparison_data.py` first, which fetches two files and checks their SHA-256 sums. Nothing in the proof or in `run.sh` uses them. The two lists agree on 4,677 of the 4,678 knots they share. The exception is the torus knot 13a_4878, called 13_0 there, whose crosscap number is 1. The later data of Bahena, Kindred and Parsley already have the correct value.

## Files

- `proof.md`: statement and proof.
- `PRIOR_WORK.md`: earlier work and credits. `CONJECTURES.md`: what stays open.
- `two-knots/`: integer certificates for 11n_179 and 12n_669.
- `geometry/`: certificates for the heights. Twenty are single JSON files. The other 7,827 are in four compressed archives, which the programs read directly.
- `upper/`: the surfaces for the other twenty knots.
- `ranges.csv`, `known.csv`, `alternating.csv`: our bounds. The columns `lower`, `upper` and `genus` come from KnotInfo, except that the crosscap numbers in `alternating.csv` are computed here. Heights are in millionths.
- `lean/`: Lean files.
- `discovery/`: the programs that found the certificates. The proof does not use them. Run them inside that folder. `upper_search.py` also needs `highspy` 1.16.1.
- `audit-opus/`: the two AI reviews and the reviewer's own programs.

## Limits

- The proof relies on published theorems of Agol, Böröczky, and Gordon and Luecke, among others.
- Our own proof of the lower bounds, except the second proof for 11n_179 and 12n_669, relies on SnapPy and Spherogram to build the knot exterior from the diagram, and on the ball arithmetic of FLINT/Arb. The thirteen normal surfaces rely on Regina. The second check on another machine used none of these programs for the 22 knots. It mapped each knot group to the certified manifold numerically, with relations holding to 118 decimals, and found state surfaces for the thirteen knots after 1 to 15 Reidemeister moves. For 15 of the 573 ranges the step from diagram to cusp still rests on SnapPy alone.
- The other 551 ranges stay open. Their upper ends and all genera are quoted from KnotInfo and were not checked.
- The results concern surfaces in the three-sphere, not in the four-ball.
- We found no earlier determination of the 22 values, but some sources could not be searched. [PRIOR_WORK.md](PRIOR_WORK.md) says which.
- The AI reviews were made on two earlier drafts, one for two knots and one for twenty. The merged text was then reviewed once more by an AI session, which found no mathematical error. It could not open the cited papers.

## Use of AI

The proofs and the programs were written by an AI system (OpenAI's GPT-6.3 Astra). Another (Anthropic's Claude) wrote the reviews, merged the two drafts into the present text, adapted the programs to this folder and wrote this page. The work was done under the direction of Finnegan Norris.
