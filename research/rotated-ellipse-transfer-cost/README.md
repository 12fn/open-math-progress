# Turning an elliptical orbit: how much does the simple transfer waste?

**In plain English.** A satellite flies on an ellipse. We want the same ellipse turned by some angle in its own plane, with two short engine burns and one new ellipse in between. A simple symmetric choice for the burns has a neat formula. How much more fuel, measured as total change of speed, does it need than the best choice?

**Example.** Take an ellipse like a Molniya orbit (eccentricity 0.724) and turn it by 1°. One burn where the two ellipses cross costs about 70.8 m/s. The simple two-burn transfer costs 35.4 m/s. The best transfer we found costs 30.8 m/s, so the simple one is about 15 percent more expensive. We prove that the true figure is between 14.8 and 17.0 percent.

For orbits that are nearly circular the simple transfer is almost perfect. For very stretched orbits it can be many times too expensive, and we describe how the ratio grows.

> **What matters in practice** is the table at fixed eccentricity below, not the growth to infinity. The large ratios belong to tiny costs on orbits so long that the model of a single attracting body no longer applies.

> **Checking status (22 December 2026):** hand proofs, with interval arithmetic for the bounds and ordinary floating-point searches for the best transfers. **Nothing is checked in Lean.** Written by one AI agent (OpenAI's GPT-6.3 Astra), then checked by a separate AI referee (Anthropic's Claude), which rederived the formulas, searched for better transfers with its own programs and flew the examples by numerical integration. It found the mathematics right and asked for changes in wording, which are made here. **No human expert has reviewed it.**

> **Prior-work audit (22 December 2026): partly known.** The source already compares the same costs numerically, and the best transfers of this kind have been studied since the 1950s. That the ratio is unbounded follows quickly from known ingredients. The audit found no earlier statement of the results below, but **the closest old paper, by Plimmer, has not been read**, and other old texts were seen only indirectly. We make no claim of priority.

## The source

Avendaño, Martín-Molina, Martín-Morales and Ortigas-Galindo, *Algebraic Approach to the Minimum-Cost Multi-Impulse Orbit-Transfer Problem*, J. Guidance, Control, and Dynamics 39 (2016), 1734–1743, [DOI 10.2514/1.G001598](https://doi.org/10.2514/1.G001598), [arXiv:1508.02243](https://arxiv.org/abs/1508.02243). The simple transfers are formula (30) of the arXiv version. In §6.1 (arXiv version, p. 15) the authors compare them with the best transfers they computed, for eccentricities 0.1 to 0.9 and rotations in steps of 5°, and write that "they are no more than 10% worse for eccentricities below 0.6 and up to a 55% worse for higher eccentricities".

**What stands.** The scan is correct as a comparison of the plotted formulas, and we get the same numbers. The authors claim nothing beyond their grid. Their algebraic method, their symmetric solutions and their other results are not affected.

**One addition.** At eccentricity 0.9 and rotations from 35° to 110°, the cheaper of the two formulas in (30) describes a transfer orbit that is not an ellipse. If only elliptic transfers are allowed, the largest ratio we found on the same grid is about 2.264, at eccentricity 0.9 and 110°. For eccentricities up to 0.8 nothing changes.

## What is proved

The best cost is taken over all transfers in the plane with two burns and one intermediate ellipse, flown in either direction, with free timing. The simple cost is the cheaper elliptic choice in (30). R is the simple cost divided by the best cost, and e is the eccentricity.

1. **How R grows.** Choose a small x and take

```math
e=\sqrt{1-x^2+x^6},\qquad \text{rotation}=2\arctan\!\big(x^3/\sqrt{1-x^2}\big).
```

As x tends to 0, the simple cost is about $`x^3`$, the best cost about $`2x^4`$, and $`R`$ is about $`1/(2x)`$. (Costs are in units of $`\sqrt{\mu/p}`$, with μ the strength of gravity and p the semilatus rectum of the ellipse.) We give the transfer explicitly and prove that no other can be better in the limit. R also grows without bound however e tends to 1 and the rotation to 0.

2. **Small rotations.** For a fixed eccentricity $`0<e<1`$ and a rotation tending to 0, R tends to $`M(e)/2`$, where

```math
M(e)^2=\max_{-1\le v\le1}\left[1+(1-v^2)\left(\frac{2}{1+ev}+\frac{1}{(1+ev)^2}\right)\right].
```

3. **Verified bounds at 1°.** Interval arithmetic encloses the true ratio:

| Eccentricity | Limit at 0° | Verified bounds for R at 1° | Example | Simple → best found |
|---:|---:|---:|---|---:|
| 0.2 | 1.007 | 1.0068 to 1.0094 | | |
| 0.5 | 1.051 | 1.0511 to 1.0597 | | |
| 0.724 | 1.147 | 1.1482 to 1.1693 | Molniya-like orbit | 35.36 → 30.80 m/s |
| 0.9084 | 1.488 | 1.4918 to 1.5818 | orbit of the size of NASA's MMS Phase 2B | 41.33 → 27.70 m/s |

The same method gives bounds on both sides in 508 of the 807 cases computed. They are sharp for small rotations and weak elsewhere.

**Unboundedness by itself is a short consequence of known facts.** Fix a rotation of 60° and let e tend to 1. The simple cost stays above a positive number. A transfer described in a [public discussion](https://space.stackexchange.com/questions/19910/optimal-change-of-argument-of-periapsis), making the orbit circular at its far point and stretching it again at the new far point, has a cost that tends to 0. The rate, the limit in 2 and the bounds in 3 are the content here.

## Table: simple cost divided by the best cost found

These are numerical estimates, not proofs of optimality. A star means that the cheaper formula is not elliptic there and the other one is used.

| Eccentricity | 1° | 5° | 20° | 45° | 90° | 180° |
|---:|---:|---:|---:|---:|---:|---:|
| 0.2 | 1.007 | 1.007 | 1.007 | 1.006 | 1.004 | 1.000 |
| 0.5 | 1.051 | 1.052 | 1.054 | 1.053 | 1.037 | 1.000 |
| 0.724 | 1.148 | 1.152 | 1.164 | 1.170 | 1.128 | 1.000 |
| 0.8 | 1.222 | 1.229 | 1.249 | 1.262 | 1.205 | 1.000 |
| 0.9 | 1.453 | 1.468 | 1.511 | 1.852* | 2.165* | 1.000 |
| 0.95 | 1.832 | 1.852 | 2.084* | 2.391* | 2.839* | 1.000 |

More cells are in [map.svg](map.svg), and all 800 are in [map.csv](map.csv).

**Where the large ratios live.** On the path in 1, with the near point 7378 km from Earth's centre, a ratio of 2.4 needs a far point at 724,000 km (41.7 → 17.1 m/s). A ratio of 5.0 needs 2.9 million km (5.2 → 1.05 m/s), outside the region where Earth's gravity dominates.

**No mission constraints are included.** Flight time, minimum altitude, perturbations and how burns are carried out are all ignored. The examples are hypothetical rotations of orbits of a known size. They are not manoeuvres that these missions flew.

## What is ours and what is not

- **Avendaño, Martín-Molina, Martín-Morales and Ortigas-Galindo:** the setting, formula (30), the comparison and the scan.
- **The older literature on optimal transfers:** the symmetric two-burn transfer between equal, rotated ellipses, credited in later surveys to Lawden (1952, 1962) and Plimmer. The cubic equation behind the maximum in 2 also appears in work of Marchal, in a related role.
- **Ours, as far as we found:** the rate in 1 with a matching lower bound that needs no symmetry assumption, the limit in 2, and the verified bounds.

**Not read:** R. N. Plimmer, [DOI 10.1007/978-3-662-39914-9_79](https://doi.org/10.1007/978-3-662-39914-9_79), pp. 911–932, which treats identical ellipses with different orientation. Only its abstract and preview were available. It may contain some of this.

**Seen only indirectly,** through excerpts, search copies or later accounts: Lawden (1952, 1962), Bender (1962), Gobetz, Washington and Edelbaum ([NASA CR-636](https://ntrs.nasa.gov/citations/19660030604), 1966), Gobetz and Doll ([survey](https://ntrs.nasa.gov/citations/19680026430), 1968), [Marchal](https://orbi.uliege.be/handle/2268/206013), Marec, and Phong and Sweetser (2005).

## Check it yourself

```sh
sh check.sh        # under a minute, needs only Python 3.9
sh check.sh all    # also repeats the search, about ten minutes, needs g++, SymPy and mpmath
```

Set `PYTHON` to choose an interpreter.

| Program | What it does |
|---|---|
| [certify.py](certify.py) | All verified bounds, in integer interval arithmetic, and the transfer in 1 in exact fractions ([bounds.csv](bounds.csv), [certified.txt](certified.txt)) |
| [optimize.cpp](optimize.cpp) | The search for the best transfer, in ordinary floating point ([map.csv](map.csv), [path.csv](path.csv)) |
| [summarize.py](summarize.py), [brute.py](brute.py) | Tables, the figure and the examples ([summary.txt](summary.txt)), and a separate coarse search that found nothing cheaper ([brute.txt](brute.txt)) |
| [audit/mirror.py](audit/mirror.py), [audit/iv.py](audit/iv.py), [audit/hp.py](audit/hp.py) (written by the referee, like all programs in `audit/`) | The transfer in 1 and its mirror image in symbols, a separate check of the four bounds, and the growth rate with 50 digits ([mirror.txt](audit/mirror.txt), [iv.txt](audit/iv.txt), [hp.txt](audit/hp.txt)) |
| [audit/opt.py](audit/opt.py), [audit/cmp.py](audit/cmp.py), [audit/attack.py](audit/attack.py), [audit/retro.py](audit/retro.py) | Attempts to beat our transfers. None succeeded beyond rounding ([opt.txt](audit/opt.txt), [cmp.txt](audit/cmp.txt), [attack.txt](audit/attack.txt), [retro.txt](audit/retro.txt)) |
| [audit/fly.py](audit/fly.py), [audit/ivin.py](audit/ivin.py) | Flies the examples by integrating the equations of motion ([fly.txt](audit/fly.txt)), and prepares the input of iv.py ([ivin.txt](audit/ivin.txt)) |

The programs in the last two rows need NumPy and SciPy and are not run by `check.sh`, because their last digits depend on the library versions. In `attack.txt` the search range was too short for a few very stretched orbits. `retro.txt` replaces it there. In `iv.py` only the printing of the results was changed for this folder. More detail on the numbers and the methods is in [NUMERICS.md](NUMERICS.md), and the proofs are in [PROOF.md](PROOF.md).

**Referee fixes applied.** The remark on nonelliptic transfers stands next to the 55 percent figure. The practical range is stated first. A mirror image of the transfer in 1, which costs the same and passes over the far point, is added. The quality of the bounds is described.

## Not checked

- Plimmer's paper and the other older texts named above, in full.
- The journal version of the source. We used the arXiv version.
- Whether each numerical best transfer is really the best. Searches support it, and only the bounds are proved.
- Three or more burns, and transfers through very distant points.

## Use of AI

The proofs, `NUMERICS.md` and the programs in this folder were written by an AI system (OpenAI's GPT-6.3 Astra). The programs in `audit/` were written by the AI referee (Anthropic's Claude). Another Claude agent applied the referee's fixes, made the printing change in `iv.py` and wrote this page, which has not been refereed separately. The work was directed by Finnegan Norris. Please cite Avendaño, Martín-Molina, Martín-Morales and Ortigas-Galindo for the problem.
