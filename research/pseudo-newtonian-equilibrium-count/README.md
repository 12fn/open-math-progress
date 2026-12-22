# How many equilibria the pseudo-Newtonian three-body problem has

**In plain English.** Two heavy bodies circle each other, and a third body of negligible mass moves in their plane. In a frame that turns with the heavy bodies there are a few places where the third body can stay at rest. Newton's law gives five. Alrebdi, Papadakis, Dubeibe and Zotos studied a modified law with a relativistic correction of strength ε. From a fine numerical grid they reported that the number of resting places is always odd, between 1 and 13. We prove that they are right everywhere except on three thin curves in the plane of parameters, where two resting places merge into one and the count is even. We also give an exact rule for the count at any parameter, and prove that 13 is the maximum.

> **Checking status (22 December 2026):** hand proof with a short exact computation, **not in Lean**. Written and self-checked by one AI agent (OpenAI's GPT-6.3 Astra), then checked by an AI referee from a different model family (Anthropic's Claude), which wrote its own programs before opening the author's. The referee found no gap and no wrong number. It asked for a fairer description of the source and pointed out the extra five-equilibria curve. Both are done here. **No human expert has reviewed it.**

> **Prior-work audit (22 December 2026): partly known.** The list 1, 3, 5, 7, 9, 11, 13 and both extremes were published by the authors as numerical results, and Zotos (2017) had already described the equal-mass mergers. Not found elsewhere: the exact rule on the three merger curves, the proof of the bounds, and the two special points below. The search of citing papers is incomplete, because OpenAlex refused the queries.

## The source

H. I. Alrebdi, K. E. Papadakis, F. L. Dubeibe and E. E. Zotos, *Equilibrium Points and Networks of Periodic Orbits in the Pseudo-Newtonian Planar Circular Restricted Three-body Problem*, AJ 163, 75 (2022), [DOI 10.3847/1538-3881/ac31af](https://doi.org/10.3847/1538-3881/ac31af), §6, conclusion 1, p. 18:

> We have strong numerical evidence that the total number of the points of equilibrium of the system is always odd, varying from 1 to 13.

The parameters are the mass ratio 0 < μ ≤ 1/2 and the strength 0 ≤ ε ≤ 1. The potential is their equation (10).

**What stands.** The paper describes regions of the (μ, ε) plane with smooth boundaries (§4.1, p. 10) and does not say how a boundary value is to be counted. Inside the regions the statement is correct, and this page proves it. The three curves have measure zero, so a numerical grid cannot be expected to land on them. We count distinct positions, and count a merged pair once.

## Exact statement

Write a = 1 − μ, m = μ and q = 3ε/2. For 0 < μ < 1/2 there are three thresholds I < L < R. Each is the maximum of a rational function of one variable, given in [PROOF.md](PROOF.md), §3. They are algebraic curves, not closed formulas. As q grows past each threshold, two equilibria on the axis through the heavy bodies merge and disappear: between the bodies at I, outside the heavier body at L, outside the lighter body at R.

**Counting rule.** The total is N = C + 2K.

- **On the axis:** C = 1 + T(I − q) + T(L − q) + T(R − q), where T is 2 for a positive number, 1 for zero and 0 for a negative number.
- **Off the axis:** K is the number of pairs (r, s) with r² (1 − r³) = q a², s² (1 − s³) = q m² and r + s > 1. Each pair gives two mirror-image points at distances r and s from the bodies. If r + s = 1, the points have landed on the axis, on an equilibrium that C already counts.

**Consequences** for the whole range 0 < μ ≤ 1/2, 0 ≤ ε ≤ 1:

1. N is odd except on the three curves q = I, L, R with μ < 1/2.
2. On those curves the totals that occur are exactly 2, 6, 8, 10 and 12.
3. 1 ≤ N ≤ 13, and both ends occur: N = 13 at μ = 1/2, ε = 1/6, and N = 1 at μ = 1/2, ε = 1.

| Curve | Equilibria on the axis | Totals that occur |
|---|---:|---|
| I, between the bodies | 6 | 10, 12 |
| L, outside the heavier body | 4 | 8, 10 |
| R, outside the lighter body | 2 | 2, 6, 8, 10 |

Numerically, the curve R lies in the range ε ≤ 1 only for μ ≥ 0.17919.

## Two special points

**Exactly two equilibria.** At μ = 1/4 there is one value of ε between 0.77487606 and 0.77487608 (numerically 0.7748760693) with exactly two. One lies between the bodies. The other is a merged pair on the axis at 1.1116055903 < x < 1.1116055904. The two ends of the bracket give three and one.

**Five equilibria with ε > 0.** The paper says (p. 11) that five points occur only for ε = 0. That is right inside its regions. Five also occur on part of one more curve,

ε = 2H / (3(1 − μ)²), with H = (3/5)(2/5)^(2/3),

where the two solutions r for the heavier body merge.

| μ | Value on the curve | Just below | Exactly on it | Just above |
|---|---|---:|---:|---:|
| 1/4 | ε ≈ 0.386050505471 | 7 (at 0.38605) | **5** | 3 (at 0.38606) |
| 1/2 | ε ≈ 0.868613637 | 9 | 3 | 1 |

A rounded value is not good enough: ε = 0.38605 gives seven, not five. The masses matter too. We prove five for 0 < μ ≤ 0.313625… and for μ close to 1/2, and seven for μ between 0.313625… and 1/3. Numerically, seven continues up to μ = 0.368221, where the curve meets R and the total is 6, and from there to μ = 1/2 it is five again. At μ = 1/2 it is three. Away from this curve, five does not occur for any ε > 0 ([PROOF.md](PROOF.md), §8).

## When mergers coincide

For unequal masses the three mergers on the axis happen at different values of ε. For equal masses they coincide, and the count stays odd:

| μ = 1/2 | What happens | Below | At | Above |
|---|---|---:|---:|---:|
| ε = 17/48 | Three points meet at the centre | 13 | 11 | 11 |
| ε ≈ 0.40306154 | Both outer pairs merge at once | 11 | 9 | 7 |
| ε = 7/12 | A mirror pair leaves the centre | 7 | 7 | 9 |
| ε = 8H/3 ≈ 0.86861364 | Two groups of four merge off the axis | 9 | 3 | 1 |

Zotos (2017) found these four values numerically, with the totals on either side. The "At" column is from our rule. For unequal masses, a merger on the axis can also coincide with one off the axis. This happens at μ ≈ 0.368221, ε ≈ 0.544047, where the total is 6.

If each merged axis point is counted with its multiplicity, the total is always odd.

## What was already known

- **Alrebdi, Papadakis, Dubeibe and Zotos (2022):** the model, the map of regions, the list of totals 1 to 13, both extremes, and the mirror argument for points off the axis. They call the odd count on the axis numerical evidence.
- **E. E. Zotos** ([arXiv:1710.03598](https://arxiv.org/abs/1710.03598), 2017), §3: the equal-mass case, with thirteen points and the four critical values above.
- **Dubeibe, Lora-Clavijo and González** ([arXiv:1605.06204](https://arxiv.org/abs/1605.06204)): the pseudo-Newtonian model, and the remark that the number of equilibria varies with the mass.
- **Models with spinning or non-spherical bodies** (Alrebdi, Dubeibe, Papadakis and Zotos; Moneer, Dubeibe and Zotos; De, Roychowdhury and Banerjee) report counts up to 13, and fives at positive ε. Their potentials are different.

**New as far as we found:** the exact counting rule with its three curves, the proof that the count is odd elsewhere and at most 13, the two-equilibria point, and five equilibria at positive ε in this model.

## Why it is true

At an equilibrium off the axis, the pull of each body per unit of distance must equal that body's mass. That fixes its distance from each body to at most two values, so there are at most four mirror pairs, and a triangle inequality decides which exist. On the axis, clearing denominators gives polynomials, and Descartes' rule of signs limits the roots to at most two outside each body and three between them. The thresholds L and I are small enough that seven points on the axis and four mirror pairs never occur together. That gives 13, not 15.

## Check it yourself

```sh
sh check.sh        # Python 3.8 or later, standard library, a few seconds
sh check.sh all    # also the referee's programs, about two minutes
```

The second form needs mpmath, NumPy and SymPy. To use a particular interpreter, set `PYTHON`.

| Program | What it does |
|---|---|
| [certificate.py](certificate.py) | The exact rational checks used in the proof ([certificate.out](certificate.out)) |
| [five.py](five.py) | Exact counts at the special points and at coinciding mergers ([five.out](five.out)) |
| [brute.py](brute.py) | A floating-point search in the plane from the original equations, for 18 parameter pairs ([brute.out](brute.out)). Evidence only |
| [audit/core.py](audit/core.py), [audit/grid.py](audit/grid.py) (written by the referee) | Exact counts on the axis at 3,757 parameter pairs, many very close to the curves: no disagreement ([grid.out](audit/grid.out)) |
| [audit/extra.py](audit/extra.py) (referee) | A search in the plane at 160 random pairs, repeated roots for 8 masses, and totals along the curves ([extra.out](audit/extra.out)) |
| [audit/sym.py](audit/sym.py), [audit/tangent.py](audit/tangent.py) (referee) | The algebra of the proof, and the borderline cases ([sym.out](audit/sym.out), [tangent.out](audit/tangent.out)) |

**Referee fixes applied.** The exceptions are described as thin boundary curves, and the page says that the authors' statement holds everywhere else. The five-equilibria curve is added with its range of masses. The range of the third curve, the case r + s = 1 and the word "algebraic" are explained. Zotos (2017) is cited in the proof.

## Not checked

- The full text of Moneer, Dubeibe and Zotos (*Advances in Space Research* 73, 2024, 3125–3136), on spinning bodies, was not accessible. Read it before relying on any claim of novelty here. Related reductions may be in it.
- Several other papers on related models were seen only as abstracts.
- OpenAlex counts 15 papers that cite the source. We could identify only about ten of them.
- Stability of the equilibria, and the paper's stability results.
- The numbers marked as numerical above are not proved.

We make no claim of priority beyond "not found".

## Use of AI

The proof, `certificate.py` and `brute.py` were written by an AI system (OpenAI's GPT-6.3 Astra). The programs in `audit/` were written by the AI referee (Anthropic's Claude). Another Claude agent applied the referee's fixes, added §8 of the proof and `five.py`, and wrote this page. Those additions have not been refereed separately. The work was directed by Finnegan Norris. Please cite Alrebdi, Papadakis, Dubeibe and Zotos for the model and the observation, and Zotos for the equal-mass case.
