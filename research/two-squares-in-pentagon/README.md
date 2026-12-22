# Maximum sum of two square sides in a regular pentagon of side 1

> **Checking status (20 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex), attacked by an independent AI referee from a different vendor (Anthropic Claude) that wrote its own code, and audited for prior work on the web. Not checked by any human.
>
> **Second-machine check (20 December 2026):** **CONFIRMED for the maximum, Lean rebuilt** (Pent.optimum, Pent.exact_result; actual point sets, disjoint interiors). Independent linear programs over 3,296 angle pairs never beat 1.395256456155. Uniqueness was checked only by reading the paper argument. Prior work was not re-audited there.

**Prior work and verification (20 December 2026).** The packing achieving this value is public on [Friedman's Squares in Pentagons](https://erich-friedman.github.io/packing/squRpen/); the proof that it is optimal is new as far as our audit found. "Unit" means side 1 (with circumradius 1 the value would be about 1.6402). An independent [Opus referee](audit-opus/AUDIT.md) checked the construction exactly and the proof line by line. It rebuilt the Lean proof (full theorem, standard axioms; uniqueness is proved on paper only), and found nothing better in 64,800 LPs over an angle grid and 4,000 random-start optimisations. Unpublished.

**Verdict — solved.** Put $r=\sqrt{5-2\sqrt5}$. The exact maximum is
```math
\boxed{\frac{5+r^2}{2r(2+r)}} = M,\qquad
1.39525645615498<M<1.39525645615499.
```
This rounds to **1.39526** at five decimal places and is strictly less than that decimal. The result is consistent with a rounded display. A literal lower bound of $1.39526$ would be false. I found no need to assign a precise meaning to the table's trailing plus sign.

## Statement settled and provenance

[Erich Friedman, *Squares in Pentagons*](https://erich-friedman.github.io/packing/squRpen/) describes

> n squares packed inside a unit pentagon, so that the total sum of the sides of the squares is as large as possible.

The quoted excerpt is the objective in the introduction. Row 2 credits Jonathan Viquerat in June 2026. This is the table question singled out by shortlist item 4 (unpublished note). It is a construction record with an inferred optimization question. The source does not label it as a conjecture.

The related [Berthold et al. paper, arXiv:2605.04850v2, §6.1, p. 16](https://arxiv.org/pdf/2605.04850v2#page=16) says

> The problem is to pack n regular m-gons with unit circumradius into a regular ℓ-gon, minimizing the circumradius R of the outer polygon.

That problem fixes the inner circumradii. The free-size question comes from Friedman's table. This report makes no claim to solve the paper's congruent-polygon problem.

**Precise theorem.** The container is a closed regular pentagon of side length 1. For any two closed squares of positive side lengths, contained in it with disjoint interiors and with independent centers and orientations, their side lengths sum to at most $M$. Equality is attained by the side-1 square erected inward on a pentagon edge and a parallel square of side $M-1$ centered against its opposite side. Up to pentagon symmetry and exchanging squares this is the only maximizer. The value and attainment are checked by Lean. The uniqueness conclusion is a paper corollary.

## Evidence and trust

* [Paper proof](proof.md). The argument weights three wall projections for the lower square and two for the upper one. Their sums cancel the centers in a separating inequality. Two scalar estimates uniform in orientation then give the exact bound and characterize equality.
* [Lean statement and proof](lean/Optimum.lean) and [faithfulness map](lean/faithfulness.md). A clean build under Lean 4.33.1 and the supplied Mathlib passed. `Pent.optimum` and `Pent.exact_result` depend only on `propext`, `Classical.choice` and `Quot.sound`. The statement concerns point-set containment and disjoint interiors, including boundary contact. The trigonometric wall model and its interpretation are described in the map. As usual the coordinate definitions and interpretation of the question should be reviewed by a human.
* [Independent checker](checks/check.py) and [certificate](checks/cert.json). An exact rational interval computation verifies a different endpoint-and-diagonal proof of the scalar bounds, the radicals, rounding and auxiliary signs. Its finite proof obligations and complete reduction are in §4 of the paper proof. No optimization software or numerical evidence is trusted. The Lean proof does not read the certificate or depend on Python.
* [Prior work](PRIOR.md). I found no previous unrestricted matching upper bound. Public searches cannot establish priority. The construction credit belongs to Viquerat. [Notes](NOTES.md), [conjectures](CONJECTURES.md) and [assessment](ESCALATION.md) record scope and follow-up.

## Reproduction

Run from this problem directory with Python 3, Bash, a user systemd manager, the supplied FC checkout and its prebuilt dependencies. The complete offline check is

```
FC=~/lean/formal-conjectures ./verify.sh
```

The individual commands are

```
python3 checks/check.py
python3 checks/mutate.py
FC=~/lean/formal-conjectures lean/check.sh
FC=~/lean/formal-conjectures lean/mutate.sh
```

The Python mutation test starts with an accepted input and demands rejection of a changed last digit of either constant, and of an alteration or deletion of every individual gap. The Lean mutation test requires the preceding build. It lowers the strict upper decimal by one last-place unit in a temporary copy of the final theorem and checks for a type mismatch. The displayed Lean error in this **negative test** is expected. The original proof must build cleanly. The build recreates local `.olean` files, with three Lean threads pinned within cores 0–3, under `systemd-run --user --scope -q -p MemoryMax=6G`.

The optional untrusted certificate generator can be compared with the saved witness by

```
python3 checks/generate.py | cmp - checks/cert.json
```

`explore.py` was an early floating-point probe of different weights, runnable with `python3 explore.py`. Its output is not used as evidence. No heavy optimization search was needed.
