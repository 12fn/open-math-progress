# A binary plasma lens with seven images and three critical curves

> **Checking status (21 December 2026):** found and self-checked by one AI agent (OpenAI GPT, via Codex), then attacked by an independent, deliberately hostile AI referee from a different vendor (Anthropic Claude) with its own exact code, plus a web prior-work audit. The referee found a false side theorem in family.md, which has been corrected here. **Re-checked on our other machine** (21 December 2026) by a separate AI session: with its own solver it found the same seven images and three critical curves, it rebuilt the Lean files, and it read the seven-image maximum and the family proof line by line and found no error. Not checked by any human.

**Prior work (21 December 2026).** Rogers & Er's figures already show the adjacent three-curve and five-curve regions for this lens family, and one of their published five-curve lenses admits seven images (they do not report that count). For binary *gravitational* lenses with cores, [Shin & Evans (2008)](https://arxiv.org/abs/0804.3743) had seven images, including with three critical curves. For the plasma map we found no earlier seven-image lens with three critical curves, and no earlier proof that seven is the maximum for two diverging cored lenses at h = 1. See [PRIOR-WORK.md](PRIOR-WORK.md).

*The numerical pattern $`N_{\rm images}\le N_{\rm crit}+2`$ is not universal.*

## Statement and verdict

Rogers & Er, [*Dual-Component Plasma Lens Models*, arXiv:1903.06384v1, §3.2, p. 9, right column](https://arxiv.org/pdf/1903.06384#page=9), write

> We note that the maximum number of images seems to be bounded by $\max(N_{\rm images}) = N_{\rm crit} + 2$.

They report this as an apparent numerical relation and add "nor do we claim that this bound is universal for all dual component SPL lenses". Their summary (p. 12) states the relation for "the maximum number of visible images a nonsingular SPL binary lens produces"; we count every image, however faint. So this settles a question they left open; it refutes no claim of theirs. **The bound is not universal**, even with equal strengths. We count distinct images of a regular point source and connected zero-determinant contours in the image plane. Equation (24) gives nonzero finite absolute magnification at every image. No observational detection threshold is imposed.

| Quantity | Value |
|---|---|
| Exponent and common core | $h=1$, $\theta_c=1$ |
| Centres and angular scales | $(\pm3,0)$, both $\theta_0=\sqrt{39}$ |
| Source | $(2,323/20)$ |
| Critical curves | 3 smooth disjoint circles up to diffeomorphism |
| Images | 7, all regular |
| Numerically suggested ceiling | $3+2=5$ |

The map is exactly (27) with the refractive plus sign. [proof.md](proof.md) gives a complete proof. The product of the two softened squared distances turns the critical equation into a cubic at fixed squared radius. A strict sign separator splits it into two branches. The lower branch closes separately on the left and right, while the upper branch produces one curve. A different scalar equation of degree seven certifies the images.

![Numerical illustration of the three critical curves and seven distinct preimages](figure.svg)

The plot is illustrative. Marker radii are arbitrary. Regularity, including for the fifth marker near a curve, follows from an integer polynomial identity.

## Trust and scope

* **Kernel checked.** [Plasma.counterexample](lean/Main.lean) over the reals proves exactly seven images, exactly three connected components of the actual Jacobian zero set, regularity at all images, and the strict inequality. Lean 4.33.1 reports only `propext`, `Classical.choice`, `Quot.sound`. See [faithfulness.md](lean/faithfulness.md) for the mapping and dependency chain. This proof stands on its own.
* **Paper proofs.** `check.py` checks the algebraic identities, discriminants and strip signs. The remaining steps, including the inequality for four off-axis images in family.md, are hand proofs. [proof.md](proof.md) also proves smoothness of the contours, persistence on an open set and a sharp global maximum of seven for two diverging lenses with positive cores at $h=1$ by a polynomial dimension bound, with a further bound for rational powers. [family.md](family.md) gives a formula and proof, in its stated range, for the three/five contour transition at equal strengths, which Rogers & Er already observed numerically (their Fig. 10), and gives explicit seven-image sources for every $a\ge3$ and $`3.9\le w/(a^2+1)<4`$, with centres $(\pm a,0)$, unit core and squared scales $w$. These extensions are outside the Lean theorem.
* **Scale and relevance.** This is a point-source, geometric-optics, single-plane mathematical example. The strength sits just below the three-to-five contour transition, and the seven-image source window is only about 0.03 core radii high near $\beta_y=16.15$ (floating-point estimate). Three of the seven images have $|\mu|\le0.033$. With a brightness cutoff such as $|\mu|>0.05$ only four remain, so nothing here contradicts the pattern for visible images, and we claim no observational consequence.
* **Known mechanism.** [Shin & Evans, arXiv:0804.3743](https://arxiv.org/abs/0804.3743) study binary gravitational lenses with cores, find up to seven images, including with three critical curves, and describe swallowtails forming on caustics with no change in critical-curve topology. The general reason that counting critical curves cannot bound images was therefore known. Their lens has a different profile and sign.
* **Limits.** This does not give the sharp maximum for general $h$, or a classification of every three-contour lens. See [CONJECTURES.md](CONJECTURES.md) for unproved patterns and [ESCALATION.md](ESCALATION.md) for next steps. The final [prior-work search](PRIOR-WORK.md) found no earlier resolution. The search was incomplete, in particular due to citation-list rate limits. I used a new equal-strength example. The different unequal-strength witness suggested by the scout is unnecessary and is not certified here.

## Reproduction

From this directory, the independent verifiers use only the Python 3 standard library (tested with Python 3.12). No search scripts, remote services, computer algebra packages or floating-point estimates enter the checks.

```bash
python3 check.py certificate.json
python3 check_slices.py slices.json
python3 mutate.py
FC=~/lean/formal-conjectures ./lean/verify.sh
```

1. [check.py](check.py) recomputes the map and Jacobian, sign and elimination identities, root signs and Bézout certificate by exact coefficient arithmetic. It also verifies the family determinant, separator discriminants and uniform bivariate signs. The expected last line is `ACCEPT`. The JSON coefficient lists are in ascending powers. The `disc0`, `disc1` lists express the positive quadratic factors in $A-6$, and `strip` supplies the six fixed cuts after the two variable-range starting cuts.
2. [check_slices.py](check_slices.py) checks the separate evidence table by exact interpolation and Sturm variations. Expect 112 slices, 68 nonempty, 33,712 points. No such sample is needed for the theorem.
3. [mutate.py](mutate.py) runs positive controls, then invokes the checkers in separate processes on temporary damaged copies. It requires explicit rejection of nine mutations of the main certificate and one of the evidence table. The original files are unchanged.
4. [verify.sh](lean/verify.sh) needs `~/.elan/bin` on `PATH` and a prebuilt formal-conjectures checkout. It rebuilds all six Lean modules using the given prepared FC environment and prints the theorem's axioms. The launcher pins to CPU IDs 0–3 as available here. No Mathlib checkout changes are needed.
5. Optional `python3 plot.py` regenerates the SVG by numerical bisection. The scripts under `scratch/` are discovery records only. See [NOTES.md](NOTES.md) for the work log.
