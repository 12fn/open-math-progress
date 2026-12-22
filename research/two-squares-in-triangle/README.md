# Two free-size squares in a unit equilateral triangle

> **Checking status (20 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex), attacked by an independent AI referee from a different vendor (Anthropic Claude) that wrote its own code, and audited for prior work on the web. Not checked by any human.
>
> **Second-machine check (20 December 2026):** **CONFIRMED, Lean rebuilt** (Packing.optimum, equality_sides, equality_layout; the proof and definitions were read). Independent linear programs over 3,296 angle pairs never beat 18 − 10√3, and reach it at zero tilt. Prior work was not re-audited there.

**Prior work and verification (20 December 2026).** [Friedman's Squares in Triangles](https://erich-friedman.github.io/packing/squRtri/) lists 18 − 10√3 for n = 2 (Friedman's construction, June 2026). Prior proofs cover congruent squares, and an exact calculation covers unequal squares in a particular position. We found no earlier proof of the unrestricted maximum. An independent [Opus referee](audit-opus/AUDIT.md) checked the construction in exact ℚ(√3) arithmetic and the separating-direction proof line by line. It rebuilt the Lean proof (standard axioms), and found nothing better in 40,000 random-start constrained optimisations and about 108,000 exact LPs on a 3° grid. Unpublished.

**Verdict — proved.** The largest sum of side lengths is
```math
\boxed{18-10\sqrt3}.
```
It lies strictly between $0.679491924311227$ and $0.679491924311228$.

## Statement settled

[Erich Friedman, *Squares in Triangles*](https://erich-friedman.github.io/packing/squRtri/) describes “n squares with the largest possible sum of sides packed inside a unit equilateral triangle.” The exact entry for $n=2$ is

> Σ s = 18–10√3 = .67949+

Friedman lists the construction as Friedman's own, in June 2026. This is [the total-perimeter family](https://erich-friedman.github.io/packing/). The decimal is supplementary. The problem inferred in shortlist item 6 is whether the displayed radical is the global maximum. There is no item-specific arXiv statement in the supplied notes. I checked the cited [Berthold et al. paper, §6.1](https://arxiv.org/pdf/2605.04850#page=16) first. Its polygon model fixes equal inner circumradii. The quotation above therefore comes from the actual record.

**Precise theorem.** In a closed Euclidean equilateral triangle of side length one, take any two closed squares of positive side lengths $s,t$ with disjoint interiors. Each square is free to translate and rotate independently. Then $s+t\le18-10\sqrt3$, and equality is attained. With $q=2\sqrt3-3$, equality requires the unordered side pair $`\{q,q^2\}`$. Place the large square on one triangle side with the two opposite corners touching the other walls. The small square must be a largest square in the remaining equilateral triangle across the large square's opposite edge. Any of the smaller triangle's sides can support it. These choices give all maximizers.

The [paper proof](proof.md) treats a continuum of separating directions. A determinant bound on a triangle in each square's coordinates controls the loss from rotation. The final inequality forces a wall-parallel separator. No sampling, floating-point optimization, or unverified finite enumeration enters the proof.

## Verification and trust

**High confidence, with a kernel-checked maximum.** The Lean 4.33.1 and Mathlib proof starts from containment and disjoint topological interiors. It derives separation. [The model guide](lean/faithfulness.md) explains the coordinate definitions and identifies the declarations.

* [Main.lean](lean/Main.lean) proves `Packing.optimum : IsGreatest sums (18-10*Real.sqrt 3)`, including an explicit horizontal witness.
* [Upper.lean](lean/Upper.lean) proves `Packing.equality_sides` and `Packing.equality_layout`, necessary size, orientation and contact conditions for any packing reaching the value. The paper explains uniqueness once the two supporting walls are chosen and proves the converse for all choices.
* All three axiom reports were exactly `[propext, Classical.choice, Quot.sound]`. There is no large finite proof obligation. The local Lean sources are the proof certificates.
* [check.py](check.py) is an independent standalone standard-library checker of [certificate.json](certificate.json). It uses exact arithmetic in $\mathbb Q(\sqrt3)$ for the finite claims. It checks the constants, objective and decimal interval, and verifies three attaining examples with the large square's base fixed. The general upper bound is proved by the paper and Lean.

### Rerun from this directory

Use Python 3, Bash, the specified prebuilt Lean/Mathlib checkout, and the user systemd instance. Run the Lean commands in order.

```bash
python3 check.py
python3 mutate.py
FC=~/lean/formal-conjectures ./lean/check.sh
FC=~/lean/formal-conjectures ./lean/mutate.sh
```

All passed. The Lean build recompiles the local modules, treats warnings as errors and checks the printed axiom lists. The launcher uses the checkout's toolchain and dependency paths, with `systemd-run --user --scope -q -p MemoryMax=6G`, CPUs 0–3 and three Lean threads. The local generated module files can be discarded after testing. No heavy search was needed.

**Certificate format.** A pair $[a,b]$ denotes $a+b\sqrt3$ with exact rational entries. The origin is the base midpoint. A square is specified by a center and two perpendicular full edge vectors $e,f$. Its vertices are the center plus $(\pm e\pm f)/2$ with independent signs. The checker tests edge lengths and perpendicularity, tests every vertex against the three relevant half-planes and verifies the horizontal cut at height $q$. Convexity extends the vertex checks to the full squares. Two vertices on a wall identify the supporting edge. Each entry of `above` pairs separately with `base`. The field `floor15` is the integer part after multiplication by $10^{15}$. The fields `slope` and `loss` are $M,D$ from §3 of the proof.

**Negative tests.** [mutate.py](mutate.py) runs the checker as a separate process. It requires rejection for the expected reasons after changing the radical, precision interval, slope conditions, orientation coverage, and each rational coordinate coefficient individually by $\pm10^{-30}$. [lean/mutate.sh](lean/mutate.sh) first verifies the original, then changes 18 to 19 in the optimum statement on standard input and requires a type mismatch. Neither test changes the saved certificates.

## Scope and priority

There is no remaining gap in the stated optimization problem. The known construction belongs to Friedman. I found no earlier proof of this unrestricted upper bound in the [prior-work recheck](PRIOR_WORK.md). Citation coverage was incomplete and a priority claim would be unwarranted. The proof does not depend on the historical search. See [NOTES.md](NOTES.md), [CONJECTURES.md](CONJECTURES.md) and [ESCALATION.md](ESCALATION.md) for the work log and follow-up.
