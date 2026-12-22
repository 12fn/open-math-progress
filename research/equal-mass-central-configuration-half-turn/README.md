# Fourteen equal masses with half-turn symmetry alone

> **Checking status (21 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex), then attacked by an independent AI referee from a different vendor (Anthropic Claude), plus two web prior-work audits. Rigorous existence rests on the Lean proof and the referee's interval Krawczyk test. **Re-checked on our other machine** by a separate AI session with its own code. It refined the full 14-body equations by Newton iteration at 120 digits (all 28 equations below 2.3·10⁻¹¹⁹; the solution lies 4.9·10⁻⁴¹ from the stated point), and did an exhaustive symmetry search: exactly two orthogonal maps keep the set, id and −id. That check is high-precision floating point, not an interval proof. Not checked by any human.

**Framing, prior work and verification (20 December 2026).** This is the **two-fold (C₂) case** of the question Montaldi raises (quoted below). For *equal* masses, it was unknown whether a central configuration can have rotational symmetry without a mirror. With unequal masses such examples were already known. In the plane, C₂ is the weakest case (the half-turn is just −I). **[A later page](../equal-masses-cyclic-symmetry/README.md) gives every order k ≥ 2 without a mirror, with equal masses and no central body.** Published results exclude exact C₂ symmetry for up to seven bodies, and a December 2026 computer-assisted claim does the same at eight. [Two inequivalent examples with thirteen equal masses](../equal-masses-cyclic-symmetry/certificates.md) have exact half-turn symmetry and one body at the center. The cases of nine through twelve bodies remain undecided here, so no minimality is claimed. Two prior-work audits found no earlier equal-mass example with exact C₂ symmetry for any number of bodies. An independent [Opus referee](audit-opus/AUDIT.md) proved existence with its own 80-digit interval Krawczyk test, within 10⁻²⁰ of the stated points. It checked on the enclosure of the true solution that the symmetry group is exactly {id, −id}, with no reflection, and it rebuilt the Lean proof (standard axioms only). Unpublished.

**Verdict — YES.** Fourteen identical Newtonian point masses admit a planar
central configuration whose full symmetry group is exactly
$`\{\mathrm{id},u\mapsto -u\}`$ about the center of mass. There is no claim that fourteen is minimal.

**Trust level — kernel-checked theorem plus independent interval verification.**
[Half.fourteen](lean/Main.lean) proves the physical equations, distinctness,
center and exact symmetry group. [Half.located](lean/Main.lean) also localizes the
seven representatives within $10^{-20}$ in every scalar coordinate of the
integer-specified center. Both passed a clean Lean 4.33.1 build with only
`propext`, `Classical.choice` and `Quot.sound`. The full mathematical argument
and an independent second computation appear in [proof.md](proof.md).

## Original question and exact scope

[Ferrario, *Central configurations, symmetries and fixed points*, arXiv:math/0204198,
Remark 3, p. 9](https://arxiv.org/pdf/math/0204198#page=9) asks

> In the tables there are no central configurations with a pure rotation symmetry. Is it true in general?

[Montaldi, *Existence of symmetric central configurations*, arXiv:1408.5854v3,
§3.1, p. 8](https://arxiv.org/pdf/1408.5854#page=8) identifies the equal-mass question
in the following exact excerpt

> it is unknown whether there exist central configurations of equal mass with cyclic symmetry that do not in fact have dihedral symmetry.

The size fourteen is the specialization in shortlist item 1 (unpublished note).
For fourteen equal masses the existence question has answer **yes**. Precisely, for fourteen distinct $q_i\in\mathbb R^2$ with unit
masses the proof achieves
```math
\sum_i q_i=0,\qquad
\sum_{j\ne i}(q_i-q_j)/\|q_i-q_j\|_2^3=q_i.
```
For any map of the plane preserving distances, its image of the unordered point
set equals that set if and only if the map is the identity or negation. Thus the
nontrivial symmetry is a rotation by $\pi$. The group contains no reflection.

The witness consists of seven antipodal pairs. Torque recovers the equation
used to fix rotation. The pair radii are all different, so a symmetry must
preserve each pair. The first two representatives are linearly independent
and have nonzero inner product. Together they rule out every other symmetry.

## Reproduce the checks

Run from this directory. Both Python checkers use only the standard library
(tested with Python 3.12). Neither imports the search or refinement code.

```sh
python3 check.py witness.json
python3 interval.py point.txt
python3 mutate.py
FC=~/lean/formal-conjectures systemd-run --user --scope -q -p MemoryMax=6G ./lean/check.sh
```

* [check.py](check.py) verifies the finite inequalities of proof §2 by
  integer arithmetic on [witness.json](witness.json). §§1, 3 and 5 complete
  the proof. Lean independently evaluates these checks with `decide +kernel`
  and proves the real analysis and geometry.
* [interval.py](interval.py) needs only [point.txt](point.txt). It builds an
  interval Jacobian on a 13-dimensional slice by automatic differentiation,
  computes its own preconditioner and checks a contraction constant below
  $1/4$ and displacement below one quarter of the box radius. See §§1, 4 and 5.
* [mutate.py](mutate.py) first checks both good inputs, then tests rejection
  of changes to the matrix, reciprocal distances, coordinates and the fixed
  coordinate. It also checks that the two inputs use the same free coordinates.
* [lean/check.sh](lean/check.sh) needs the specified installed toolchain and
  prebuilt Mathlib under `FC`. It checks the transcription against the JSON,
  rebuilds the proof modules in a fresh directory, checks both axiom lists and
  runs the [corrupted inverse test](lean/mutate.py). The successful last line is
  `Lean kernel rejected corrupted inverse.` See [faithfulness.md](lean/faithfulness.md)
  for definitions and the proof map.

All four commands passed here. The second numerical verification shares the
candidate and basic antipodal reduction with the first. It uses different
equations for handling rotation, different arithmetic, and a fresh matrix.
Only verification A has been formalized. Either verification with its paper
proof suffices.

## Optional discovery replay

The scout reported a positive probe. Its scripts and point were absent from
the copied folder. I implemented a new damped Newton search, followed by
high-precision decimal refinement. The following commands recreate the data
in a fresh local subdirectory for comparison, leaving the supplied files intact.

```sh
(
  export TMPDIR="$PWD"
  replay=$(mktemp -d ./replay-XXXXXXXX)
  cd "$replay" || exit 1
  set -eu
  g++ -std=c++17 -O2 ../search.cpp -o search
  systemd-run --user --scope -q -p MemoryMax=6G ./search > seed.txt
  python3 ../refine.py
  cmp seed.txt ../seed.txt
  cmp witness.json ../witness.json
  cmp point.txt ../point.txt
)
(cd lean && python3 generate.py --check)
```

The search is single-threaded. I reproduced all three files byte for byte here.
Floating-point results may differ between systems. No search output is trusted
without checking. To transcribe a new JSON file into `lean/Data.lean` the
generator command is `(cd lean && python3 generate.py)`, which overwrites that file.

## Limits and priority

I know of no gap in the existence or symmetry proof. It does not address
minimality, the number of solutions, stability or general cyclic orders.
The [prior-work review](PRIOR.md) found no earlier settlement, subject to the
indexing and access limits recorded there. I make no priority claim.
In particular, the problem here concerns the **full** group for **equal**
masses. Subgroup-invariant existence, unequal-mass constructions and spatial
chirality examples are separate results.
