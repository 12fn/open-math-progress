# The VC dimension of bounded tetrahedra is 16

> **Checking status (21 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex), then attacked by an independent AI referee from a different vendor (Anthropic Claude) with its own code, plus a web prior-work audit. **Re-checked on our other machine** (21 December 2026): all 65,536 labelings with independent exact-integer code, and the upper-bound proof read line by line and a clean rebuild of the Lean proof (standard axioms only). Not checked by any human.

**Prior work and verification (21 December 2026).** The upper bound of 16 goes back to [Dobkin and Gunopulos (COLT 1995)](https://www.cs.princeton.edu/~dpd/Papers/DobkinGunopolous.pdf), whose 14-point construction (an icosahedron plus two points) was the best known lower bound. Most recently, [Kalmanovich and Kontorovich (arXiv:2612.18511, 11 December 2026)](https://arxiv.org/abs/2612.18511) state **14 ≤ V(3,4) ≤ 16** and obtain the asymptotic order for higher-dimensional simplices. **New here is the exact value 16**, via an explicit shattered set. An independent [Opus referee](audit-opus/AUDIT.md) rebuilt all 65,536 witness tetrahedra from the certificate templates. It verified every labelling in exact rational arithmetic, with positives strictly inside and negatives outside the closed tetrahedron, and checked that the in-repo upper-bound proof is correct and self-contained. It also confirmed the Lean statement is faithful (standard axioms only). Note that the margins are thin: a tilt of 10⁻⁶ works where 10⁻³ fails for some labellings. Unpublished.

**Verdict — DONE.** There are sixteen distinct integer points in real
three-space for which every labeling is realized by a bounded,
full-dimensional tetrahedron. All positives are interior, all negatives are
outside the closed tetrahedron, and the origin is always interior. The
vertices can be rational. Deleting the last point gives the requested
fifteen-point example. The known upper bound of 16 is therefore sharp.

## Statement settled and credit

Item 4 asks for a fifteenth point. The exact baseline in
[Dobkin and Gunopulos, *Concept Learning with Geometric Hypotheses*,
Lemma 6 discussion, TR-563-95](https://www.cs.princeton.edu/research/techreps/262)
([COLT 1995, p. 333](https://doi.org/10.1145/225298.225338)) reads

> It is interesting to observe that the VC dimension of tetrahedra is at most 16 and at least 14.

The last paragraph of [Kalmanovich and Kontorovich, *The VC-dimension of
vertex-bounded polytopes*, arXiv:2612.18511v1, §7, p. 25](https://arxiv.org/pdf/2612.18511#page=25)
states, with mathematical spacing normalized,

> For tetrahedra, Dobkin and Gunopulos [5, p. 333, proof of Lemma 6 and Fig. 6] report $14 \le V(3,4) \le 16$.

These are bounds. The precise question extracted by the shortlist is whether
$V(3,4)\ge15$ for the full-dimensional class of §1. The result here is
$V(3,4)=16$. In particular, no claim of a previously published conjecture
that the value is 15 is intended.

The disjoint-face idea and 14-point baseline are due to Dobkin and Gunopulos.
[Takács and Pataki, Theorems 6–7](https://doi.org/10.1109/INES.2007.4283688)
describe the 14 and obtain a 15 with MINMAX, which allows an exterior-positive
choice. The construction here keeps membership positive for every labeling.
The supplied scout (unpublished note) suggested 15 via a perturbed
icosahedron. The final sample and code were obtained here. The
[prior-work audit](PRIOR_WORK.md) found no matching public solution. The
audit has coverage limits, especially for very recent work.

## Proof and trust

* [proof.md](proof.md) gives the points, the 16 cases, the general geometric
  proofs, two finite verification methods and the upper-bound argument.
  [certificate.txt](certificate.txt) is the entire machine-readable witness.
  A row prescribes four labels and assigns the remaining twelve indices to
  four triangles. Tilting each of their planes independently realizes the
  free labels. Strict determinant signs guarantee that boundedness survives.
* **Kernel-checked lower bound.** [Lean](lean/Result.lean) proves
  `Tetra.sixteen` and `Tetra.fifteen` for actual convex hulls of four
  affinely independent real points. It includes strictness and the common
  interior point. Both proofs depend only on `propext`, `Classical.choice`
  and `Quot.sound`. The [faithfulness map](lean/faithfulness.md) explains the
  definitions and proof boundary.
* **Two standalone exact checks.** [check.py](check.py) uses signed
  permutation sums, Cramer's rule and disjointness of the 16 label families.
  [direct.py](direct.py) separately constructs rational witnesses for
  all 65,536 labelings and verifies the four vertices for each. Both use
  arbitrary-precision integer arithmetic. Neither imports the other or any
  discovery code. Both accepted the intact file and rejected all six
  mutations, including a coordinate change detected by the boundedness checks.
* **Paper proof of equality.** The upper bound uses the published
  planar-graph argument and the standard four-colour theorem. The upper
  bound and the rational refinement are outside the Lean theorems. The
  theorem has no remaining mathematical case conditional on further search.

## Reproduction

Run from the directory containing this file. Python 3.12.3 with the standard
library was used. Each of the first two commands checks the whole sample.

```bash
python3 check.py
python3 direct.py
python3 mutate.py
FC=~/lean/formal-conjectures ./run bash lean/check.sh
```

The first two commands print PASS. [mutate.py](mutate.py) verifies success
on the clean input and explicit rejection of each damaged input. The Lean
command uses the installed 4.33.1 toolchain and prebuilt Mathlib, compares
the generated data with [Certificate.lean](lean/Certificate.lean), rebuilds
all modules, checks the axiom reports and tests a flipped label. Its last
diagnostic that the modified first row is false is **expected**. The script
must exit successfully and print that Lean rejected the mutation. For an
environment without systemd the proof alone can be checked with
`FC=~/lean/formal-conjectures bash lean/check.sh`.

The optional command below repeats the discovery, runs both independent
checkers and compares the result byte for byte. It succeeded with GCC
13.3.0 on this system. The [search code](discovery/find.cpp) uses a
subset transform and simulated annealing, then looks for pairs of cases
which merge when one prescribed bit is forgotten. A [tree selection
step](discovery/tree.py) chooses a four-level decision tree. Only the final
file matters to the proof. A different search trajectory on another system
would have no bearing on the verification above.

```bash
./run bash discovery/replay.sh
```

[run](run) invokes `systemd-run --user --scope -q -p MemoryMax=6G` and
limits CPU affinity to four cores. The checks and replay require no
network access.
