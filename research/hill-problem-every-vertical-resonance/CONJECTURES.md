# Patterns and their evidence

| Pattern | Status and evidence |
|---|---|
| The table holds at every resonance with $q>2$ in the two vertical planes. | **Proved by paper and intervals.** [Proof](proof.md) using the axis reduction and the global list of exceptional heights, both from our earlier pages. |
| Both independent-average detunings stay nonzero on the compact band $`0.4145\le h\le0.4355`$. | **Proved.** [band.py](band.py) gives $s_1$ in $[-5.225,-3.392]$, $s_2$ in $[2.099,3.056]$. The band has no relation of weight one through four. |
| Both such detunings stay nonzero everywhere that the two modes are simple elliptic. | **False.** [verify.py](verify.py) proves $`s_1<0`$ at $e=1.0625$ and $s_1>0$ at $e=1.065$ on one connected interval. This does not locate a rational resonance at a zero. |
| The independent two-circle quartic has $`4AC-B^2<0`$ on both intervals. | **Proved.** [scan.py](scan.py) tests it in every terminal box, including at potential extra harmonics. The determinant sign is for the independent average. |
| Linear degeneracy of a second active mode always prevents ordinary continuation of the pure tangent. | **False as a mechanism.** The strict detuning test restores an implicit function argument. The cubic argument still provides a real branch when one detuning vanishes and the other does not. |
| A third harmonic may require mixing the two modes. | **Supported by the retained cubic terms.** A pure driver would require the coefficient $E$ of $a^3 b$ to vanish. Usable mixed directions and collision clearance are certified on every box permitting this relation. No rational example of this relation is asserted. |
| The fold, the first-order velocity zero and the repeated index are genuine obstructions to the table. | **Excluded as obstructions.** [events.py](events.py) certifies the fold sign and the cubic velocity. The simple discriminant zero yields a simple shooting determinant zero by the analytic matrix-function argument. |
| Every reduced rotation in $(0,1/2)$ occurs on the first smaller-index arc. | **Proved** from the rotation range at event 4 and continuity. Aydin and Batkhin had reported this range numerically. The new result supplies both branches at each such height. |

**Open arithmetic questions.** Whether the two simple rotations are
ever simultaneously rational, and whether the isolated exceptional
angles are rational, remain unclassified here. Small counts in the
earlier proofs do not establish absence. No claim about global networks
or stability of the new branches is made.
