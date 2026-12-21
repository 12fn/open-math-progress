# Claim and evidence register

Section numbers refer to the [paper proof](proof.md). All claims used for the target are proved.

| Claim | Status and evidence |
|---|---|
| One zero in each axis gap and each exterior interval | Proved in §2 and [Axis.lean](lean/Axis.lean). |
| At most one pair off axis or one singular root on axis, mutually exclusive | Proved in §2 and [Line.lean](lean/Line.lean) by two different arguments. |
| With both signs of sites the lifted domain has a unique stationary point. Its height relative to the parabola gives the three line cases | Proved on paper in §2. With only one sign and possible zero, there is no such stationary point. |
| Strictly positive third derivative after elimination at every singular zero | Proved in §3 and [Cubic.lean](lean/Cubic.lean) with the branch supplied by [Branch.lean](lean/Branch.lean). The local analytic length is three by §3. |
| Every base configuration has the sharp upper bound in a full neighborhood | Proved in §4 and [All.lean](lean/All.lean). The lower bound $n+1$ throughout the neighborhood also follows on paper in §4. |
| Sharpness on open sets for all sizes, including noncollinear sites for $n\ge3$ | Proved in §5 and [Sharpness.lean](lean/Sharpness.lean). The simple lower count also occurs on open sets by §5. |
| Triple zeros exist for every size, parametrized by balanced positive weights | Proved in §5. [Weights.lean](lean/Weights.lean) gives the construction. |
| The local discriminant is a cubic cusp. All three counts occur arbitrarily close to each triple zero | Proved on paper in §6. A common vertical translation and a one-parameter change of the mass vector give two independent parameters. |

**External conjecture, unresolved here.** A linear upper bound with some absolute coefficient for unrestricted configurations is the [larger problem](https://lefttosolve.com/p/arxiv-2106.11416). The proved neighborhoods supply no global cover. The sharp local bound $n+3$ itself fails globally for suitable ring configurations by [Arustamyan et al., Theorem 3.2](https://arxiv.org/pdf/2106.11416#page=11).
