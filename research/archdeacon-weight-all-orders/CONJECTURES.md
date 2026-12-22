# Conjectures and evidence

## Open

* **Archdeacon's conjecture.** The proposed inequality is \(C+U\ge Z(n)\). Published evidence through order 10 and the reported larger small cases are discussed in PRIOR.md (unpublished note). The results here imply it for \(U=0\). The method-specific optimum in [OPTIMUM.md](OPTIMUM.md) does not give a counterexample or a lower bound on the true necessary weight.
* **Realizability of minimum systems.** At 11 points every minimizing system comes from a drawing ([separate page](../archdeacon-eleven-twelve-points/README.md)). Whether that holds at every order is open, and nothing here tests it.

## Observed only

* In the prescribed samples at orders five through nine, retaining all crossing coordinates and only the first pairing on each odd set preserved full column rank on the positive projection. See [DIAGNOSTICS.md](DIAGNOSTICS.md) for the seed and counts. No general rank assertion follows. Even if a rank bound held for those choices, it would require a different proof since the tested diagonal moments failed after trimming.
* In the same samples the maximum of \((Z-C)/U\) for \(U>0\) was 1/2. This describes the samples only. For instance in an odd-order system with U=0 and C=Z(n), given two consecutive neighbors whose common triple occurs in crossings, swapping those neighbors changes all four-sets containing that triple into odd sets, so the ratio measures a local crossing proportion.

## Proved patterns

* The seven active profiles discovered during linear programming give an exact optimality certificate for inequality (7) in [OPTIMUM.md](OPTIMUM.md). No claim that they can coexist in a global extremizer is needed.
* For every triple the extension features of [proof.md](proof.md) give a nonnegative square sum. The unsigned feature also yields a uniform quadratic improvement in U as shown at the end of that proof. Any positive limiting density of odd sets forces positive slack from that feature.
