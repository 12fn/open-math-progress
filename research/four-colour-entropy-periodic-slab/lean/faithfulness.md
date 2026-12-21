# Lean coverage

Run from the task root with the existing Mathlib build.

```sh
FC=~/lean/formal-conjectures ./scope.sh lean/run.sh lean/Slab.lean
```

The launcher uses the toolchain pinned by FC and its prebuilt packages, without running a build in FC. The file checks with Lean 4.33.1. It prints the dependencies of the main results. The only axioms reported are subsets of `propext`, `Classical.choice` and `Quot.sound`. The finite enumerations and last large integer comparison use `decide +kernel`.

This is a partial formalization of the proof in [proof.md](../proof.md). In particular, the numerical theorem `enclosure` has hypotheses. The external verifiers, geometry, and limit identifications have not been imported as Lean proofs.

| Lean object | Mathematical interpretation |
|---|---|
| `Tile`, `valid`, `compatible` | Ordered triples in four colours, the distinctness condition on a triangle, and the three inequalities across a planar edge. `alphabet` counts valid triples and neighbours of \(012\). |
| `tiles`, `nextTo`, `tubeValue`, `tubeImage`, `tube_test` | Direct independent width-two computation with first output tile \(012\). Equal totals mean equal omitted colours. Otherwise a swap in two of the three positions detects the double transposition. The remaining case is a four-cycle. This gives the three values of F2.0 in their respective classes. Summing over each next tile at both positions and checking their mutual edge gives the full transfer product. Colour relabelling in §1 covers the other first tiles. |
| `mass`, `moment` | Squared Euclidean norm and \(\|T^k v\|^2\). `cs`, `log_convex`, `slope` and `moment_bound` implement the argument by forward differences at the end of §2. |
| `positive_test` | Componentwise lower and upper bounds imply bounds on an eigenvalue with a nonnegative left eigenvector having positive pairing with the trial vector. Existence at the spectral radius is supplied by §1. Use for \(T_2,A_7\). |
| `rayleigh`, `last_pair` | A trial quotient gives a log lower bound assuming the moment growth rate. Take \(T=A_9\), \(v=h_2\), \(L=\log\alpha_9\), \(a=54271688\). The integer lemma compares the last numerator and denominator after cancelling the common multiplicity. Their identification is external. |
| `strip_lower` | For positive \(n\), \(J(n)\) indexes the tile paths on \(n\) sites, \(T(n)=T_n\), \(v(n)=f_n\), \(L(n)=\log\rho(T_n)\), \(r=\log\alpha_7,\ s=\log\alpha_9\). This proves the log form of (2). Use a singleton, unit matrix and unit vector with \(L(0)=0\) at \(n=0\). The limits in the hypotheses are supplied by (1) and the count of the weighted rectangle in the two directions. |
| `gram_factor`, `trace_bound`, `diagonal_trace` | \(C=(BB^t)^3 B\) has \(CC^t=(BB^t)^7\). The squared length of \(C^t x\) is at most \(\|x\|^2\operatorname{tr}(CC^t)\) by Cauchy–Schwarz. Applying this to a top eigenvector proves the trace comparison in (3). |
| `pass`, `alternating`, `drop_constant`, `diagonal_upper` | The index \(n\) here is **one less** than \(n\) in §3. \(J(n)\) indexes all words of length \(n+1\), \(B(n)=B_{n+1}\), \(x(n)\) is a nonzero top eigenvector of \(R_{n+1}\) and \(a(n)\) its eigenvalue. The `tile` and `cut` hypotheses are the tiling estimate after taking the long limit and (4). \(D,z,b\) are as in §3, with \(z\) called `v`. Both orientations of the vector test are hypotheses. The code relaxes \(b^{2n+1}\) to \(b^{2n+2}\) before taking the limit. |
| `enclosure`, `old_bound` | The final log inequalities imply the rational bounds on \(W\). The width-two comparison gives the bounds on \(W_\ell\) from \(11 W_\ell^3=\rho(T_2)\). |

The combinatorial bijections and boundary-condition proof are on paper. Kernel enumeration of the width-nine and seven-diagonal transfers at their full sizes was judged infeasible under the resource limits. Those computations use standalone integer checkers.
