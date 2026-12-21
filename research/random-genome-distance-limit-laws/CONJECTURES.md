# Pattern ledger

The proposed limit and Gaussian cutoff are proved. No conjecture is needed. Equation numbers refer to the [paper proof](proof.md). Computational evidence is described in [the certificate notes](certificates/README.md).

| Pattern | Status and evidence |
|---|---|
| The unrestricted cycle inventory has Ewens parameter \(1/2\). | Proved by labeled block counting in (2), checked for every partition through \(n=20\). |
| Conditioning on a fixed chromosome count has a vanishing effect on the entire breakpoint type. | Proved in §2 by (5). The sharper equivalent \(e^{-1/2}/(4n)\) for total variation and \(1/(8n^2)\) for the chi-square divergence are proved in (16). The leading contribution is a multiple of the centered number of shared edges. The exact projection and remainder checks cover \(4\le n\le20\) and all \(h\). |
| The normalized counts in all residue classes tend jointly to independent standard normals. | Proved for every fixed modulus and sampling rule in (6)–(8). Short-cycle factorial moments approximate Poisson moments, while the omitted count vanishes on the fluctuation scale in each fixed absolute moment. |
| The score is exactly a disjoint packing, followed by ceiling rounding in the distance. | Proved in §4 for the specified moves, using the supplied argument. The packing and rounding bounds were checked for \(2\le q\le13,\ 2\le n\le20\). |
| Prices at equal supply suffice at every nonnegative supply. | Proved in (11)–(13) and [Lean](lean/Prices.lean). Subadditivity, symmetry and the two endpoint prices characterize the extended face among nonnegative functions. Integer and ceiling errors together cost at most \(2q-3\) in (14). |
| At \(q=4\) the face is a segment with endpoints \((0,1),(2/3,1/3)\). | Proved in §6 and checked by both vertex methods. |
| The normalized law is Gaussian precisely for \(k=2,3,4\), with variances \(1,1,5/4\). | Proved in (15) and §6. For every larger \(k\), the two bounding forms differ in variance by \(1/18\). [Lean](lean/Cutoff.lean) proves the resulting non-Gaussian obstruction. |
| The mean of the limit is strictly negative from \(k=5\) on. | Proved at the end of §6. Moment convergence gives the first correction of order \(\sqrt m\) to the centering. |

## Finite evidence only

* At \(n=18,h=1\) each of the six residue inventory distances for \(q=1,\ldots,6\) is below \(0.008\), reproducing the target probe. The full type exceeds that threshold. The exact checks distinguish these statistics.
* For \(q=2,\ldots,13\) the vertex counts in order are \(1,1,2,2,3,4,7,7,12,18,22,40\), certified by independent enumeration and clipping. No general monotonicity or growth law is claimed.

## Limits of the reasoning

The conditional matching itself is at distance \(1-p_h\to1\) from uniform. Convergence of the type follows after averaging the within-gene matching over the stabilizer of the reference. The residue vector satisfies an exact congruence, so an unqualified claim of independence at finite \(n\) would also be wrong. The asymptotic assertions fix \(k\) and, in the conditional model, \(h\).
