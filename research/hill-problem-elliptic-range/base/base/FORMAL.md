# Partial Lean verification

The scripts use Lean 4.33.1 and Mathlib from the prebuilt project
specified by FC. [lean_env.sh](lean_env.sh) sets the search path and
runs Lean directly, without Lake or a build in that project. See
[README.md](README.md) for replay. The source files print axiom
dependencies. Each listed proof uses only a subset of
`propext`, `Classical.choice` and `Quot.sound`.

## [General.lean](General.lean)

The namespace is `HillGeneral`. The proofs adapt the applicable
portions of [Branch.lean](base/lean/Branch.lean). In each local
statement, functions can be extended arbitrarily away from the
specified neighborhoods or finite sets of evaluations. Use
$V=\mathbb R^2$ as a real pair.

| Declaration | Role in [proof.md](proof.md) |
|---|---|
| `unique_height` | With $s=\sigma$, continuous on $L$ with negative derivative, the endpoint straddle implies a unique solution for any target value in (7)'s bracket. |
| `project_cos` | Put $E$ first in the two blocks, making the section reverser `reflect`. From $URU=R$ and an eigenvector $x$ of the diagonal block with eigenvalue $\cos\theta$, it proves (6) on that eigenvector for every $m$. The recurrence is derived before projecting. The two distinct real eigenlines span the block. |
| `modes` | With $u=\xi$, $v=Y\circ\xi$ and $`d=\xi_h(h_*)`$, an odd numerator, $`4nu(h_*)=p`$ and nonintegrality of $`4nv(h_*)`$ give the zero, nonzero companion and nonzero derivative of the resonant cosine in §6. |
| `row_zero`, `edge_rows` | The row map preserves the zero test for $b_0\ne0$ and sends $H(1,k)$ to $(a_0+b_0 k,\det H)$. |
| `upper`, `branch` | The input $f$ is the analytic divided and row-transformed shooting function. Here $s,t$ are the two cosine **factors** of the determinant. The restriction at $e=0$ is the hypothesis `edge`. The proof establishes the partial derivative is invertible, applies the analytic implicit function theorem and gives a local analytic solution with local uniqueness. The restriction for all slopes can be defined by the displayed edge formula outside the local chart. |
| `close` | The two shooting conditions together with local reversing and commuting identities give a half shift by $Z$ and return at $4n$. |
| `least` | Here $P(e)$ is the first return at the branch height, $X(e)$ the initial data. The proof uses the primitive exponential from coprimality, excludes all smaller returns by limits of slopes, and derives the exact minimal period on a punctured neighborhood. |
| `position_projection`, `clears` | The slope-line identities imply injective position projection. Given the derivatives of the $q$ collision hits, all nonzero in projection, one punctured interval works for every hit. |

For the hypothesis `diff` of `least`, identify the real resonant plane
with $\mathbb C$ in a basis where $U$ acts as multiplication by
$\zeta=\exp(2\pi i p/q)$. For example take $`v_*`$ and
$`(U-\sigma I)v_*/\sqrt{1-\sigma^2}`$ to $1,i$, respectively.
The quadratic identity in §3 gives this action. Extend this real-linear
coordinate $w$ by zero on the other spectral plane, keeping it fixed
as the amplitude varies. Differentiating the observed return
difference at zero as in §6 gives $`(\zeta^m-1)w(v_*)`$ with
$`w(v_*)\ne0`$. The vertical point is fixed and (10) gives the input
periodicity. This explains how the abstract hypotheses arise.

## [Counting.lean](Counting.lean)

The namespace is `HillCounting`. The theorem `three` gives the
horizontal separation of three integer points on $f(t)=qY(t/q)$
from $`-4/q<f''<0`$. It uses `chord` on the two neighboring secants
and again on the first derivative between the resulting intermediate
points. This yields $`q<(c-a)^3`$, sufficient for the same subdivision
as §5.1. The paper uses the slightly stronger bound from interpolation.
The theorem `enough` proves the comparison of real powers in §5.2
with $t=q^{1/6}\ge10$. The theorem `two` proves the alternative
in §5.3 for points two units apart under $`0<f'<1/2`$.

## Boundary of the formalization

The KS reduction, analytic return maps, spectral block decomposition,
analytic division and identification of its edge, application of the
abstract theorems to physical data, geometry and time reparametrization
are on paper. So are the conversion of the lattice separation to a
count, the totient and inclusion–exclusion bounds, and the numerical
error analysis. The finite arithmetic and interval codes are Python,
with no Lean bridge. The project claims a computer-assisted proof with
formalized subarguments.
