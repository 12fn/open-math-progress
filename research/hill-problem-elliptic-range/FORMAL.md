# Verification guide

[proof.md](proof.md) contains the mathematical proof. The supplements
check selected parts separately. There is no axiom translating a Python
calculation into a Lean hypothesis and no single Lean declaration of
the full Hill theorem. Commands are in [README.md](README.md).

## Small-height calculation and independent check

[expansion.py](expansion.py) takes the two coefficients of the
generator (5) after its constant term, in real coordinates. It
conjugates both by the oscillator before taking the means, using
polynomials in cosine and sine. On $[0,\pi]$ an odd cosine power
integrates to zero by reflection. For even cosine powers only even
sine powers occur among the nonzero terms, a condition checked in the
code. Expand $\sin^{2k}=(1-\cos^2)^k$ and use the constant Fourier
coefficient $\binom{2j}j/4^j$ for the mean of $\cos^{2j}$. The
program checks (8), the anticommutator divided by two in units of
$\pi^2$, and its conjugate by the quarter-turn oscillator. All entries
are integers or Python fractions. The cubic cancellation and the
deduction of the angle expansion are on paper.

The optional [band replay](check-band.sh) uses the existing proofs
and data under [base §9](base/proof.md) and [its numerical reference
§8](base/base/proof.md). Both ODE checks, the two interpolation checks
and the direct slope checks passed in [band.log](band.log). At those
heights the two rotations are increasing, the graph derivative is
strictly between zero and one, its derivative is negative, and all
the scaled slopes meet §5. Indeed for $v=dw/du$ the derivative
of $(v+1/v)^2$ in $u$ is $2(v+1/v)(1-v^{-2})dv/du\ne0$.
Thus this is a separate witness of nonidentity. The analytic argument
in §4 already suffices.

## Lean 4.33.1 and Mathlib

[verification.log](verification.log) records the sequential run and
axioms printed for each main lemma. Only standard dependencies
`propext`, `Classical.choice` and `Quot.sound` occur.

### Analytic tests

In [Tests.lean](Tests.lean), `HillTests.finite_bad` takes a finite
family of analytic functions on the real line, each with a nonzero
value somewhere, and proves finiteness of their combined zero set on
an arbitrary compact set. Apply it in the scaled parameter, including
zero in the compact interval. Analyticity and witnesses for the
fifteen functions are supplied on paper.

* `slope` and `speed` check the slope evaluations, implicit derivative,
  product and discriminant identities using Vieta data.
* `symmetric` checks the symmetric formulas for (11). In `ratio` use
  $D=4\pi^2\Delta$, $s=1-x^2$, $t=1-y^2$, $X=l(x)$, $Y=l(y)$.
  The positive denominators and the two squared angle derivative
  formulas then give (12).
* `curvature` takes (12) as a neighborhood identity with $F=B_s^2$,
  $G=C_s$, and $v,w$ the two rotation **derivatives**. It proves
  nonvanishing of their determinant with their first derivatives
  when $F'G-FG'\ne0$.

### Shooting, return and projection

[Axis.lean](Axis.lean) adapts [the band IFT](base/Shooting.lean).
`HillAxis.companion` uses (14) with the inverse return as $V_0$.
Both parity choices rule out the forbidden projection being zero
given $V_0^q z\ne z$. The spectral hypothesis implies this inequality
by §6 even on a hyperbolic plane. `simple` proves the selected factor
has a simple zero. `branch` uses analyticity of the divided map and its
restriction at amplitude zero $(k,a(h))$ to compute the derivative
in $(k,h)$ and construct the locally unique analytic implicit branch.
The basis normalization and analytic division are justified in §6.

The runner also rechecks the applicable earlier results.

* [Frames.lean](base/Frames.lean) verifies the rotating endpoint basis
  and forbidden components on the selected plane.
* [Parity.lean](base/Parity.lean) verifies the inverse-transfer
  identity, closure, the odd obstruction on a primitive cycle and
  the projected triangle determinant.
* [General.lean](base/base/General.lean) includes `clears` and
  `least`. The former uses the nonzero first variations at all C
  hits. For the latter observe the iterated differences in the
  complex coordinate taking $x,D_\lambda x$ at the limiting height
  to $1,i$, extended by zero on the companion.
* [Tail.lean](base/Tail.lean) includes `products`, the two integer
  power estimates used at the end of §9. The band-specific results
  in that file are unnecessary here.

The phase quotient, ODE, moving sections, spectral decomposition,
actual derivatives of the shots, physical periods, velocities and
trace geometry are paper arguments. The abstract lemmas require
the relevant identities as hypotheses.

### General count

[Count.lean](Count.lean) works in coordinates dilated by $q$.

* `HillCount.pack` bounds the number of distinct natural displacement
  pairs of total one-norm at most $q$ by $R^2+\lfloor q/R\rfloor$.
  `lattice` orders a finite set of abscissae and obtains these pairs
  from consecutive integer graph points. The mean value theorem
  and injectivity of the derivative force distinct displacements.
  `from_sign` proves that injectivity from nonvanishing second
  derivative on an open interval.
* `multiples`, `discrepancy` and `mass` extend the inclusion–exclusion
  in [Tail.lean](base/Tail.lean) to arbitrary open real endpoints
  $`0\le a<b`$. The main term is $(b-a)\varphi(q)/q$.
* `arc` combines the two estimates, counting reduced abscissae with
  no natural ordinate. For an increasing companion graph use
  $f(t)=qY(t/q)$. For a decreasing graph take
  $f(t)=\lfloor q/2\rfloor-qY(t/q)$. Since $`0<qY(t/q)<q/2`$,
  integrality of the original ordinate is equivalent to the new
  ordinate being a natural number, including zero. In either case
  $t+f(t)\le q$ and the hypotheses on derivatives hold by (13).
  Apply `mass` alone for hyperbolic companions.
* `cutoff` takes $t^3=q$, $t\ge1$, and $R=\lceil t\rceil$.
  `total` sums the per-piece estimates over an arbitrary finite
  label type with at most four endpoint pairs, proving the bound
  (17) from these data. The passage from height pieces to the graph
  hypotheses, variation identity, and uniform bound on the number
  of labels are on paper.
