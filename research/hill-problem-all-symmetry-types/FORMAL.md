# What Lean checks

The sequential [runner](run.sh) uses Lean 4.33.1 and the prebuilt
Mathlib search path set by [base/lean_env.sh](base/lean_env.sh).
See [README.md](README.md) for invocation. Each file prints axiom
dependencies. The following maps the new results to the [paper proof](proof.md).

## From the linear returns to the divided equation

* [Parity.lean](Parity.lean), `HillParity.mixed`. On the disjoint union
  of the two tangent spaces take $T$ to be a forward transfer, $S$
  its inverse and $R$ the chosen reverser with the appropriate action
  on each space. The hypotheses are $RT=SR$ and $TS=1$. For $d$
  transfers the conclusion restricted to the source is (9), since
  $S^2=U^{-1}$ there.
* [Frames.lean](Frames.lean), `HillFrames.backward` and `endpoint`.
  Take $V=U^{-1}$, $H=H_d$ and $x,y=x_v,D_\lambda x_v$. The
  inverse action on these two vectors and their opposite signs under
  $A$ are supplied by §3. The proof computes the $`d`$th inverse
  iterate on both rotated vectors and uses (9) to prove the signs
  under $B$, the decomposition (10), and both projected components.
  The result holds on arbitrary real modules. The separate lemma
  `swap` proves the scalar implication after evaluating the
  symplectic pairing of two distinct eigenlines as in §4.
* [Shooting.lean](Shooting.lean), `HillShooting.simple` and `branch`.
  Here $u,w$ are either ordering of the rotations and $d$ in the Lean
  signature denotes the derivative of $u$ at the chosen height.
  The factor is the piecewise function (11). Coprimality supplies
  oddness of $p$ when required. Nonintegrality of $qw$ and the nonzero
  height derivative give the nonzero companion and simple zero.
  Given an analytic $f=\Phi$ with its restriction at amplitude zero
  as an eventual equality near $`(k,h)=(0,h_*)`$, the proof computes
  the partial derivatives, proves invertibility and constructs the
  locally unique analytic solution with amplitude as free parameter.
  It uses the same finite-dimensional invertibility argument as
  [base/General.lean](base/General.lean). The analytic division and
  derivation of the restriction from the two eigenframes are on paper.

## Closure and geometry

* `HillParity.close` applies on the disjoint union of sections with
  $T$ now a nonlinear forward transfer. The hypotheses involve only
  the specific local iterates. For odd $q$, take $D=1$ and $d=q$.
  The first conclusion gives closure after $q$ returns. For even $q$,
  take $D=Z$ and $d=q/2$. The conclusions give the half shift and
  closure. These maps may be extended arbitrarily outside the neighborhoods
  where they are used, keeping $D$ an involution.
* `HillParity.no_half` proves the odd obstruction using divisibility
  of the return count. An orbit-preserving $Z$ would carry the
  initial P point to the $`k`$th return for some $k$. Then $q$ divides
  $2k$ and must divide $k$, contradicting freeness.
  `HillParity.area` verifies noncollinearity for the first three
  projected limiting vertices in (12), given an invertible horizontal
  map and $`0<\theta<\pi`$.
* The inherited `HillGeneral.least`, `position_projection` and
  `clears` apply without a parity restriction. In `least` take the
  real-linear coordinate on the resonant plane sending $x_u,y_u$
  to $1,i$, extended by zero on the companion, fixed at $`h_*`$.
  The hypothesis on derivatives then follows by differentiating the
  iterates in §6. See [base/FORMAL.md](base/FORMAL.md) for the
  inherited lemmas, including the two-point test `HillCounting.two`.

## Infinite tail

[Tail.lean](Tail.lean) proves `HillTail.tail` for **every** $`q\ge8\,000\,000`$.
Its only functional hypotheses are the first two derivative identities
and $`-4/q<f''<0`$ on $qI$. Its conclusion includes the strict window,
coprimality and avoidance of every integer value of $f$. Use
$f(x)=qY(x/q)$. The analytic estimates and that substitution are on paper.

1. `products` proves $q^5\le(3\varphi(q))^6$ and
   $`(2^{\omega(q)})^3<27q`$. Lean checks the subsets of $`\{2,3,5,7\}`$
   by kernel reduction. The remaining primes satisfy
   $p^5\le(p-1)^6$ and $8\le p$. The product of distinct primes
   divides $q$, and Euler's product gives the first inequality.
2. `multiples` proves the error bound of one by a bijection with
   an explicit integer interval using floor division.
   `discrepancy` sifts the multiples of $d$ by a set of primes
   coprime to $d$. Inserting a new prime $p$ subtracts the sifted
   multiples of $dp$, doubling the error bound. At $d=1$ the main
   term for the full set is $\varphi(q)/100$.
3. `many` and `close_triple` show that with $t^6=q$ the candidate
   count exceeds $t^4/50+2$, hence three candidates have span at most
   $t^2$. This last step uses two-step induction on ordered candidates.
   If every span from index $i$ to $i+2$ exceeded $t^2$, the excess
   over the left endpoint at index $j$ would be at least
   $(j-1)t^2/2$, impossible at the final index.
4. `three`, from [base/Counting.lean](base/Counting.lean), proves
   that a triple of integer graph hits has span cubed greater than
   $q$ by a mean value theorem argument. Applying it to the close
   triple proves `tail`.

## Boundary

No Lean declaration asserts the full Hill theorem. The KS dynamics,
event charts, spectral decomposition, analytic data of the divided
map, time change, geometric limits and passage from these arguments
to physical orbits are established in the paper. The certified ODE
enclosures and both proofs of the finite prefix use Python integer
or rational arithmetic. There is no Python-to-Lean axiom.
