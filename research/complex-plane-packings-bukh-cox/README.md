# Both complex plane lifts attain the Bukh–Cox bound

> **Checking status (21 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex), then attacked by an independent AI referee from a different vendor (Anthropic Claude) that rebuilt both constructions, plus a web prior-work audit. **Re-checked on our other machine** by a separate AI session. It checked the lower-bound algebra exactly in Q(√3) and all 28 pairs for N = 8 to 110 digits. For N = 12 it rebuilt the contraction certificate from the proof text, ran its own Newton iteration (within 5·10⁻²⁵ of the centre) and found all 66 pairs equal 1/(2+3√3). Not checked by any human.

**Prior work and scope (20 December 2026).** The lower bound is not new: it follows directly from Bukh and Cox's line bound for N = D+2, applied through the Plücker embedding (D = C(m,2) = N−2), and the optimal *line* configurations are public. **What is new is exact attainment by planes:** explicit configurations of 8 complex 2-planes in ℂ⁴ and 12 in ℂ⁵ whose Plücker vectors are decomposable and meet the bound on every pair. Previous numerical plane packings reached about 1.3444 radians (N = 8) and 0.9022 on the normalized scale (N = 12). An independent [Opus referee](audit-opus/AUDIT.md) checked the N = 8 case exactly in sympy and at 60 digits. For N = 12 it ran its own 80-digit Newton iteration from a rounded centre, converging to residual 2·10⁻⁸¹ inside the stated contraction cube. It confirmed that the lower-bound argument is valid over ℂ, and rebuilt the Lean proof of attainment (standard axioms only; the lower bound is a paper proof). Unpublished.

**Verdict: DONE.** For $`N=8,m=4`$ and $`N=12,m=5`$, let $`A_i`$
be complex $`m\times2`$ matrices with $`A_i^*A_i=I_2`$.
With $`r=N/4`$ the sharp answer is
```math
\min_{A_1,\ldots,A_N}\max_{i<j}|\det(A_i^*A_j)|
= \frac1{r(1+\sqrt3)-1}.
```
All pairs in each construction attain the displayed value. Thus
the optimal minimum Fubini–Study angle is its arccosine.

| Planes | Exact determinant modulus | Angle in radians | Angle scaled by $`2/\pi`$ |
|---|---|---:|---:|
| 8 in $`\mathbb C^4`$ | $`1/(1+2\sqrt3)`$ | 1.344870006609 | 0.856170837472 |
| 12 in $`\mathbb C^5`$ | $`1/(2+3\sqrt3)`$ | 1.431381998945 | 0.911246082339 |

Each decimal in this table is a **strict lower endpoint** with interval
width $`10^{-12}`$. See [intervals.txt](intervals.txt) for coherence
brackets too. These beat the eight-plane 1.3444 radians in
[Medra and Davidson, Table I](https://www.ece.mcmaster.ca/~davidson/pubs/Medra_Davidson_Flexible_Codebook_Design.pdf#page=6)
and the respective complex values 0.8559 and 0.9022 (the check in `angles.py` tests against a slightly stricter 0.9027) in
[Dhillon, Heath Jr., Strohmer and Tropp, Table 6](https://arxiv.org/pdf/0709.0535#page=36).
I use the scaled angle as in the Table 6 caption, interpreting its
first two columns as plane dimension then ambient dimension.

## Exact question and scope

Shortlist item 3 (unpublished note) asks

> Can complex planes attain the Bukh–Cox line bound for N=D+2?

**Yes for the two requested lifts**, where $`D=\binom m2=6,10`$.
This is an inferred question. Neither the table nor an arXiv paper
states this two-case question verbatim. The exact broader source
statement is [Jasper, King and Mixon, arXiv:1907.07848, p. 10](https://arxiv.org/pdf/1907.07848#page=10)

> Open Problem 9. Generalize the Levenstein and Bukh–Cox bounds to general subspace packings.

Only the specified determinant cases are settled. The literal general
problem and other subspace metrics remain outside this result.

The relevant [Bukh–Cox Theorem 3(b)](https://arxiv.org/pdf/1803.02949#page=3)
reads, with math typeset,

> If there is a system of $`k^2`$ equiangular lines in $`\mathbb C^k`$
> and $`d\equiv-k\pmod{k^2}`$, then
> $`\mathrm{off}_{\mathbb C}(d,k)=\theta_{\mathbb C}(d,k)= 1/(\alpha_k^*(d+k)-1)`$, where
> $`\alpha_k^*=((k-1)\sqrt{k+1}+1)/k^2`$.

Here $`k=2,d=D`$. Bukh and Cox already proved the line optimum and
constructed the frame. Credit [Magsino, Mixon and Parshall](https://arxiv.org/abs/1902.00926)
for the Delsarte-style proof and [Game of Sloanes](https://github.com/gnikylime/GameofSloanes)
for the existing unrestricted entries. The additional assertion is the
placement of **each entire frame by one unitary** on the corresponding
Plücker variety. The prior-work recheck is summarized at the top of this page. No matching
prior lift was found. The search is incomplete and no priority claim
is made. The supplied scout notes (unpublished note) motivated this
audit. Both witnesses and all checkers here were built afresh.

## Evidence and trust

- [proof.md](proof.md) is a complete mathematical proof. It derives
  the needed line inequality for nullity at least two, gives the
  eight-plane construction in radicals and proves existence for
  twelve by a contraction with integer bounds. It identifies both
  Gram matrices with the repeated-block line construction.
- [eight.txt](eight.txt) lists the eight Plücker vectors using the
  letters in the proof. [twelve.txt](twelve.txt) specifies an exact
  root through an integer centre and correction matrix. **The rounded
  centre alone is not the exact packing.** The proof gives the
  iteration, the three-element orbits and the two-column reconstruction.
- The [Lean mapping](lean/faithfulness.md) describes the independent
  kernel checks. Plane.eight_bases and Plane.twelve_bases give actual
  column pairs with exact self and cross determinants in the form of
  common self determinant and squared cross modulus. The existence
  proof, quadratic estimates, finite certificate, minors and overlap
  calculations all passed Lean 4.33.1 with only propext,
  Classical.choice and Quot.sound. Orthonormalization, the universal
  lower bound and the line-code identification are paper arguments.
- **High confidence in the mathematics.** The numerical search is
  outside the trusted argument. No claim of uniqueness, a radical
  formula for twelve, or a classification for other dimensions is
  needed. A temporary Lean diagnostic log exceeded 5 MB during
  development. It was removed, output limits were added to the
  rebuild and every retained file is below 5 MB.

## Reproduction

From this directory, for the standalone exact checks run

~~~sh
./verify.sh
~~~

This needs only Python 3.9+ and Bash. It runs check8.py (exact radical
substitutions), check12.py (integer polynomial evaluations and exact
central differences), angles.py (rational Taylor bounds), and mutate.py.
The latter expects rejection of a sign change, a duplicate vector,
a perturbed centre, a perturbed direction, a destroyed pivot and an
incorrect angle. Each checker can also take a different certificate
path as its sole argument.

For the Lean proofs use the existing FC installation with built Mathlib.

~~~sh
(cd lean && FC=~/lean/formal-conjectures ./check.sh)
~~~

This rebuilds the local dependencies and checks the final theorems
and the two Lean negative controls. To regenerate the two data-dependent
Lean sources before checking, run the following from the project root.

~~~sh
(cd lean && python3 -B bridge.py)
~~~

The generated sources are included. The final Lean statements do not
refer to the generator or assume any certificate inequalities.

For the optional numerical search only, the tested environment was
Python 3.12.3, NumPy 2.5.5, SciPy 1.18.1 and mpmath 1.3.0. With these
already installed in Python or in the local .deps directory, run

~~~sh
./run python3 search.py
python3 check12.py regenerated.txt
cmp twelve.txt regenerated.txt
~~~

The wrapper uses the requested systemd memory scope, CPU affinity and
single-threaded BLAS. Seed 0 gave an identical file here. Numerical
libraries can produce different witnesses on different systems.
Acceptance of a new witness depends on check12.py. For a fresh Lean
check against a different certificate the generation step reads
twelve.txt. No search is needed to check the supplied result.

The optional prior.py repeats the live citation-index screen with
Python's standard library. See the prior-work note at the top of this page for other searches
and access limits. The core checks use no network.
