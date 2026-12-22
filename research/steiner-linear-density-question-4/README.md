# The linear Steiner sequencing density

> **Checking status (21 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex) in a deep run, then attacked by an independent, deliberately hostile AI referee from a different vendor (Anthropic Claude) with its own LP and certificate checks, plus a web prior-work audit. **Re-checked on our other machine** (21 December 2026) by a separate AI session. It compared Keevash's Definitions 2.8, 2.9, 7.5, 7.7 and Theorem 7.8 with our application and found the (2,1) partition, divisibility, sizes, density and typicality for rank-h extensions all covered. It also confirmed the digits for m ≤ 64 and both certificates in exact integers. Not checked by any human.

**What this answers, and how firmly (21 December 2026). Read this first.** [Blackburn and Etzion, Question 4 (arXiv:2001.09103v3, p. 36)](https://arxiv.org/pdf/2001.09103v3#page=36) asks: "For a positive integer n, define L(n) to be the maximum value of ℓ such that there exists an n-point Steiner triple system with an ℓ-good sequencing. What is $\overline{\lim}_{n\to\infty} L(n)/n$?" The overbar means they ask for the limsup. We claim more: that the limit itself exists. It equals an explicit computable constant α, the best almost-sure lower bound on the range of three pairwise-independent uniform variables, with **0.29439 < α < 0.29448**.

**What is unconditional and what is not:**
- **The upper bound** lim sup L(v)/v < 0.29448 is proved with no outside theorem. The interval known before, printed by Blackburn and Etzion next to the question, was 1/4 ≤ lim sup L(n)/n ≤ 1/3. The 1/3 comes from the Stinson–Veitch bound.
- **The two certificates** bracketing α check exactly. An independent referee reproduced the digits by its own LP and re-checked both certificates from scratch.
- **The existence of the limit (the lower-bound construction)** applies [Keevash, *The existence of designs II*, Theorem 7.8](https://arxiv.org/pdf/1802.05900#page=56) to each colour class. That theorem covers partite decompositions for an arbitrary partition of the template, including triangles with two vertices in one bin, and its stated hypotheses (divisibility, part sizes, densities, typicality) are those checked in our proof. The typicality of the random colouring is a paper argument, not independently checked. So "Question 4 answered" depends on that step.
- **Correction to proof §5:** the finite bound L(v) ≤ αv + 2⌈v/m⌉ for v ≥ 256 is not proved as stated. A point can move about 1.5 bin widths, so the constant should be about 3. The main theorem does not use it.

**Prior work.** The audit found no claim of convergence, of this interval, or of a series for the constant. Finite values such as L(19) and L(21) are known from later work. Our small exact values by CP-SAT are L(7) = 3, L(9) = 3, L(13) = 4 and L(15) = 5. They sit above αv, as expected at small v. This is the linear companion of our [cyclic result, limit 5/18](../steiner-cyclic-goodness-limit-5-18/README.md). Lean covers two small algebraic lemmas only. Unpublished.

**Proved.** The limit in [Blackburn and Etzion, Question 4](https://arxiv.org/pdf/2001.09103#page=36) exists along all $v\equiv1,3\pmod 6$. Its exact value is given by the following signed binary series. Two integer certificates locate it within an interval of width $9/100000$.
```math
\boxed{\displaystyle \lim_v\frac{L(v)}v=\alpha=
\sum_{r\ge1}\frac{e_r}{2^r}},\qquad
\boxed{0.29439<\alpha<0.29448}.
```

For $m$ labels $0,\ldots,m-1$, use one coordinate per unordered label pair, allowing repeats. Write $E_{ij}=E_{ji}$ for a coordinate unit. Define $F(m,k)$ to be the bit testing whether
```math
\sum_i E_{ii}+2\sum_{i<j}E_{ij}
```
is a nonnegative linear combination of $E_{ij}+E_{il}+E_{jl}$ for $i\le j\le l$ and $l-i\ge k$. This is a finite rational test with an integer determinant formula in [Section 1](proof.md). Starting from $q_0=0$, take
```math
e_r=F(2^r,2q_{r-1})+F(2^r,2q_{r-1}+1)-1,\qquad q_r=2q_{r-1}+e_r .
```
The digits begin $0,1,0,1,-1,1,0$ and $|\alpha-q_r/2^r|\le 2^{-r}$. This specifies a computable real to arbitrary precision. Whether it simplifies to a rational or algebraic number is open here.

## Why the upper and lower bounds match

Binning any long order gives the pair equations in the limit. Conversely, a fractional solution can be refined and smoothed with arbitrarily small extra loss in span. The resulting equations admit a solution positive on every allowed triple type. Their integer constraints reduce to the usual Steiner congruences. We round global and per-point counts, correct the degrees of a random edge coloring and apply [Keevash’s Theorem 7.8](https://arxiv.org/pdf/1802.05900#page=56) to each color. This gives a construction for **every** sufficiently large admissible $v$ at any fixed density below $\alpha$. It is an existence construction with no practical size threshold.

An earlier version of this page also stated a finite bound for $v\ge256$. It is withdrawn (see the correction above). The numerical bounds use the order of offsets within bins. Since the [cyclic limit](base/README.md) is $5/18$, the endpoints give a limiting advantage greater than $14951/900000$.

## Verification

Run the following from this directory.

```bash
export FC="$HOME/lean/formal-conjectures"
bash scope.sh bash replay.sh
```

* [series.py](series.py) verifies the [initial digits](digits.txt). [check.py](check.py) verifies [lower](lower.txt) and [upper](upper.txt) by exact counts. [audit.py](audit.py) uses geometric positions and an independent error bound. See [recorded output](verified.txt).
* [Local.lean](lean/Local.lean) checks two parts of the argument in Lean 4.33.1 and Mathlib. These are the pair identities in an arbitrary additive abelian quotient and the vanishing of every symmetric functional annihilating the smoothed support. The full theorem is a paper proof.
* [Search notes](discovery/README.md) describe the numerical discovery. Search failures give no exclusion results. [Prior-work coverage](PRIOR_WORK.md) was limited by rate limits on fresh OpenAlex citing-works requests.

