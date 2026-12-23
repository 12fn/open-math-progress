# How rare are real polynomial Gram matrices without a real spectral factor?

> **Checking status (23 December 2026): AI-generated, read by two AI referees, no human review.** An AI agent (Anthropic Claude) wrote the proof of the main theorem. One fresh AI referee (also Claude) read it and found it correct. The referee found that one side remark used a statement that is not true, and replaced it by a **new proposition with its own proof** ([proof.md](proof.md), section 4). A second AI referee (Claude, on another machine) has since read that proposition line by line and found it correct. The supervising AI session read it once by hand and found no gap ([what that reading covered](audit-opus/SECOND-READING.md)). A separate AI audit looked for prior work. The page was re-checked on our other machine on 23 December 2026, with separate programs. That check had no network access, so it did not compare the definitions and quotations with the sources. Its report is not in this folder. Nothing here is in Lean.

**Among real $`N\times N`$ polynomial Gram matrices of rank $`d<N`$, those without a real $`d\times N`$ spectral factor form a set of codimension exactly $`N-d-1`$.** So they have measure zero if $`N>d+1`$. This proves Conjecture 1 of Puoya Tabaghi and Ivan Dokmanić (2019). For $`N=d+1`$ the statement fails.

This is a short result: a count of parameters with standard tools. "Measure zero" refers to a measure that we name below, because the source leaves it open.

**Links:** [proof](proof.md) · [prior work and credit](PRIOR_WORK.md) · [open questions](CONJECTURES.md) · [referee report](audit-opus/AUDIT.md) · [second reading](audit-opus/SECOND-READING.md)

## In plain words

Some points move through space. At each time $`t`$ we know all their distances from a fixed origin and from each other. This is the same as knowing the table $`G(t)`$ of all inner products, the *Gram matrix*. Suppose that every entry of $`G(t)`$ is a polynomial in $`t`$. Can we find paths in $`d`$-dimensional space that are polynomials too?

**Not always.** Take one point with squared distance $`1+t^2`$ from the origin. In the plane this is easy: the point $`(1,t)`$ moves along a straight line. But on a line, with $`d=1`$, the position must be $`\pm\sqrt{1+t^2}`$, which is not a polynomial. If complex numbers are allowed, it works again: $`1+it`$ has squared size $`1+t^2`$.

How common are such exceptions? Take three points on a line, with inner products of degree at most 2 in $`t`$.

* If the paths are polynomials, each has the form $`a+bt`$. That makes 6 free numbers.
* The exceptions look like $`v_i\sqrt{q(t)}`$ with fixed numbers $`v_1,v_2,v_3`$ and one positive quadratic $`q`$. That makes $`3+3-1=5`$ free numbers.

So the exceptions form a smaller set, like a surface in space. Tabaghi and Dokmanić conjectured that this is the general pattern as soon as there are at least two more points than dimensions. We prove it. With only one more point than dimensions the two sets have the same size, and exceptions are not rare. For two points on a line, both counts give 4.

## Exact statement

Fix $`1\le d<N`$ and $`P\ge1`$. Let $`\mathcal G`$ be the set of real $`N\times N`$ matrices $`G(t)`$ of polynomials of degree at most $`2P`$ that are positive semidefinite for every real $`t`$ and satisfy $`\max_t\mathrm{rank}\,G(t)=\mathrm{rank}\,G(0)=d`$.

A *spectral factor* is a $`d\times N`$ matrix $`X(t)`$ of polynomials with $`G(t)=X(t)^HX(t)`$ for real $`t`$. There is always one with complex coefficients. *Codimension* here is the difference of the two dimensions. Let $`\mathcal G_{\mathbb C}`$ be the set of all $`G\in\mathcal G`$ that have no factor with *real* coefficients. Put

```math
\mathrm{top}=Nd(P+1)-\frac{d(d-1)}2 .
```

**Theorem.**

1. $`\dim\mathcal G=\mathrm{top}`$ and $`\dim\mathcal G_{\mathbb C}=\mathrm{top}-(N-d-1)`$.
2. If $`N>d+1`$, then $`\mathcal G_{\mathbb C}`$ has measure zero in $`\mathcal G`$, for the top-dimensional Hausdorff measure and for every measure that has a density with respect to it.
3. If $`N=d+1`$, then $`\mathcal G_{\mathbb C}`$ has positive top-dimensional measure, and so has the set of $`G`$ with a real factor.
4. $`\mathcal G_{\mathbb C}`$ is never empty, and it is relatively open in $`\mathcal G`$.

**The conjecture** (p. v of the arXiv version) reads: "If N > d + 1, the set of G(t) ∈ G with no real spectral factor has measure zero in G." The source does not fix the measure. It says that "it is possible to define a measure on H", a space of parameters, and to pull it back. We prove the statement in that space as well ([proof.md](proof.md), section 4).

**Point 4 is a warning.** The exceptions are a small set in dimension, but not in every sense. If $`G`$ is an exception, all matrices in $`\mathcal G`$ close to $`G`$ are exceptions too. In the example, the 5-dimensional piece is like a sheet that sticks out from a solid block. A measure that gives weight to every open piece of $`\mathcal G`$ does not see the exceptions as null.

**The size of the factor matters.** With $`d+1`$ rows in place of $`d`$, a real factor always exists (Hanselka and Sinn). In the example, that is the step from the line to the plane.

## Why it works

Write $`G=V^TSV`$. Here $`V`$ is a $`d\times N`$ real matrix that describes the space spanned by the rows of $`G`$, chosen with the smallest possible degrees. $`S`$ is a small $`d\times d`$ matrix. If $`S`$ is constant, there is a real factor. If not, then $`V`$ must have lower degree, by a total of $`m\ge1`$. That costs $`Nm`$ parameters in $`V`$ and gives back only $`(d+1)m`$ in $`S`$. The loss is $`m(N-d-1)`$.

## Credit

* **The conjecture:** Puoya Tabaghi and Ivan Dokmanić, *Real Polynomial Gram Matrices Without Real Spectral Factors*, [arXiv:1903.04085](https://arxiv.org/abs/1903.04085) (2019).
* **When a real factor exists:** Christoph Hanselka and Rainer Sinn, *Positive semidefinite univariate matrix polynomials*, [doi:10.1007/s00209-018-2137-7](https://doi.org/10.1007/s00209-018-2137-7), [arXiv:1707.08261](https://arxiv.org/abs/1707.08261). In the notation above, $`G`$ has a real factor if and only if $`\det S`$ is the square of a real polynomial. This is their Corollary 2.7, applied to $`S`$.
* An AI agent (Claude) wrote the proof of the theorem, and an AI referee (Claude) wrote the proposition on $`\mathcal H`$ and its proof.

We found no earlier proof of the conjecture. We make no claim to be first.

**A remark on the source.** The paper works with a map between $`\mathcal G`$ and a parameter space $`\mathcal H`$ and states that it is one-to-one. As far as we can see, this needs a small correction: $`1+t^2`$ has the two factors $`1+it`$ and $`1-it`$, which are two different points of $`\mathcal H`$. The parameters still describe every $`G`$, but sometimes more than once. This does not affect the conjecture.

## Limits

* The theorem says nothing about any practical method, or about data with noise.
* It does not say how likely exceptions are for a random $`G`$ if $`N=d+1`$, only that both cases occur with positive measure.
* For $`P=0`$ there are no exceptions. The case $`d=N`$ is not covered.
* The proof uses textbook facts, listed at the top of [proof.md](proof.md), without proving them.

## Running the checks

From this folder, run `bash verify.sh`. It needs Python 3 with its standard library and takes about a second. The programs were made when this page was put together. The first referee has not read them, the second has.

| Command | What it checks |
|---|---|
| `python3 checks/strata.py` | The dimension of all 75 pieces for $`d\le3`$, $`N\le5`$, $`P\le2`$, by exact ranks modulo a large prime. |
| `python3 checks/parameter_space.py` | The dimension count of section 4 at 34 points of $`\mathcal H`$ with diagonal $`\Theta`$, by exact ranks modulo a large prime. |
| `python3 checks/examples.py` | The examples on this page and in the proof, in whole numbers. |

One altered statement is also tested and must be rejected: codimension $`N-d`$ in place of $`N-d-1`$. The proof does not use a computer.
