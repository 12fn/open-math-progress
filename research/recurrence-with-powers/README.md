# Lyness' recurrence with a power: k = 1 is the border

**In short.** Start with two positive numbers and make a sequence. Each new number is computed from the two before it: add a fixed positive number α to the last one, and divide by the one before it. This is a famous recurrence, named after R. C. Lyness, and its numbers always stay between two bounds. Now raise both terms to a power k:

```math
x_{n+1}=\frac{\alpha+x_n^k}{x_{n-1}^k}.
```

What happens? In 2013 Elias Camouzis conjectured that the numbers stay bounded for every k up to 1 (Conjecture 1.7), and that for every k above 1 there are starting numbers from which they do not (Conjecture 5.5). **Both conjectures are true, for every α > 0.** For k below 1 there is an explicit interval that catches every sequence. For k above 1 every start that is far enough from 1 leads to an unbounded sequence.

**Conjecture 1.6** of the same paper is about a large family of 49 types of recurrences and says that for 0 < k ≤ 1/2 every solution is bounded. The paper proves it for 48 types. The missing one is the recurrence above, so together with the paper this conjecture is settled as well: it is true.

**An example you can check by hand.** Take α = 1 and start with 1, 1.

| k | the numbers | |
|---|---|---|
| 1/2 | 1, 1, 2, 2.414, 1.806, 1.508, 1.658, 1.863, 1.836, 1.726, … | stays bounded |
| 1 | 1, 1, 2, 3, 2, 1, 1, 2, 3, 2, 1, 1, … | repeats for ever |
| 2 | 1, 1, 2, 5, 13/2, 173/100, 0.0945, 0.337, 124.7, 136800, … | unbounded |

For k = 2 and α = 1 the theorem below says: as soon as one of the numbers is above 4096 = 2¹² or below 1/4096, the sequence is unbounded. Here this happens at the tenth number. For k = 1/2 and α = 1 it says: whatever the start, for every number K > 256 = 2⁸ all terms from some point on lie between 1/K and K.

> **Checking status (23 December 2026):** short hand proof. The notes behind this page were refereed once, by a separate AI session with its own programs. That session found no gap in the proof. It corrected the interval in Conjecture 1.6 and the credit for Conjecture 1.3, and it gave a shorter proof with explicit constants, which is the one on this page. **The shorter proof was then carried out step by step in Lean 4** ([lean/](lean/README.md)), so it does not rest on one reader. Both theorems and Conjectures 1.7 and 5.5 are proved there in full. Conjecture 1.6 is not: only the missing case is in Lean, the other 48 are theorems of the paper. The statements of the conjectures were compared with the page images of the paper. The text of this page was then refereed once, by another AI session with its own programs. It found no error in the proof. Its small corrections are included. There has been no peer review, and no human expert has checked it.

> **Prior work (23 December 2026):** we found no earlier proof of Conjectures 1.7 and 5.5, but some important places could not be searched, above all lists of papers that cite the source. See [audit/PRIOR_WORK.md](audit/PRIOR_WORK.md).

## The source

E. Camouzis, [*Boundedness of solutions of a rational equation with a positive real power*](https://campus.mst.edu/ijde/contents/v8n2p2.pdf), International Journal of Difference Equations 8 (2013), no. 2, 135–178. The general equation is

```math
x_{n+1}=\frac{\alpha+\beta x_n^k+\gamma x_{n-1}^k}{A+Bx_n^k+Cx_{n-1}^k},\qquad n=0,1,\dots,\qquad(1.1)
```

"with nonnegative parameters, arbitrary nonnegative initial conditions such that the denominator is always positive, and k ∈ (0, ∞)" (p. 136). It has 49 special cases, depending on which parameters are positive and which are 0. The conjectures are:

> *Conjecture* 1.6 (p. 139). Assume that k ∈ (0, 1/2]. Show that every solution of (1.1) is bounded.
>
> *Conjecture* 1.7 (p. 139). Assume that k ∈ (0, 1]. Prove that every solution of the special case: 25: $`x_{n+1}=\frac{\alpha+x_n^k}{x_{n-1}^k}`$, n = 0, 1, …, is bounded.
>
> *Conjecture* 5.5 (p. 166). Prove that (5.10) possesses unbounded solutions for each k ∈ (1, ∞).

Equation (5.10) is again special case 25.

**What stands.** All three conjectures were right.

## What is proved

Let α > 0 and c = max(|ln α|, ln(1 + α)). A solution is positive if $`x_{-1},x_0>0`$. (In special case 25 no term can be 0, because every term is needed in a denominator later.)

**Theorem 1.** Let 0 < k < 1. Every positive solution of $`x_{n+1}=(\alpha+x_n^k)/x_{n-1}^k`$ satisfies

```math
\limsup_{n\to\infty}\,\lvert\ln x_n\rvert\ \le\ \frac{2c}{(1-k)^2} .
```

So for every number R above this bound all terms from some point on lie between $`e^{-R}`$ and $`e^R`$.

**Theorem 2.** Let k > 1 and Θ = min(k, k/(k − 1)), which is larger than 1. Every positive solution with

```math
\max(\lvert\ln x_0\rvert,\lvert\ln x_{-1}\rvert)\ >\ \frac{(k+1)(k+2)\,c}{\Theta-1}
```

is unbounded.

**Corollary.** Conjecture 1.7 is true. (For k = 1 this was known, see below.) Conjecture 5.5 is true, for every α > 0. Together with the results of the paper for the other 48 cases, Conjecture 1.6 is true.

The proof is about two pages. It is in [PROOF.md](PROOF.md).

## How the proof works

Write X and Y for the logarithms of $`x_n`$ and $`x_{n-1}`$, and X⁺ for the larger of X and 0. Then

```math
\ln x_{n+1}=k\,(X^+-Y)+\varepsilon,\qquad\lvert\varepsilon\rvert\le c .
```

So up to a bounded error we study a map made of straight pieces, T(X, Y) = (k(X⁺ − Y), X). The size of a pair is measured by

```math
V(X,Y)=\lvert X\rvert+(\text{distance from }Y\text{ to the interval }[0,X^+]).
```

- For k = 1 the map T does not change V at all.
- For k < 1 two steps of T multiply V by at most k(2 − k), which is less than 1. So large values shrink, until the error c matters.
- For k > 1 three steps of T multiply V by at least Θ > 1. So V grows without end, once it is large compared with c.

V is not a new idea. It is the shape that Lyness' classical invariant $`(1+\frac1x)(1+\frac1y)(\alpha+x+y)`$ takes in logarithms, seen from far away.

## A remark on Conjecture 1.3

Conjecture 1.3 of the paper (p. 137) says that for k ≥ 4 there are unbounded solutions in the special cases 27, 29, 35, 42 and 47. We mention it only as a remark. For case 27, which after scaling is $`x_{n+1}=A+x_n^k/x_{n-1}^k`$, the credit belongs to S. Stević, who settled it before the paper appeared: according to its abstract, a paper of 2007 shows that $`x_{n+1}=A+x_n^p/x_{n-1}^r`$ has positive unbounded solutions if p² ≥ 4r > 4. For p = r = k this is k ≥ 4. We have seen only the abstract. All five cases, for all positive parameters, follow by an argument of a few lines. It is in [PROOF.md](PROOF.md), Section 7, and in the Lean file.

## What is not proved

- **Whether the solutions converge for k < 1.** In the example they seem to. We prove only that they stay bounded.
- **What starts near 1 do for k > 1.** The constant solution, for example, is bounded. Theorem 2 is only about starts far from 1, and we do not claim that its threshold is the best possible.
- **The other 48 cases of Conjecture 1.6** are not proved again here. We rely on the paper.

## What was known, and by whom

- **Lyness' equation, k = 1:** it has been studied by many authors, and its invariant shows that every solution is bounded. The paper gives the invariant and references on pp. 165–166. For α = 1 every solution repeats after five steps.
- **E. Camouzis (2013):** the conjectures; 48 of the 49 cases of Conjecture 1.6; and Conjecture 5.5 for k = 2 and 0 < α < 1, with a precise description of the unbounded solutions for small starting values (Theorem 5.6).
- **S. Stević,** *On the recursive sequence $`x_{n+1}=A+x_n^p/x_{n-1}^r`$*, Discrete Dynamics in Nature and Society 2007, Article 40963: see the remark above. A second paper in the same journal, 2007, Article 34517, treats the case p = r.

## Check it yourself

```sh
sh check.sh        # a few seconds, needs Python 3.9
```

Set `PYTHON` to choose an interpreter.

[check.py](check.py) recomputes the example. It checks the inequalities for the map T with exact fractions in 30,000 random cases, and those for the equation itself with ordinary floating-point numbers in 100,000 random cases, each for k < 1 and for k > 1. It also follows 120 long solutions ([check.out](check.out)). The programs test finitely many cases. The theorems rest on the proof. The Lean file and how to compile it are in [lean/](lean/README.md).

## Not checked

- **Not seen:** any list of papers that cite the source, and the full text of the two papers of Stević. An earlier proof could be there.
- **The proofs in the paper for the other 48 cases** were read by an AI session for 0 < k ≤ 1/2, without finding a gap. They are not in Lean. One of them (Theorem 5.3) uses a result of R. DeVault, G. Ladas and S. W. Schultz (1998), which was not seen.
- The conjectures were compared with the page images. The other quotations were compared with the text extracted from the PDF file.

## Use of AI

The notes, the programs, the Lean proof, the refereeing, the search for prior work and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite Camouzis for the question and the conjectures.
