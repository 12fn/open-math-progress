# When does a better weighing plan beat the published formula?

> **Checking status (22 December 2026): AI-generated, read by two AI referees, no human review.** The two main results ([proof.md](proof.md) and [six-optima/proof.md](six-optima/proof.md)) were written by an AI agent (OpenAI GPT-6.3 Astra, via Codex). Each was then attacked by a separate AI referee from another vendor (Anthropic Claude). The referees found no error in a proof step. They asked for corrections to wording and credit and for a missing case in one list, and showed that a side conjecture was false. All corrections are applied. **Re-checked on our other machine by a separate AI session** (also Claude): it derived the constants again by hand, repeated the searches with its own programs and found no mathematical error. It read this corrected text, settled one case we had left open (eleven objects, thirteen weighings) and had a guard in five check programs repaired. It could not open the 2003 and 2006 papers, so the quotations rest on the first check. **One file has a weaker status:** the [further cases](further-cases.md) were written by the first referees and checked by two more AI sessions. Lean checks a small part of the second result and nothing of the first, [see below](#what-lean-proves-and-what-it-does-not).

**For every number of objects $`n=4p-1\ge7`$ there is a number of weighings between $`n`$ and $`2n`$ at which some plan beats the published large-number formula.** The formula is right once the number of weighings is large enough. Ábrego, Fernández-Merchant, Neubauer and Watkins (2006) knew one such *anomaly*, for seven objects, and suspected that there are some for all $`n\ge7`$. We also show that anomalies can last for arbitrarily many blocks of $`n`$ weighings. Separately, we compute six cases of the formula that the same paper left open.

**Links:** [proof](proof.md) · [six optima](six-optima/README.md) · [further cases](further-cases.md) · [prior work and credit](PRIOR_WORK.md) · [open questions](CONJECTURES.md) · [referee report](audit-opus/AUDIT.md) · [second referee report](six-optima/audit-opus/AUDIT.md)

## In plain words

You have $`n`$ objects and a scale with one pan. Each reading has a small random error. You may weigh several objects at once, and work out the single weights from all readings together. That is usually better than weighing the objects one by one.

A plan with $`m`$ weighings is a table $`X`$ of zeros and ones with $`m`$ rows and $`n`$ columns. A one means that the object is on the pan. A standard measure of quality is the determinant $`\det(X^{\mathsf T}X)`$: the larger it is, the smaller the joint uncertainty of the weights. A plan with the largest determinant is called *D-optimal*.

Write the number of weighings as $`m=nt+r`$ with $`0\le r<n`$, so $`t`$ counts full blocks of $`n`$ weighings. For $`n=4p-1`$ the largest determinant is given by a polynomial $`P(n,r,t)`$ in $`t`$, **once $`t`$ is large enough**. For smaller $`t`$ another plan may beat the formula. That is an *anomaly*. For seven objects the formula is $`P(7,r,t)=1024\,(t+1)^r\,t^{7-r}`$.

**A small example.** Seven objects, ten weighings, so $`t=1`$, $`r=3`$. The formula gives 8192. This plan has determinant 8748:

```text
object     1 2 3 4 5 6 7
weighing 1 0 0 1 1 1 0 1
         2 1 0 0 0 0 1 1
         3 1 1 1 0 0 0 0
         4 0 0 1 1 0 1 0
         5 1 0 1 0 1 1 0
         6 1 0 0 1 0 0 1
         7 0 1 0 0 1 1 1
         8 1 1 0 1 1 0 0
         9 0 1 0 1 0 1 0
        10 0 1 1 0 0 0 1
```

The first weighing puts objects 3, 4, 5 and 7 on the pan.

## Exact statements

$`G(m,n)`$ is the largest $`\det(X^{\mathsf T}X)`$ over all $`m\times n`$ tables of zeros and ones, and $`n=4p-1`$. There is an anomaly at $`(t,r)`$ with $`t\ge1`$ if $`G(nt+r,n)>P(n,r,t)`$. $`T(n)`$ is the largest $`t`$ with an anomaly at some $`r`$.

**Theorem 1 (every dimension).** Let $`p\ge2`$, and let $`u`$ be the least number above $`p`$ that is a power of two or three times a power of two. Then there is a plan for $`n=4p-1`$ objects with $`m=4u-1`$ weighings, $`n<m<2n`$, and

```math
\det(X^{\mathsf T}X)=4p\,u^{\,n}>P(n,4(u-p),1).
```

| objects $`n`$ | weighings $`m`$ | determinant of this plan | formula |
|---:|---:|---:|---:|
| 7 | 11 | 17496 | 16384 |
| 11 | 15 | 50331648 | 45562500 |
| 19 | 23 | 12187194800209920 | 11034189414062500 |

The authors do not define an anomaly formally and require only $`m\ge n`$. Read as existence of some $`t\ge1`$, their suspicion is therefore true for every $`n=4p-1\ge7`$. All these anomalies have $`n<m<2n`$. We do not claim one with $`t\ge2`$ for every $`n`$: that is shown here only for $`n=7`$, $`n=11`$ and $`n=10\cdot2^k-1`$ with $`k\ge16`$. Other congruence classes of $`n`$ are not addressed.

**Theorem 2 (no fixed number of blocks is enough).** Let $`h=2^k`$ with $`k\ge16`$ and $`n=10h-1`$. For every whole number $`1\le t\le h/32`$ there is an anomaly at some $`r`$, which may depend on $`t`$. So $`T(n)`$ is unbounded. More precisely

```math
\limsup_{p\to\infty}\frac{T(4p-1)}{4p-1}\ \ge\ \frac1{250}.
```

In the other direction, with $`N=n+1`$ and $`n\ge7`$,

```math
T(n)\le\max\Bigl\{N^2,\ 8\bigl(1+\sqrt{N^2/(8n)+1/4}\,\bigr)^n\Bigr\}.
```

The gap between the two bounds is huge.

**Theorem 3 (seven and eleven objects).** $`T(7)=2`$ and $`T(11)=3`$.

* For seven objects the anomalies are exactly $`(t,r)=(1,3),(1,4),(1,5),(2,4)`$, that is 10, 11, 12 and 18 weighings. The last one is the example of the 2006 paper.
* For eleven objects the anomalies with $`t=2`$ are exactly $`r=3,4,5,8,9`$, and $`(3,4)`$ is one with $`t=3`$. For $`t=1`$ there are anomalies at $`r=4,5,7,8,9`$ and none at $`r=0,1,2,6,10`$. Here $`r=3`$ is undecided.

The plans we list for these sizes beat the formula. The value at 18 weighings is from the 2006 paper, and the plan with 37 weighings has a structure described in the proof. The others come from a heuristic search. **Their determinants are lower bounds, not proved maxima.**

| objects | weighings | $`(t,r)`$ | determinant of our plan | formula |
|---:|---:|---:|---:|---:|
| 7 | 10 | (1,3) | 8,748 | 8,192 |
| 7 | 11 | (1,4) | 19,683 | 16,384 |
| 7 | 12 | (1,5) | 35,046 | 32,768 |
| 7 | 18 | (2,4) | 684,375 | 663,552 |
| 11 | 15 | (1,4) | 52,953,088 | 45,562,500 |
| 11 | 16 | (1,5) | 100,663,296 | 91,125,000 |
| 11 | 18 | (1,7) | 390,625,000 | 382,205,952 |
| 11 | 19 | (1,8) | 738,671,875 | 668,860,416 |
| 11 | 20 | (1,9) | 1,230,000,000 | 1,170,505,728 |
| 11 | 25 | (2,3) | 15,299,781,854 | 15,288,238,080 |
| 11 | 26 | (2,4) | 24,978,882,733 | 24,461,180,928 |
| 11 | 27 | (2,5) | 37,114,057,750 | 36,691,771,392 |
| 11 | 30 | (2,8) | 120,952,258,560 | 119,092,385,160 |
| 11 | 31 | (2,9) | 170,591,256,576 | 170,131,978,800 |
| 11 | 37 | (3,4) | 1,259,386,000,000 | 1,255,306,865,868 |

**Theorem 4 (six cases of the formula).** The 2006 paper says of the remainders $`r=n-10,\ n-11,\ n-14,\ n-15`$: "We have not analyzed these cases." We determine $`P(n,n-10,t)`$ for $`n=67,71,75,79`$ and $`P(n,n-11,t)`$ for $`n=35,39`$. These are selected instances of that exclusion. The formulas, their proof and their checks are in [six-optima](six-optima/README.md). They hold for all sufficiently large $`t`$. We do not say how large.

## Why it works

**Theorem 1.** A Hadamard matrix is a square table of plus and minus ones whose rows are mutually perpendicular. Take one of order $`4u`$, delete a row and a column, and keep only $`n`$ of the columns. This classical plan is almost perfectly balanced. The formula comes from a different kind of plan, and at $`t=1`$ it pays a price that can be bounded with the first terms of a logarithm.

**Theorem 2.** For large $`t`$ the best plan is found by comparing graphs, and the first thing compared is the number of triangles. So the formula always uses a graph without triangles, if there is one. For smaller $`t`$ a few triangles can be worth it, because they allow far fewer closed walks of length four. Our graph is a pentagon with every corner replaced by a cluster of $`h`$ points, plus a perfect matching. The harder part is to build an actual weighing plan for it.

**Theorem 3** combines a bound on determinants with an exhaustive, exact computer check of the remaining cases.

**Theorem 4** reduces to finding the best cubic bipartite graph on 34, 36, 38 or 40 vertices. An exhaustive count shows that the list of candidates is complete.

## What Lean proves and what it does not

Theorems 1, 2 and 3 have **no** Lean part. For Theorem 4, two Lean files prove only:

* a triangle-free graph in which every vertex has more than $`2/5`$ of all vertices as neighbours is bipartite,
* one identity about matrices behind the passage to complements, and two cancellations in the formulas,
* that the listed coefficients, factors and trace lists fit together.

Lean does not prove any of the six formulas, that the list of graphs is complete, that the trace lists belong to the graphs, or the published design theorems. Details are in [faithfulness.md](six-optima/lean/faithfulness.md).

## Credit

* **The setting, the formula, the first anomaly and the suspicion** are from Bernardo M. Ábrego, Silvia Fernández-Merchant, Michael G. Neubauer and William Watkins, [*Trace-minimal graphs and D-optimal weighing designs*](https://doi.org/10.1016/j.laa.2005.06.027), *Linear Algebra and its Applications* 412 (2006), 161–221 ([manuscript](https://www.csun.edu/~ba70714/publications/tracemin.pdf)). They write: "We suspect that there are anomalies for all n ≥ 7, but the matter has not been investigated." The formula rests on their earlier paper, [*D-optimal weighing designs for n ≡ −1 (mod 4) objects and a large number of weighings*](https://doi.org/10.1016/S0024-3795%2803%2900614-1), *Linear Algebra and its Applications* 374 (2003), 175–218.
* **Seven objects.** Hudelson, Klee and Larman (1996) conjectured the formula. Neubauer and Watkins (2002) proved it for $`t\ge15`$.
* **Remainders 0, 1, 2 and $`n-1`$** are credited by the 2003 paper to Neubauer, Watkins and Zeitlin (1998).
* **Truncated Hadamard plans** are classical. New in Theorem 1, as far as we found, is the comparison with the formula in every dimension.

**We could not read the 1996 and the 1998 paper. They may already contain part of this,** above all the cases of seven objects with 10, 11 and 12 weighings. See [PRIOR_WORK.md](PRIOR_WORK.md). We do not claim to be first.

## Limits

* Everything assumes one pan, independent errors of equal size, and the determinant as the measure of quality. We claim no practical use beyond that setting.
* All results use the design theorems of the 2003 and 2006 papers, which we did not prove again.
* No complete plan was written down for Theorem 2 with $`k\ge16`$, where $`n`$ is at least 655,359. That range rests on the proof on paper. One [smaller plan](further-cases.md#a-a-complete-plan-with-three-blocks), with 1279 objects and $`t=3`$, was built and checked in full.
* The best plan in an anomaly is not known, except where the 2003 and 2006 theorems or earlier papers say so.

## Running the checks

From this folder, run `bash verify.sh`. It needs Python 3.10 or newer (standard library only) and `g++`. It takes about a minute and a half. Lean is optional: with Lean 4.33.1 and a built [formal-conjectures](https://github.com/google-deepmind/formal-conjectures) checkout, set `FC` to its folder. Without them the script says that the Lean files were skipped.

| Command | What it checks |
|---|---|
| `python3 checks/check_witnesses.py` | Every listed plan for 7 and 11 objects, the plans of Theorem 1 for $`n`$ up to 47, and the finite ingredients of Theorem 2 |
| `python3 checks/check_small.py` | That there is no further anomaly for 7 objects, and none for 11 objects with $`t\ge4`$ |
| `python3 checks/check_single.py` | The remaining exclusions for 11 objects at $`t=1`$ and $`t=2`$ |
| `python3 checks/explicit_1279.py` | The plan with 1279 objects in [further cases](further-cases.md) |
| `python3 checks/more_orders.py` | The three further pairs in [further cases](further-cases.md) |
| `bash six-optima/verify.sh` | The exhaustive count, the six formulas, nine tests with damaged data, and Lean |

All of these use whole numbers and fractions only. The plans are in [binary.json](checks/binary.json), one string of zeros and ones per weighing. The programs in [audit-opus/programs](audit-opus/programs) and [six-optima/audit-opus](six-optima/audit-opus) are the referees'. They are not part of `verify.sh`, and some need numpy, scipy, sympy or mpmath.
