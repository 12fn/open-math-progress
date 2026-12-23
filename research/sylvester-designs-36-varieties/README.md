# Are Sylvester designs the best field trials for 36 varieties?

> **Checking status (22 December 2026): AI-generated, read by two AI referees, no human review. This is a partial result: the full conjecture is not proved.** One AI agent wrote the proofs ([proof.md](proof.md)). One AI referee (Claude) read every step, recomputed the numbers with its own programs, and found no mathematical error. It asked for corrections to wording and scope, which have been applied. The coordinating AI session also read the proofs and confirmed all inequalities with its own exact program. **One file has another origin:** [all-block-designs.md](all-block-designs.md) was found and written by the referee. The coordinating AI session checked every step of it by hand and with its own exact program. **Re-checked on our other machine by a separate AI session** (also Claude): it checked every step of both files by hand, recomputed the numbers with new programs, reran the checks here, and found no wrong statement. Nothing here is in Lean.

**It is conjectured that Sylvester designs are the best possible for 36 varieties in 48 blocks of 6 plots. We prove this for two of the three usual criteria in a natural class of designs. For all block designs of this size we prove that no design can lower the average variance by more than 0.00001 percent below that of a Sylvester design.** The conjecture is due to R. A. Bailey, Peter J. Cameron, L. H. Soicher and E. R. Williams (2020), and in a wider form to Bailey and Cameron (2024). Whether a slightly better design exists stays open.

**Links:** [proofs](proof.md) · [repeated varieties and unequal replication](all-block-designs.md) · [prior work and credit](PRIOR_WORK.md) · [open questions](CONJECTURES.md) · [referee report](audit-opus/AUDIT.md)

## In plain words

**Why small blocks?** Suppose you want to compare 36 varieties of wheat, with 8 plots for each. Soil is never uniform. One corner of the field is wetter, another has been fertilised for longer. So the field is cut into *blocks*, small groups of neighbouring plots with similar soil, here 48 blocks of 6 plots. Differences between blocks can then be removed in the analysis. But only 6 of the 36 varieties fit into a block. Most comparisons have to go through other varieties.

**A small example.** Take three varieties A, B, C, and three blocks of two plots: {A, B}, {B, C}, {C, A}. Let one plot have variance $`\sigma^2`$.

* A minus B can be read directly in the first block, with variance $`2\sigma^2`$.
* It can also be read through C, as (A minus C) plus (C minus B), with variance $`4\sigma^2`$.
* The best combination of both has variance $`\frac43\sigma^2`$.

Without block differences, two plots for each variety would give $`\sigma^2`$. The *efficiency* is the ratio $`3/4`$. The missing quarter is the price of the small blocks.

**Why efficiency matters.** With 36 varieties, the choice of who shares a block with whom decides how high this price is. The plots, the seed and the work stay the same. A better arrangement gives more precise results for free. For our size the best efficiency known is $`7007/8196\approx0.854929`$. The average variance is then about 17 percent higher than it would be if blocks were not needed. So these blocks pay off as soon as they reduce the variance of a plot by more than about 14.5 percent.

**Why 36 is special.** For 25 or 49 varieties there are balanced square lattice designs, in which every two varieties meet exactly once. For 36 they would need an affine plane of order 6, which does not exist. Bailey, Cameron, Soicher and Williams found substitutes. In these, two varieties meet twice if they are joined in the *Sylvester graph*, and once otherwise. This graph has 36 points, 5 lines at each point, and no triangles or squares. Such a design is called a *Sylvester design*. One of them is easy to describe. Put the varieties on a 6 by 6 grid in such a way that two varieties share a row or a column exactly when they are at distance 3 in the graph. The 6 rows and the 6 columns are blocks. So is each variety together with its 5 neighbours in the graph.

## What is proved, and for which designs

Three criteria are in use. *A-optimal* means the least average variance of a difference. *D-optimal* means the smallest confidence region for all differences together. *E-optimal* means the least variance for the worst comparison, suitably scaled. We write $`A`$ for the efficiency above.

A block is *clean* if no two of its varieties meet in any other block.

| Designs with 36 varieties in 48 blocks of 6 | What is proved |
|---|---|
| No variety twice in a block, 8 plots for each variety, and **every variety lies in a clean block that belongs to six disjoint blocks** | Exactly the Sylvester designs are A-optimal and D-optimal. (Theorem A) |
| **A variety is repeated in some block, or the numbers of plots differ** | Always strictly worse than a Sylvester design, for A and for D. (Theorem E) |
| **All block designs** | $`A\le0.85492928453`$, and a design at least as good as Sylvester must look as described below. (Theorem B) |
| **All block designs, E-optimality** | **Open.** We show it only for a narrow class, see below. |

**Theorem A.** In the class of the first row, exactly the Sylvester designs are A-optimal, D-optimal, and optimal for every criterion $`\Phi_p`$ with $`0\le p\le1`$. If the design is *resolvable*, that is, if its blocks form 8 complete replicates, then the condition says just that the clean blocks cover the varieties. One replicate of six clean blocks is enough. The three designs with eight replicates in the paper of 2020 all lie in this class.

**Theorem B.** Every block design of this size satisfies

```math
A\le0.85492928453,\qquad\text{while Sylvester designs have}\quad A=\frac{7007}{8196}=0.85492923377\ldots
```

The gap is less than $`5.1\cdot10^{-8}`$. The ceiling quoted in the paper of 2020 is 0.854931. A design that is at least as good as a Sylvester design for A or D, and is not one itself, has all of these properties:

* no variety is repeated in a block, and every variety has 8 plots;
* every two varieties meet once or twice;
* the pairs that meet twice form a graph with 5 lines at each point and no triangles or squares;
* this graph has between 117 and 143 pentagons (the Sylvester graph has 144);
* some variety lies in no clean block that belongs to six disjoint blocks.

**Theorem E.** A design with a repeated variety in a block, or with unequal numbers of plots, is strictly worse than a Sylvester design for A, D and every $`\Phi_p`$ with $`0\le p\le1`$. The proof is in [all-block-designs.md](all-block-designs.md). The name has nothing to do with E-optimality.

**A step that works for other graphs (Theorem C).** Let $`G_0`$ be a connected $`k`$-regular graph with $`d+1`$ distinct eigenvalues, $`d\ge2`$, and girth at least $`2d-1`$. For every $`t>k`$ it minimises $`\mathrm{tr}\,(tI-A)^{-1}`$ among $`k`$-regular graphs of the same size and girth at least $`2d-1`$ that have at least as many $`(2d-1)`$-cycles. This is a short consequence of the linear programming method of [Nozaki](https://arxiv.org/abs/1407.4562) and of [Cohn and Kumar](https://doi.org/10.1090/S0894-0347-06-00546-7). We have not found it stated, and we do not claim it as new.

## What is not known

The conjecture in its wider form is Conjecture 3.4.1 of Bailey and Cameron:

> Sylvester designs are A-, D- and E-optimal among all block designs with 36 points and 48 blocks of size 6.

Their statement requires neither resolvability, nor equal replication, nor that a block has no repeated variety.

* **For A and D it is open**, even for resolvable designs. What is left are the designs in the list under Theorem B. We do not know whether one exists.
* **For E we prove very little.** Sylvester designs are E-optimal among designs whose graph of pairs meeting twice has no triangles or squares and at least 144 pentagons (every pair meeting once or twice, 8 plots each). We prove nothing beyond that, not even in the class of Theorem A.
* **Looking only at the graph cannot finish the proof.** We found a graph with 5 lines at each point, no triangles or squares, and 137 pentagons. If it came from a design in this way, that design would beat the Sylvester designs, with $`A\approx0.8549292424`$. We do not know whether it does. The graph is in [certificate.json](checks/certificate.json).

More is in [CONJECTURES.md](CONJECTURES.md).

## Why it works

The average variance depends only on the eigenvalues of a matrix that records how often each two varieties meet. The sums of the powers of these eigenvalues count closed walks in the graph of pairs meeting twice: triangles, squares, pentagons. Repeats, unequal replication, triangles and squares all cost more than they can gain. For the remaining graphs the number of pentagons decides how strong a bound we get. With at least 144, the number in the Sylvester graph, nothing beats that graph. A clean block forces extra pentagons around its varieties. If the clean blocks cover all varieties, there are at least 144.

The proof is on paper, apart from numerical inequalities. Each of these holds for a whole range of a variable, and is checked in exact arithmetic.

## Credit

* **The designs, their efficiency, the ceiling 0.854931 and the conjecture:** R. A. Bailey, Peter J. Cameron, L. H. Soicher and E. R. Williams, [*Substitutes for the Non-existent Square Lattice Designs for 36 Varieties*](https://doi.org/10.1007/s13253-020-00388-1), *Journal of Agricultural, Biological and Environmental Statistics* 25 (2020), 487–499, section 7 ([arXiv:1912.08087](https://arxiv.org/abs/1912.08087)).
* **The wider conjecture:** R. A. Bailey and Peter J. Cameron, [*Laplacian eigenvalues and optimality*](https://doi.org/10.1017/9781009465939.004), in *Groups and Graphs, Designs and Dynamics*, Cambridge University Press (2024), p. 247.
* **The bounding method** is a standard moment bound. **What we add**, as far as a limited search shows, is the reduction to graphs without triangles or squares, the lower limit of 117 pentagons, the clean-block theorem and Theorem E.
* **That the Sylvester graph is determined by its parameters** is known (Brouwer, Cohen and Neumaier).

We do not claim to be first. GitHub was searched only briefly, searches of Stack Exchange and the general web are still missing, and one work that cites the paper of 2020 is not identified. See [PRIOR_WORK.md](PRIOR_WORK.md).

## Limits

* Everything is for exactly 36 varieties in 48 blocks of 6.
* The model is the usual one: a variety effect plus a block effect plus independent errors of equal variance.
* A gain of 0.00001 percent has no practical value. For the average variance, the question of a better design is now only a mathematical one.

## Running the checks

From this folder, run `bash verify.sh`. The main part needs only Python 3 and takes about a minute and a half. The referee's programs run if a C++ compiler and the packages sympy, numpy and networkx are there. Otherwise the script names them as skipped.

| Command | What it checks |
|---|---|
| `python3 checks/check.py` | All inequalities of [proof.md](proof.md), the explicit Sylvester design, the graph with 137 pentagons, and a separate enumeration of the graphs with a clean replicate. Exact. |
| `python3 checks/mutate.py` | 27 damaged certificates and data sets, which must all be rejected. |
| `python3 checks/theorem_e.py` | The six inequalities of Theorem E by Sturm's theorem, seven altered versions that must be refused, and 40 random designs. Exact. |
| `python3 checks/sanity.py` | Tries to break the lemmas on 119 graphs with one square and on 60 altered designs. |
| `python3 checks/block_inequality.py` | The examples in [CONJECTURES.md](CONJECTURES.md). |

The programs in `audit-opus/programs/` are the referee's. `ref_objects.py` compares with the text of the paper, which we do not include.
