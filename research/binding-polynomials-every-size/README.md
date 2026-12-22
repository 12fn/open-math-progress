# How many molecules share a binding polynomial?

A protein can bind two kinds of small molecules, called *ligands*. Imagine counting how many of each kind are attached, without being able to see which sites they occupy. A **binding polynomial** keeps one coefficient for each pair of counts. For instance, the coefficient of $`X^2Y`$ adds up the statistical weights of all arrangements with two ligands of the first kind and one of the second. The variables stand for the two ligand activities. The empty arrangement has weight 1.

A molecule is **decoupled** if sites for the same kind of ligand do not influence one another. Sites of different kinds can still interact. So knowing the binding polynomial leaves a question. **How many different choices of site constants and interactions give exactly that polynomial?** We count two choices as the same if one just renames the sites within each kind.

We allow complex numbers. The counts are *generic*, meaning they hold outside an exceptional set of coefficients defined by polynomial equations. They say nothing about how many choices are real or positive, a key question for chemistry.

> **Checking status (22 December 2026)** — AI-generated, read by one AI referee, no human review. The proofs and the referee reports were both written by the same model (OpenAI GPT-6.3 Astra) in separate sessions, which is a weaker check than two different models. Each proof had one referee report. The corrections have been applied since that reading. Lean checks only the three-list lemma.

[Proof for three sites of one kind](proof.md) · [Proof of strict loss](strict-loss.md) · [Prior work and credit](PRIOR_WORK.md) · [Note on width two](width-two.md) · [Open questions](CONJECTURES.md) · [First report](audit/AUDIT-n-by-three.md) · [Second report](audit/AUDIT-strict-loss.md)

## Two results

**Three sites of one kind.** We give an exact formula for any number $`n\ge1`$ of sites of the other kind. A standard upper bound, the *mixed volume*, counts the solutions one would expect if the coefficients in the equations could vary independently. Here many coefficients share the same site constants. Even so, the count reaches the bound for every $`n`$.

**Two large groups of sites.** If the two numbers of sites are **both multiples of five and each is at least 240**, the mixed volume strictly overcounts. The numbers of sites may differ. This covers 240 and 240, for example, and 240 and 265. We have an inequality for this family, with the exact count still open.

Here are the first seven counts for three sites of one kind. An assignment matches the factors seen when all sites of the opposite kind are full to the individual sites. Each assignment gives the same number of solutions. The last column includes all assignments.

| Sites of the first kind | Solutions per assignment | Decoupled molecules for the same polynomial |
|---:|---:|---:|
| 1 | 1 | 6 |
| 2 | 6 | 72 |
| 3 | 54 | 1,944 |
| 4 | 1,128 | 162,432 |
| 5 | 34,200 | 24,624,000 |
| 6 | 1,315,440 | 5,682,700,800 |
| 7 | 79,737,840 | 2,411,272,281,600 |

## How one polynomial gives six molecules

Take one site for the first ligand and three for the second. Suppose the binding polynomial is

```math
 (1+2Y)(1+3Y)(1+5Y)+7X(1+11Y)(1+13Y)(1+17Y).
```

With the first site empty, the three site constants are 2, 3 and 5. Fix that order. With the first site full, its own factor is $`7X`$ and the three effective constants are 11, 13 and 17. Which site changed from 2 to which of these three numbers? The polynomial cannot tell us.

One matching gives interaction factors $`11/2,13/3,17/5`$. Swapping the first two effective constants gives $`13/2,11/3,17/5`$. These really are different molecules in the model. The site with original constant 2 can always be identified, and its interaction changed. Every matching works, and each fixes all three interactions. So there are $`3!=6`$ choices.

## Exact statements

For $`n`$ and $`m`$ sites let $`g_i,h_j`$ be the individual site constants and $`w_{ij}`$ the interaction factor when sites $`i,j`$ of opposite types are both occupied. A factor of 1 leaves the weight unchanged. All parameters are nonzero complex numbers. The polynomial is $`\sum_{a=0}^n\sum_{b=0}^m A_{ab}X^aY^b`$, where

```math
 A_{ab}=\sum_{\lvert I\rvert=a,\ \lvert J\rvert=b}
 \left(\prod_{i\in I}g_i\right)
 \left(\prod_{j\in J}h_j\right)
 \left(\prod_{i\in I,\,j\in J}w_{ij}\right).
```

An empty product is 1. Write $`N(n,m)`$ for the generic number of decoupled molecules up to the two site permutations. The two ligand types stay distinct even when $`n=m`$.

**What an assignment fixes.** The terms along the two axes tell us the two lists of site constants by factorization. Fix their orders once. The opposite edges, where all sites of one kind are occupied, give the two lists of effective constants. Matching both lists gives $`n!m!`$ assignments. Dividing effective by original constants fixes the product of the interactions in each row and each column of the array $`w`$.

This leaves $`(n-1)(m-1)`$ free entries and as many equations. Write $`M(n,m)`$ for their mixed volume, computed from the full sets of exponents after this reduction. The mixed volume of the original interaction equations with the axis orders fixed is $`n!m!\,M(n,m)`$ by [Section 7 of the first proof](proof.md#7-the-original-and-reduced-mixed-volumes).

**Theorem 1.** For every integer $`n\ge1`$,

```math
 N(n,3)=6n!\,M(n,3)
       =2n!\sum_{P,Q\in S_n}\lvert\det(I+P+Q)\rvert .
```

Here $`I`$ is the identity matrix. The sum runs over all ordered pairs of permutation matrices, including pairs with repetitions. Each assignment gives exactly $`M(n,3)`$ simple solutions. Exchanging the two ligands gives the same answer.

**Theorem 2.** For $`n=5L`$ and $`m=5H`$ with integers $`L,H\ge48`$, each assignment gives at most $`M(n,m)-1`$ solutions. They are all simple. Thus, also counting multiplicity,

```math
 N(n,m)\le n!m!\bigl(M(n,m)-1\bigr)<n!m!\,M(n,m).
```

## Why the two cases differ

**With three columns**, an equation for one occupied column pairs with an equation for the other two by exchanging occupied and empty sites. The [first proof](proof.md) varies the row products in a way that keeps the relative coefficients of these pairs fixed. Each term acquires a leading power. At least three terms must tie for the lead at every intermediate number of occupied rows, since one or two terms cannot cancel in both equations.

A lemma about three lists now forces the powers in all three columns to agree after sorting. Once the first column is fixed, two permutations describe the other columns. The determinant counts the choices left for each pair, with a factor of three removed because the total product is fixed. The same lemma rules out losing solutions at the boundary.

**With two large groups**, the [second proof](strict-loss.md) divides the rows and columns into five blocks each. It finds a way for many leading equations to cancel together. There is enough freedom left to meet the rest of the equations at a boundary point. Under a small change to independent coefficients, an extra solution appears arbitrarily far out in the interaction variables or their inverses. All the original simple solutions persist nearby. The upper bound must accommodate that extra solution too.

## Credit

Yue Ren, Johannes W. R. Martini and Jacinta Torres asked for the count in [Question 6.1](https://arxiv.org/pdf/1711.06865#page=15). They proved the counts for (1,3) and (2,3), computed (3,3) by Gröbner basis and conjectured 162,432 for (4,3). That is their explicit conjecture. They used equality with mixed volume as an assumption in a question about patterns. Our [earlier four-by-three page](../four-by-three-binding-sites/README.md) gives a separate computer-assisted proof of the conjectured count.

For (5,3) our answer matches the mixed volume in [Figure 8](https://arxiv.org/pdf/1711.06865#page=14). For (6,3) the figure gives 1,349,713,408, while the formula gives 5,682,700,800. We do not know the cause of the difference. [Prior work](PRIOR_WORK.md) gives details. The authors' theorem for two sites of one kind is correct, and [a short note](width-two.md) repairs two small steps in its printed proof.

## Limits

We do not know the exact count in the strict-loss family or the first size where the bound fails. **Even (4,4) is undecided here.** The argument does not decide whether adding sites preserves strict loss. It gives no count for a particular experimental polynomial and no result about real or positive solutions. See [open questions](CONJECTURES.md).

## Running the checks

Run `bash verify.sh` from this folder. It uses Python 3.10 or newer and the standard library. Set `PYTHON` to choose the interpreter. The checks run offline. The proofs do not depend on the computations.

| Program | What it checks |
|---|---|
| [check.py](checks/check.py) | The determinant sum through seven by grouping permutations by cycle type. |
| [independent.py](checks/independent.py) | The same sum through six by direct determinant expansion. |
| [lattice.py](audit/checks/lattice.py) | The factor of three and the counts through seven in the variables used in the proof. |
| [verify_boundary.py](checks/verify_boundary.py) | The partition of 62,001 interior equations at (250,250), maxima and rank bounds. |
| [referee_check.py](audit/referee_check.py) with [winners.py](audit/winners.py) | Maximizers and simultaneous independent choices at (250,250), (240,265), (240,240) and (255,240). |
| [cancellation.py](audit/cancellation.py) | The cancellations over a finite field at two points for each size pair, with a control. |

**Lean checks only the three-list lemma.** In [ThreeLists.lean](lean/ThreeLists.lean), given the attained subset maxima of three real lists, common endpoints and at least three distinct maximizing choices at every interior size, `Binding.three_lists` proves equality of the three maxima at every size. Subtraction gives the sorted entries on paper. Neither counting theorem, the mixed-volume arguments nor the computations are formalized.

For that step put `lean` on the path and set `FC` to a local project with a built Mathlib and its Lean toolchain already installed. We used Lean 4.33.1 with [formal-conjectures](https://github.com/google-deepmind/formal-conjectures). The script says when it skips the lemma.

The first referee's full set of tests is separate. Run `(cd audit && bash checks/rerun.sh)` with Python and a C++17 compiler (`g++`). It also solves small examples over finite fields, compares the certificates, computes mixed volumes at (3,3) and (4,3) and tests the list lemma by enumeration. The [report](audit/AUDIT-n-by-three.md) describes the samples.
