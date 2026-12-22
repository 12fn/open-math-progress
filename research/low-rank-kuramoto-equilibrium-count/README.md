# How many equilibria does a Kuramoto network with low-rank coupling have?

> **Checking status (22 December 2026):** the counting formula is proved on paper for every size and rank, in two ways. The two values that differ from a published table also have exact lower bounds that a computer checks in integers, and the formula was compared with separate computations for up to ten oscillators. This was written by an AI agent (OpenAI GPT-6.3 Astra, via Codex), then attacked by a separate AI referee from another vendor (Anthropic Claude), which found no mathematical error and asked for corrections to credit and wording, all applied. Re-checked on our other machine by a separate AI session (also Anthropic Claude): sound. It derived both proofs again, and its own path tracking found exactly 2060 and 11862 certified solutions in the two cases that differ from the table. It had no network access, so it did not compare the published table. **No human expert has reviewed it.**

**The Kuramoto model describes oscillators that pull on each other, such as the generators of a power grid. We give an exact formula for its number of equilibria, over the complex numbers, when the table of coupling strengths has a given rank and is otherwise typical.** Coss, Hauenstein, Hong and Molzahn proved the case of rank one, computed the counts for ranks up to five and up to ten oscillators, and asked what happens in general. The formula agrees with 43 of their 45 computed numbers and is larger by 4 and by 2 in the other two.

**Links:** [first proof](proof.md) · [second proof](intersection.md) · [exact lower bounds](CERTIFICATES.md) · [prior work and credit](PRIOR_WORK.md) · [patterns and open questions](CONJECTURES.md) · [referee report](audit-opus/AUDIT.md)

## In plain words

**Oscillators.** Picture $`n`$ hands on $`n`$ clocks. Each hand has its own natural speed. Each pair of hands also pulls on each other, with a strength that depends on the pair and on the angle between them. This is the *Kuramoto model*. It is used for flashing fireflies, for chemical and electrical rhythms, and for power grids.

**Equilibrium.** An *equilibrium* is an arrangement of the hands in which every pull exactly balances the differences in natural speed. All hands then turn together and the angles between them stay fixed. Turning all hands by the same angle gives the same equilibrium, so we count it once.

**Why power grids care.** In a simple model of a power grid without losses, the generators and loads take the place of the hands, and the equilibria are the possible steady states. With fixed voltages the equations are the same. Engineers would like to know all of them, because the unwanted ones help to show how large a disturbance the grid can survive. A program that searches for all solutions needs to know how many there are, or it cannot tell when it is finished.

**Low rank.** The pulling strengths form a table with one row and one column per oscillator. In the simplest case every oscillator has one number, its strength, and the pull between two of them is the product of their numbers. That table has *rank one*. For rank $`r`$ every oscillator has $`r`$ numbers. The pull between two is found by multiplying matching numbers and adding the $`r`$ products, some of them with a minus sign. If $`r`$ is as large as $`n`$, any symmetric table is possible. So the rank measures how simple the table is.

**What is counted.** The balance equations can be written as polynomial equations. Such equations have a fixed number of solutions for typical data if complex numbers are allowed. We count these. The arrangements with real angles are among them, so for typical data the count is an upper limit for the real ones. It does not say how many are real.

## Two small examples

**Two oscillators.** Write $`u`$ for the complex number that encodes the angle between the hands. The balance equation becomes $`u-1/u=c`$ with a number $`c`$ given by the data, or $`u^2-cu-1=0`$. It has two solutions. When the natural speeds differ only a little, both are real arrangements: hands almost together, and hands almost opposite.

**Four oscillators.** Split the oscillators into a first and a second group, neither of them empty. There are 4 ways with sizes 1 and 3, there are 6 with sizes 2 and 2, and 4 with sizes 3 and 1. The proof shows that every such split accounts for a fixed number of equilibria.

| Sizes of the two groups | Splits | Equilibria per split, rank 1 | Equilibria per split, rank 2 or more |
|---|---:|---:|---:|
| 1 and 3 | 4 | 1 | 1 |
| 2 and 2 | 6 | 1 | 2 |
| 3 and 1 | 4 | 1 | 1 |
| **All equilibria** | | **14** | **20** |

## Exact statement

For angles $`\theta_1,\ldots,\theta_n`$, natural frequencies $`\omega_i`$ with sum zero and a symmetric matrix $`K=(K_{ij})`$, the equilibrium equations are

```math
\omega_i=\frac1n\sum_{j=1}^n K_{ij}\sin(\theta_i-\theta_j),\qquad i=1,\ldots,n.
```

With $`z_i=e^{\mathrm i\theta_i}`$ they become polynomial equations in $`z_i`$ and $`1/z_i`$. A *complex equilibrium* is a solution with nonzero complex $`z_i`$, where solutions that differ by a common factor count as one.

**Theorem.** Let $`n\ge2`$ and $`r\ge1`$. For generic symmetric $`K`$ of rank at most $`r`$ and generic frequencies with sum zero, the number of complex equilibria is

```math
C(n,r)=\sum_{p=1}^{n-1}\binom np\sum_{j=0}^{r-1}\binom{p-1}{j}\binom{n-p-1}{j},
```

and every equilibrium is a simple solution.

*Generic* means for all data outside the zero set of some polynomial that does not vanish identically on the allowed data. Generic real data are included. The rank is that of the full symmetric matrix, diagonal included. Coss et al. (§4.2) do not discuss the diagonal, but this is the convention of their rank-one model $`kk^t`$. The diagonal does not enter the equations, because $`\sin 0=0`$. The count is therefore the same if one starts from generic off-diagonal entries that can be completed to a matrix of rank at most $`r`$ (§5 of [proof.md](proof.md)). For $`r=0`$ there is no coupling and the count is zero.

| $`n`$ | rank 1 | rank 2 | rank 3 | no condition on the rank |
|---:|---:|---:|---:|---:|
| 2 | 2 | 2 | 2 | 2 |
| 4 | 14 | 20 | 20 | 20 |
| 6 | 62 | 232 | 252 | 252 |
| 8 | 254 | **2060** | 3362 | 3432 |
| 9 | 510 | 5646 | **11862** | 12870 |

These values are computed from the formula. The two in bold are the ones that differ from the published table.

## Consequences

Write $`B(n)=\binom{2n-2}{n-1}`$. This is the bound of Baillieul and Byrnes (1982). The case $`C(n,1)=2^n-2`$ is [Corollary 4.4](https://arxiv.org/pdf/1705.06568v2#page=19) of Coss et al. We also prove two patterns that Coss et al. observed in their computed table: the count equals $`B(n)`$ for $`n\le 2r+1`$, and it first drops, by $`\binom{2r+2}{r+1}`$, at $`n=2r+2`$. Going from rank $`r`$ to $`r+1`$ strictly raises the count for every $`n\ge2r+2`$. The first three losses are

| $`n`$ | $`B(n)-C(n,r)`$ |
|---|---|
| $`2r+2`$ | $`\binom{2r+2}{r+1}`$ |
| $`2r+3`$ | $`2(r+1)\binom{2r+3}{r+1}`$ |
| $`2r+4`$ | $`2\binom{r+2}{2}\binom{2r+4}{r+1}+((r+1)^2+1)\binom{2r+4}{r+2}`$ |

For a fixed $`r\ge1`$ and large $`n`$ the count grows like

```math
C(n,r)\sim\frac{2^n\,n^{2r-2}}{4^{r-1}((r-1)!)^2}.
```

## Why it works

* **[First proof](proof.md).** Make the frequencies larger and larger. Every equilibrium then approaches a limit that belongs to a split of the oscillators into two groups. For a split of sizes $`p,q`$ the limits correspond to the bounded regions cut out by certain hyperplanes. There are exactly $`\sum_{j<r}\binom{p-1}{j}\binom{q-1}{j}`$ of them, and each gives one equilibrium. The main point is that low rank lets no solution escape elsewhere.
* **[Second proof](intersection.md).** Start from the bound $`B(n)`$ and count the solutions that are lost at infinity. For each split into groups of sizes $`p,q`$ the loss is $`\sum_{j\ge r}\binom{p-1}{j}\binom{q-1}{j}`$. Beyond $`n=2r+2`$ this can be more than one. For $`n=2r+3`$ it is $`r+1`$.

## The two table entries

The formula agrees with 43 of the 45 numerically computed entries in [Table 2](https://arxiv.org/pdf/1705.06568v2#page=20) of Coss et al. For the other two it gives slightly larger values. The differences are 4 in 2060 and 2 in 11862, and they do not affect any theorem or stated pattern in that paper. The other 43 entries are all confirmed. The lower bounds below come from explicit integer witnesses and §§1–3 of [proof.md](proof.md). They do not use the counting formula.

| $`(n,r)`$ | Table 2 | Exact lower bound | Proved count |
|---|---:|---:|---:|
| (8, 2) | 2056 | 2060 | 2060 |
| (9, 3) | 11860 | 11862 | 11862 |

The authors obtained the table by numerical computation, with the program Bertini. We do not know why the two values differ. We read the table in the arXiv version. We did not read the journal's typeset Table 2.

## How it was checked

* **Exact lower bounds.** The two witness files list 1030 and 5931 regions, and each region gives two equilibria. `verify.py` checks them in integers. The referee wrote a second checker.
* **All regions for small sizes.** `all_chambers.py` lists the regions for $`2\le n\le10`$ and $`1\le r\le5`$ and compares the number for every split with the formula.
* **The equations themselves.** `check_equations.py` solves random systems over a finite field, exactly, for twelve pairs $`(n,r)`$ with $`n\le6`$. It uses neither proof.
* **The referee's own solvers** covered all 45 pairs with $`2\le n\le10`$ and $`1\le r\le5`$, and every count equals $`C(n,r)`$. The methods were Groebner bases over a finite field and numerical path tracking with interval certificates for the solutions found. The value 2060 at (8, 2) was confirmed by both methods. The value 11862 at (9, 3) was confirmed by path tracking with certified solutions and by the integer witnesses. It has no Groebner confirmation, because that run came close to its memory limit and was stopped by hand.

These computations support the formula for small sizes. For all sizes it rests on the paper proofs. They have not been checked in a proof assistant such as Lean. `check_equations.py` and `mutation_test.py` were added with Anthropic Claude after the referee report, so the report does not cover them.

## Credit

* **The question, the case $`r=1`$ and the numerical table** are due to Owen Coss, Jonathan D. Hauenstein, Hoon Hong and Daniel K. Molzahn, [*Locating and counting equilibria of the Kuramoto model with rank-one coupling*](https://doi.org/10.1137/17M1128198), *SIAM Journal on Applied Algebra and Geometry* 2(1), 45–71 (2018), [arXiv:1705.06568](https://arxiv.org/abs/1705.06568). They also observed where the count first drops and by how much.
* **The bound** $`\binom{2n-2}{n-1}`$ and its setting go back to [Baillieul and Byrnes](https://doi.org/10.1109/TCS.1982.1085093) (1982).
* **Large frequencies.** Sending the frequencies to infinity and reading off solutions from directed subnetworks was done earlier by [T. Chen](https://arxiv.org/abs/1903.04492) (2019) for generic coefficients.
* **The count without a rank condition**, for every network, was proved by [Chen, Korchevskaia and Lindberg](https://arxiv.org/abs/2210.00784) (Theorem 3.5). They also describe which special couplings have fewer solutions (Theorem 4.17). Applied to low rank, their criterion already shows that the first drop is at $`n=2r+2`$.
* **The count for one split** follows from a published theorem on maximum likelihood by [Clarke, Hoşten, Kushnerchuk and Oldekop](https://arxiv.org/abs/2312.10010) (2024). The regions and critical points behind it go back to Zaslavsky (1975), Varchenko (1995) and Orlik and Terao (1995).
* **The loss for one split** has occurred before as a loss of degree when a Segre variety is projected, in work of [Aluffi](https://arxiv.org/abs/1408.1702) (2015).
* **What we add** is the step from single splits to the whole network. We prove that low-rank coupling lets no solution escape, so that the splits add up to the formula. We also determine the loss at each piece of the boundary where several pieces meet, and give exact lower bounds for the two table entries.

We found no earlier formula for general rank. The search was limited, and we do not claim to be first. [PRIOR_WORK.md](PRIOR_WORK.md) says what was searched and gives the full references.

## How far it goes

* The count is over the complex numbers. How many equilibria can be real is a different question, and we do not address it.
* It holds for generic data. Special data can have fewer solutions, or infinitely many.
* Every pair of oscillators is coupled. Real power grids are sparse: most pairs have no direct line. If some couplings are set to zero, the matrix is no longer a generic one of its rank, and the formula need not apply.

## Running the checks

From this folder, run `bash verify.sh`. It works offline, needs Python 3.10 or later with the standard library only, and takes about three minutes. It ends with `ALL CHECKS PASSED` or stops at the first failure.

| Command | What it checks |
|---|---|
| `python3 verify.py` | The integer witnesses for (8, 2) and (9, 3). |
| `python3 count.py` | The formula against Table 2 through its SHA-256, the losses against the second proof for $`n\le40`$, and the first three losses for $`r\le100`$. |
| `python3 count.py 9 3` | Prints one count. |
| `python3 audit-opus/witness_check.py` | The referee's own check of the witnesses and of the formulas above. |
| `python3 mutation_test.py` | That sixteen damaged witness files and 45 changed tables are rejected. |
| `python3 generate.py DIR` | Writes the witness files again, into the folder `DIR`. |
| `python3 all_chambers.py` | All regions for $`2\le n\le10`$ and $`1\le r\le5`$. |
| `python3 check_equations.py` | The number of solutions of random systems, straight from the equations. |
| `bash verify.sh` | All of the above except the single count. It also compares the new witness files with the published ones. |

We do not copy Table 2, although our computed values contain 43 of its entries. The SHA-256 of its entries, written as nine lines "n c1 c2 c3 c4 c5", is

`8ccc4da2629c5657cea2eec0ff5b271b34f1a6484e708eee9785206235e2a90f`

Three of the referee's programs are not part of `verify.sh`. `gb_count.py` and `arrangement.py` need [msolve](https://github.com/algebraic-solving/msolve), and `hc_count.jl` needs Julia with [HomotopyContinuation.jl](https://www.juliahomotopycontinuation.org/).
