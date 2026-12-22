# Genotypes at two loci, and growth with the population for three and four loci

> **Checking status (22 December 2026): AI-generated, computer-assisted, no human review.** Found and written by an AI referee (Anthropic Claude Opus) while it checked [all-rates.md](all-rates.md). One further AI session (also Anthropic Claude) then tried to refute it. That session wrote its own programs from the description of the mating model, without the referee's list of states or its formula for a match, and got the same results. This page describes the second session's version. Nothing on this page is in Lean, and the whole proof rests on long computations with integer polynomials.

Write $`F`$ for the match probability under perfect monogamy divided by the one under random mating, for $`N`$ diploids and mutation probability $`u`$ at each locus. The other terms are explained on the [main page](README.md).

**A. Genotypes at two loci.** For every $`N\ge2`$ and every $`0<u<1`$ we have $`F<4`$, and at fixed $`u`$ the ratio $`F`$ increases strictly with $`N`$.

This settles the inequality in Conjecture 2 of [Song and Slatkin (2007), §5.6](https://pmc.ncbi.nlm.nih.gov/articles/PMC2268388/#S31), for two loci. The bound is strict. It cannot be improved, since $`F\to4`$ as $`N\to\infty`$ at each fixed $`u`$.

**B. Haplotypes at three and four loci.** For every $`N\ge1`$ and every $`0<u<1`$, at fixed $`u`$ the ratio $`F`$ increases strictly with $`N`$. It stays below 4 for three loci and below 8 for four loci.

The two bounds in B are special cases of [all-rates.md](all-rates.md). The computation proves them again without the certificate used there. The growth with $`N`$ is new here.

**Credit.** The constants, the model and the pairing of copies for genotypes are Song and Slatkin's. Their Table 5 already gives a genotype ratio of 3.98 at $`N=10\,000`$ and $`u=0.1`$, and their Fig. 17 plots the ratio for $`N=10\,000`$ and $`100\,000`$. For three and four loci their Table 4 has haplotype ratios of 3.992 and 7.977 at $`u=0.1`$. We found no earlier proof of A or B, but the search was not complete, see [PRIOR_WORK.md](PRIOR_WORK.md).

**What is not shown.** The genotype inequality for three or more loci, the growth with $`N`$ for genotypes at three or more loci, and the growth with $`N`$ for haplotypes at five or more loci. See [CONJECTURES.md](CONJECTURES.md).

## Step 1: linear equations for the match probability

Follow the sampled copies back in time. For haplotypes there are two sampled gametes. For genotypes there are four: two make up the first person and two the second.

**Charges.** At each locus, give each copy from the first person the charge $`+1`$ and each copy from the second person the charge $`-1`$. When two ancestral lines at a locus meet in the same parental copy, they become one line and their charges are added.

Once all lines have either met or mutated, the sampled copies fall into classes of identical alleles. The two people agree at a locus, as unordered pairs, exactly when each allele occurs equally often on both sides. That means every class has total charge 0. Two rules follow.

* A line with charge 0 can be dropped. Whatever happens to it later, its class stays balanced.
* If a line with a charge other than 0 mutates, its class is closed and unbalanced. There is no match.

So a match has probability $`q=1-u`$ per generation for each line that still counts, times the chance of a match from the state one generation back. A *state* records which gametes carry which charges. Exchanging the two sides at a single locus, or exchanging loci, does not change the probability of a match. States that differ only in this way are treated as one.

This gives a finite system of linear equations for each mating pattern. The number of unknowns is

| | haplotypes, L=2 | haplotypes, L=3 | haplotypes, L=4 | genotypes, L=2 |
|---|---|---|---|---|
| states | 4 | 12 | 35 | 59 |

The referee's system for genotypes has 50 states. It uses the inclusion–exclusion of the 2007 paper (§5.2) over the ways to pair the copies. The charges avoid that step.

**The transition weights.** Put $`D=2N`$. Suppose a state has $`n`$ gametes. Under monogamy each gamete draws one of the $`N`$ couples, and the chance that the draws follow a given pattern with $`k`$ different couples is $`N(N-1)\cdots(N-k+1)/N^n`$. Under random mating each gamete draws one or two parental gametes, depending on whether its lines go to one slot or two. If $`d`$ draws are used in all, a given pattern with $`k`$ different labels has chance $`D(D-1)\cdots(D-k+1)/D^d`$. Each line goes to either parental slot with probability $`\frac12`$.

## Step 2: solve for all populations and all rates at once

The equations are solved with $`q`$ and $`D`$ as symbols. This gives

```math
F=\frac{A(q,D)}{B(q,D)}
```

with integer polynomials $`A`$ and $`B`$ without a common factor. For haplotypes only even powers of $`q`$ occur, and we use $`q^2`$ in place of $`q`$.

## Step 3: look at the signs

Let $`D_0`$ be the smallest possible $`D`$: 4 for genotypes and 2 for haplotypes. Let $`\beta`$ be the claimed bound. Substitute

```math
q=\frac1{1+s},\qquad D=D_0+x,
```

(with $`q^2`$ in place of $`q`$ for haplotypes) and multiply by a power of $`1+s`$. The region $`0<u<1`$, $`D\ge D_0`$ becomes exactly $`s>0`$, $`x\ge0`$. The results are integer polynomials in $`s`$ and $`x`$. The program computes every coefficient.

| Case | Polynomial | Nonzero coefficients | Signs |
|---|---|---:|---|
| genotypes, L=2, bound 4 | B | 73,756 | all the same |
| | 4B − A | 73,421 | all the same as B |
| | numerator of the derivative of F in D | 291,740 | all positive |
| haplotypes, L=3, bound 4 | B | 3,469 | all the same |
| | 4B − A | 3,415 | all the same as B |
| | numerator of the derivative of F in D | 13,203 | all positive |
| haplotypes, L=4, bound 8 | B | 55,394 | all the same |
| | 8B − A | 55,159 | all the same as B |
| | numerator of the derivative of F in D | 218,798 | all positive |

The numerator of the derivative is $`B\,\partial A/\partial D-A\,\partial B/\partial D`$, over the denominator $`B^2`$.

**Why this proves the claims.** A polynomial whose coefficients all have one sign cannot vanish for $`s>0`$ and $`x>0`$. Each polynomial in the table also has terms without $`x`$, so it does not vanish at $`x=0`$ either. Hence $`B\ne0`$ on the whole region, $`\beta-F=(\beta B-A)/B>0`$, and $`F`$ increases with $`D`$. The limit can be read off too: $`A`$ and $`B`$ have the same degree in $`D`$, and the leading coefficient of $`A`$ is $`\beta`$ times that of $`B`$, which does not vanish for $`0<q<1`$. So $`F\to\beta`$ as $`N\to\infty`$.

**Small populations need a separate remark.** The symbolic equations contain states with up to eight gametes. If $`N=2`$ or $`3`$ there are only four or six. At $`D=2N`$ the weight of every step from a possible state to an impossible one is zero, because one factor of the falling product vanishes. So the possible states form a closed system of their own. Its solution is the true match probability. The full symbolic system can be solved near $`q=0`$, where it is close to the identity, and agrees there with the true one. Both sides are rational functions of $`q`$. They therefore agree wherever $`B\ne0`$, which is the whole region.

## What was checked, and how

The second session's programs are in [checks/exact-ratio/](checks/exact-ratio/).

* **Against a population followed forward in time.** `forward_chain.py` uses no ancestry at all. It follows all $`2N`$ gametes of a small population with their alleles, with every parental draw, every inheritance bit and every mutation, and computes the equilibrium exactly. The match probabilities equal those of Step 1 as exact fractions: genotypes at two loci with $`N=2`$, haplotypes at two loci with $`N=2`$, and at three and four loci with $`N=1`$, under both mating patterns at three mutation rates each.
* **Against a list of all parental draws.** `literal_rows.py` lists every draw of labelled parents at $`N=3`$. All 56 genotype equations that can occur there agree, for each mating pattern, and so do all 12 for haplotypes at three loci.
* **Against separate exact solutions.** The symbolic $`F`$ equals a separate solution in exact fractions at 18 points per case. They include the smallest populations and mutation probabilities within a millionth of 0 and of 1.
* **Against the limit for high mutation rates.** As $`u\uparrow1`$ the symbolic $`F`$ gives the exact formulas of the [main page](README.md) at 60 values of $`D`$ per case.
* **Against the referee.** The two sessions used different variables and different states. The numbers of terms of $`F`$ and of coefficients in the table agree.
* **Against the 2007 paper.** For genotypes at two loci with $`N=10\,000`$ the equations reproduce the paper's Table 5 up to rounding, except at $`u=0.01`$, where the paper prints 2.840 and both sessions get $`2.8297`$. We did not find the reason. It affects nothing here.

The referee's own programs and output are in [audit-opus/all-rates/](audit-opus/all-rates/).

## An observation without a proof

At two loci and fixed $`\theta=4Nu`$, the referee's numbers suggest that $`N(F-1)`$ tends to about $`\theta^2/6`$ for haplotypes and for genotypes alike: 0.1667, 2.6667 and 266.67 at $`\theta=1`$, 4 and 40. This would mean that the rate $`1/N`$ in [fixed-theta.md](fixed-theta.md) is the true one. We have no proof.

## Running it

The symbolic step needs the package [python-flint](https://pypi.org/project/python-flint/) (we used 0.9.0).

| Command, from `checks/exact-ratio/` | What it does |
|---|---|
| `python3 grid.py` | 182 exact values of the ratio, standard library only. A sample, not a proof. About one minute. |
| `python3 signs.py 2 2` | part A in full, about two minutes |
| `python3 signs.py 3 1` | part B for three loci, a few seconds |
| `python3 signs.py 4 1` | part B for four loci, about ten minutes on a busy machine |
| `python3 forward_chain.py` | the comparison with a population followed forward in time, about one and a half minutes, also needs numpy |
| `python3 literal_rows.py` | the comparison with a list of all parental draws at N = 3, standard library only, some minutes |

The output of each run is in the `.log` files there.
