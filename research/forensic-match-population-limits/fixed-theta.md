# Low mutation rates: the effect of monogamy disappears in large populations

> **Checking status (22 December 2026): AI-generated, read by one AI referee, no human review.** Proof, code and text were produced by an AI agent (OpenAI GPT-6.3 Astra) and refereed by another AI agent (Anthropic Claude Opus). No human expert has checked them. The referee found no mathematical error and asked for corrections to wording and credit, applied since ([report](audit-opus/ALL-RATES-AUDIT.md)). The referee has not read the corrected text.

**If the population grows while $`\theta=4Nu`$ stays fixed, monogamy makes no difference in the limit.** This is the usual scale of population genetics. For each fixed number $`L`$ of unlinked loci, with $`u=\theta/(4N)`$ and $`N\to\infty`$,

```math
F_h=1+O_{L,\theta}(1/N),\qquad F_g=1+O_{L,\theta}(1/N).
```

Here $`F_h`$ and $`F_g`$ are the ratios of the match probability under monogamy to the one under random mating, for haplotypes and for genotypes. That the ratio tends to one at this scale is what one would expect from Song and Slatkin's discussion and tables, which show the product rule working well at low mutation rates. What is added here is a proof, with an explicit error bound.

**The bound is an asymptotic statement and is not usable at forensic population sizes.** At $`\theta=4`$ and $`L=2`$ its conditions first hold near $`N=3.9\times10^3`$ for haplotypes and $`N=6\times10^{10}`$ for genotypes, while exact computation gives $`N(F-1)\approx2.67`$ for both.

**What was known before.**

* For $`L=1`$ both ratios are exactly 1. This is stated by Song and Slatkin at the [opening of their §5](https://pmc.ncbi.nlm.nih.gov/articles/PMC2268388/#S25).
* For haplotypes the limit itself, without a rate, follows by combining earlier work. This is our inference, and we did not find it written down. For random mating, [slide 27 of Song's 2009 talk](https://archive.dimacs.rutgers.edu/Workshops/HumanPopulation/Slides/Song.pdf#page=73) states that the match probability tends to $`(1+\theta)^{-L}`$. [Bhaskar and Song (2009), §8.2](https://pmc.ncbi.nlm.nih.gov/articles/PMC2687981/#SEC8.2) prove the limit for one locus and check several loci numerically. For monogamy, [slide 31](https://archive.dimacs.rutgers.edu/Workshops/HumanPopulation/Slides/Song.pdf#page=86) identifies the model with a population of diploids that each have two parents. For such populations [Diamantidis, Fan, Birkner and Wakeley (2024)](https://doi.org/10.1093/genetics/iyae030), Theorem 1 with Remarks 2 and A1, give the limit law of the time to a common ancestor of two gene copies when the pedigree is known. This leads to the same limit $`(1+\theta)^{-L}`$.
* Once the limit is known, a rate of $`1/N`$ for haplotypes is implicit, because for fixed $`L`$ the ratio is a rational function of $`N`$.
* We found neither the rate stated for $`L\ge2`$ nor any version for genotypes. A genotype match involves four gametes, and the argument with two gene copies does not reach it.

The proof below is self-contained. It compares the true family history of the loci with independent histories. It does not use the haplotype bound at all rates or its certificate. The tests are in [checks/all-rates/test_scaling.py](checks/all-rates/test_scaling.py), and [Scaling.lean](lean/all-rates/Scaling.lean) checks parts of the arithmetic ([scope](lean/faithfulness.md)).

## Statement

**Theorem.** Fix the number $`L\ge1`$ of unlinked loci and $`\theta=4Nu>0`$. For both haplotypes and unordered diploid genotypes in [Song and Slatkin's model](https://pmc.ncbi.nlm.nih.gov/articles/PMC2268388/),

```math
\lim_{N\to\infty,\ u=\theta/(4N)} F=1 .
```

Here is a quantitative bound. Put $`m=2`$ for haplotypes and $`m=4`$ for genotypes, $`D=2N\ge m`$, $`q=1-u`$, $`c=1/D`$ and

```math
\epsilon=\frac{8}{D}\binom m2\binom L2\big[m+m^2(m-1)\big],
\qquad B=\frac{1}{1+D(q^{-m}-1)}.
```

For any $`0<u<1`$, write $`p`$ for the common one-locus match probability. Then

```math
p\ge B^{m-1},\qquad |P_X(L)-p^L|\le\epsilon\quad(X=M,U).
\qquad\text{(1)}
```

When $`D\ge m\theta`$ and $`\epsilon\le(1+m\theta)^{-(m-1)L}/2`$, we have

```math
|F-1|\le 4(1+m\theta)^{(m-1)L}\epsilon.\qquad\text{(2)}
```

In particular the error is $`O_{m,L,\theta}(1/N)`$. The constants are very large: at $`\theta=4`$ and $`L=2`$ the conditions for (2) first hold near $`N=3.9\times10^3`$ for haplotypes and $`N=6\times10^{10}`$ for genotypes. This estimate only concerns the stated scale and makes no prediction of practical effects.

## Genealogies and the coupling

The parental sampling rules are those of [all-rates.md, Section 1](all-rates.md). Start each locus with the same $`m`$ distinct sampled labels. Trace its ancestral partition of the $`m`$ samples backward ignoring mutations until it has one block. One label represents each current block. Each block chooses its parent label, and blocks with identical choices merge. Once a locus has one block, set it aside. At a single locus, conditional on the past and even on the current M pairing, parent labels of different blocks are independent uniform in $`[D]`$. This gives the same one-locus law for both schemes.

Given the trees, add independent mutations along their branches, with one opportunity per block of each locus in each step before its merger into the parent generation. Each mutation gives a fresh type. Allele equalities at that locus are completely determined by its tree and these mutations, since any changes above the common ancestor affect all samples together. For genotypes compare the two unordered multisets of two alleles at each locus, allowing the pairing to change across loci.

Couple the actual ancestry to $`L`$ independent copies of the one-locus process. We keep their **within-locus partitions of the sample** equal until a declared failure. Their numerical ancestor labels may differ. At time $`t`$ let $`A_i`$ be the set of actual block labels at locus $`i`$ if active (at least two blocks), or the empty set otherwise. A locus is shared at this step if its set intersects another active set.

* For an unshared active locus, give the independent experiment the same parent draws as the actual one for corresponding blocks.
* For every shared locus, use fresh independent uniform parent labels in the independent experiment.
* Declare failure if any shared locus has a merger in either experiment. After failure complete both processes with their own transitions.

Conditional on the joint past the independent experiment has the required product law. Indeed, for the unshared loci all current labels are distinct across all their blocks, so their parent draws are independent uniform, also conditional on the current M pairing. The fresh choices for shared loci are independent of these. The actual process is generated without modification. With no failure, unshared loci merge identically and all shared loci retain their partitions. Thus we can use the same mutations on corresponding trees on success. The difference in match probabilities is at most the failure probability.

## Total overlap

Let $`a`$ be the number of active loci, $`k_i=|A_i|`$, and put

```math
T=\sum_{i:k_i>0}(k_i-1),\qquad H=\sum_{i<j}|A_i\cap A_j| .
```

At most $`2H`$ loci are shared. Each has probability at most $`\binom m2 c`$ of a merger in either specified process, by the union bound over pairs of blocks. Thus conditional failure at this step given the past and success so far has probability at most $`4\binom m2 c H`$.

Write primes for the next step of actual ancestry and condition on its history. Each active locus has a designated pair of blocks which merge with probability $`c`$. Hence $`\mathbb E T'\le T-ca`$. This alone gives almost sure termination, since summing the expected drops bounds $`\sum_t\mathbb E a_t`$ by $`T_0/c`$.

For different loci and distinct current labels the probability of drawing the same parent is $`c`$. For the same current label it is $`1/2`$ under M and $`(1+c)/2`$ under U, by conditioning on whether the two bits agree. Count equal parent draws across loci with multiplicity, which only overcounts next-step intersections. Thus

```math
\mathbb E H'\le H/2+c\sum_{i<j} k_i k_j
\le H/2 + c m^2 (L-1)a/2 .
```

It follows that $`V=2H+m^2(L-1)T`$ satisfies $`\mathbb E V'\le V-H`$. Sum the unconditional expectations over any finite horizon and use $`V\ge0`$. Passing to the limit,

```math
\sum_{t\ge0}\mathbb E H_t\le V_0=
2\binom L2 [m+m^2(m-1)].
```

The actual ancestry continues after a coupling failure, so this unconditional sum bounds the corresponding sum restricted to success so far. Summing the one-step failure bounds proves the second inequality of (1).

## Lower bound and ratio

At one locus let $`\tau`$ be the number of generations to a common ancestor. Given the tree, no mutation anywhere up to that ancestor has probability at least $`q^{m\tau}`$ and suffices for either match. From any state with at least two blocks, the waiting time until the next decrease in block count is stochastically bounded above by a geometric variable on $`\{1,2,\ldots\}`$ with success probability $`c`$, since the conditional chance of a decrease is at least $`c`$. Its generating function at $`q^m`$ is $`cq^m/[1-(1-c)q^m]=B`$. Thus the expected discount through the next decrease is at least $`B`$. Induction on the number $`k`$ of blocks gives an expected discount to termination of at least $`B^{k-1}`$, conditioning on the time and state of the next decrease and using $`0<B<1`$. This proves the first inequality of (1).

For $`u=\theta/(2D)`$ and $`D\ge m\theta`$, Bernoulli's inequality gives $`q^m\ge1-m\theta/(2D)\ge1/2`$. Hence $`D(q^{-m}-1)\le m\theta`$. Now $`P_U(L)\ge (1+m\theta)^{-(m-1)L}-\epsilon`$ and $`|P_M(L)-P_U(L)|\le2\epsilon`$. Division gives (2). For fixed $`L,\theta`$ its two conditions eventually hold.

