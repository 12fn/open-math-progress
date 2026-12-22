# Open questions

The two limiting equalities are settled on the [main page](README.md). Of the two inequalities in the same conjectures of [Song and Slatkin, §5.6](https://people.eecs.berkeley.edu/~yss/Pub/matchProb-TPB.pdf#page=32), the one for haplotypes is now proved, and the one for genotypes is proved for two loci only. Notation is as in [two-loci.md](two-loci.md): $`F`$ is the ratio $`R^M/R^U`$, for a population of $`N`$ diploids and mutation probability $`u`$.

**1. Haplotypes: settled.** Is $`F\le2^{L-1}`$ for every $`N`$ and every $`0<u<1`$? This is the inequality of the paper's Conjecture 1. **Yes**, with strict inequality, for every $`L\ge2`$ and every $`N\ge1`$ ([all-rates.md](all-rates.md)). The proof is AI-generated and computer-assisted, and one AI referee has read it.

**2. Genotypes at three or more loci: open.** Is $`F\le2^{2L-2}`$ for every $`N\ge2`$ and every $`0<u<1`$? This is the inequality of the paper's Conjecture 2.

* True for $`L=2`$, with strict inequality, for every $`N\ge2`$ ([genotypes-two-loci.md](genotypes-two-loci.md), part A).
* For $`L\ge3`$ nothing is proved here at a given $`N`$ and $`u`$.

The proof for haplotypes does not carry over directly. It uses that a haplotype match is an $`L`$th power once the family history is fixed. A genotype match is an $`L`$th power too, but of a quantity that depends on four gametes at once.

**What is known in general.** For fixed $`L`$ the limits of $`F`$ as $`u\uparrow1`$ lie strictly below both bounds. $`F`$ tends to the bounds as $`N\to\infty`$ at fixed $`u`$, and to 1 as $`N\to\infty`$ at fixed $`4Nu`$ ([fixed-theta.md](fixed-theta.md)). None of this settles question 2 at a given $`N`$, because $`F`$ is not always largest as $`u\uparrow1`$. For haplotypes with $`L=3`$ and $`N=2`$ it is about $`1.1109`$ at $`u=0.5`$, and its limit is $`32/29\approx1.1034`$.

**3. Growth with the population: partly settled.** At fixed $`u`$ and $`L\ge2`$, does $`F`$ always increase with $`N`$?

* Yes for haplotypes at two loci ([two-loci.md](two-loci.md)), and at three and four loci ([genotypes-two-loci.md](genotypes-two-loci.md), part B).
* Yes for genotypes at two loci ([genotypes-two-loci.md](genotypes-two-loci.md), part A).
* Yes for every $`L\ge2`$ in the limit $`u\uparrow1`$.
* Open for haplotypes at five or more loci and for genotypes at three or more loci.

Since $`F`$ tends to the conjectured bounds, a yes for genotypes would answer question 2, with strict inequality.

**4. A proof of the 2009 proposition.** Yun S. Song stated the haplotype limit $`2^{L-1}+O(1/N)`$ on [slide 34 of a talk in 2009](https://archive.dimacs.rutgers.edu/Workshops/HumanPopulation/Slides/Song.pdf#page=90). We do not know whether a proof was ever written down.

**5. The size of the effect at low mutation rates.** At two loci and fixed $`\theta=4Nu`$, does $`N(F-1)`$ tend to $`\theta^2/6`$? Computed values suggest it for haplotypes and for genotypes. We have only the bound $`F=1+O(1/N)`$ of [fixed-theta.md](fixed-theta.md).

**6. Intermediate levels of monogamy.** Song and Slatkin suggest that the same bounds hold when only some couples are monogamous. We have not looked at this.
