# Open questions

The two limiting equalities are settled on the [main page](README.md). The inequalities in the same two conjectures of [Song and Slatkin, §5.6](https://people.eecs.berkeley.edu/~yss/Pub/matchProb-TPB.pdf#page=32), are not settled in general. Notation is as in [two-loci.md](two-loci.md): $`F`$ is the ratio $`R^M/R^U`$, for a population of $`N`$ diploids and mutation probability $`u`$.

**1. Haplotypes at three or more loci.** Is $`F\le2^{L-1}`$ for every $`N`$ and every $`0<u<1`$? This is the inequality of the paper's Conjecture 1.

* True for $`L=2`$, with strict inequality ([two-loci.md](two-loci.md), part A).
* True for $`L=3`$ when $`N\le200`$, $`N=10\,000`$ or $`N=100\,000`$, and for $`L=4`$ when $`N=2`$ or $`10`$ (part B).

**2. Genotypes at two or more loci.** Is $`F\le2^{2L-2}`$ for every $`N\ge2`$ and every $`0<u<1`$? This is the inequality of the paper's Conjecture 2.

* True for $`L=2`$ when $`N`$ is 2, 3, 4, 5, 10, 100 or 10,000 (part B).

**What is known in general.** For fixed $`L`$ the limits of $`F`$ as $`u\uparrow1`$ lie strictly below both bounds, and $`F`$ tends to the bounds as $`N\to\infty`$ at fixed $`u`$. Neither fact settles the inequalities at a given $`N`$, because $`F`$ is not always largest as $`u\uparrow1`$. For haplotypes with $`L=3`$ and $`N=2`$ it is about $`1.1109`$ at $`u=0.5`$, and its limit is $`32/29\approx1.1034`$.

**3. Growth with the population.** At fixed $`u`$ and $`L\ge2`$, does $`F`$ always increase with $`N`$? This is proved for haplotypes at two loci, and for every $`L\ge2`$ in the limit $`u\uparrow1`$. Since $`F`$ tends to the conjectured bounds, a yes would answer questions 1 and 2, with strict inequality.

**4. A proof of the 2009 proposition.** Yun S. Song stated the haplotype limit $`2^{L-1}+O(1/N)`$ on [slide 34 of a talk in 2009](https://archive.dimacs.rutgers.edu/Workshops/HumanPopulation/Slides/Song.pdf#page=90). We do not know whether a proof was ever written down.
