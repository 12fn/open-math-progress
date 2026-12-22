# Prior work and credit

**The haplotype equality had already been restated with an error term before this work.** In a [DIMACS talk of 27 April 2009](https://archive.dimacs.rutgers.edu/Workshops/HumanPopulation/Slides/Song.pdf#page=90), slide 34, Yun S. Song gave as a proposition that the ratio for $`L`$ loci tends to $`2^{L-1}+O(1/N)`$ as the common mutation rate tends to 1, for a Wright–Fisher population of size $`N`$. This also gives the haplotype limit if one lets $`u\uparrow1`$ first and $`N\to\infty`$ afterwards. The slides contain no proof. They do not say whether the error term can be zero, and they do not treat genotypes. [Slides 30 to 33](https://archive.dimacs.rutgers.edu/Workshops/HumanPopulation/Slides/Song.pdf#page=84) give the same monogamy model and a table of haplotype ratios for 2 to 9 loci.

We found no earlier exact value at finite $`N`$, no earlier treatment of the genotype limit, and no earlier statement of the limits as $`N\to\infty`$ at a fixed mutation rate or jointly with $`u\uparrow1`$. The search had gaps, listed below, and we do not claim to be first. Unpublished or unindexed work may exist.

## What the 2007 paper contains

Y. S. Song and M. Slatkin, [*A graphical approach to multi-locus match probability computation: Revisiting the product rule*](https://doi.org/10.1016/j.tpb.2006.11.005), *Theoretical Population Biology* 72 (2007), 96–110. Also [on PMC](https://pmc.ncbi.nlm.nih.gov/articles/PMC2268388/), as an [author PDF](https://people.eecs.berkeley.edu/~yss/Pub/matchProb-TPB.pdf) and as a [journal PDF](https://ib.berkeley.edu/labs/slatkin/monty/SongSlatkinTPB2007.pdf).

* The model with both mating patterns (§2), where $`N`$ is assumed to be large, and the graphical method.
* The recursions for haplotypes at two loci (Figs. 10 and 11). The exact two-locus haplotype limit follows from them by keeping the constant terms.
* The inclusion–exclusion for genotypes at two loci (§5.2). Fig. 17 shows the genotype ratio approaching 4.
* An expansion in powers of $`1/N`$, used to shorten numerical calculations (§5.3).
* The two conjectures (§5.6), with the remark that they are independent of $`N`$, that the approach is faster for larger $`N`$, and that a simple combinatorial explanation may exist.
* The equality of the one-locus match probabilities under both mating patterns (opening of §5). So for $`L=1`$ every ratio on this page is exactly 1, and that is the authors' result.
* The statement that monogamy does not lower the two-locus haplotype match probability (§5.1). For $`N=1`$ this fails in the exact model, see [two-loci.md](two-loci.md). The paper assumes that $`N`$ is large.
* Numerical tests of the bounds at $`N=10\,000`$: Table 4 for haplotypes and Table 5 for genotypes. For example, it prints 1.995 and 3.992 for haplotypes at two and three loci with $`u=0.1`$.

## What was known about the bounds at every mutation rate

The two inequalities are conjectures of Song and Slatkin, in non-strict form. We found no earlier proof or counterexample, for any range of mutation rates, and no earlier statement that the ratio grows with $`N`$ at a fixed rate. The earlier evidence is numerical: the tables of the 2007 paper, and [slide 33](https://archive.dimacs.rutgers.edu/Workshops/HumanPopulation/Slides/Song.pdf#page=89) of Song's 2009 talk, which goes up to nine loci. Fig. 17 of the paper plots the genotype ratio at two loci for $`N=10\,000`$ and $`100\,000`$.

That the loci are independent once the pedigree is known is a standard observation. See J. Wakeley's [lecture at CIRM in 2024](https://www.cirm-math.fr/RepOrga/3000/Slides/2024-05-21_Wakeley.pdf#page=15), p. 15, and [arXiv:2505.15481](https://arxiv.org/abs/2505.15481).

## What was known at fixed 4Nu

Write $`\theta=4Nu`$. The haplotype limit can be put together from earlier work. The combination is our inference, and we did not find it written down.

* **Random mating.** [Slide 27](https://archive.dimacs.rutgers.edu/Workshops/HumanPopulation/Slides/Song.pdf#page=73) of Song's 2009 talk states the limit $`(1+\theta)^{-L}`$ for the haplotype match probability in the Wright–Fisher and Moran models. Bhaskar and Song (2009), [§8.2](https://pmc.ncbi.nlm.nih.gov/articles/PMC2687981/#SEC8.2), derive the limits for one locus and check several loci numerically. Their paper leaves out monogamy ([§9](https://pmc.ncbi.nlm.nih.gov/articles/PMC2687981/#SEC9)).
* **Monogamy.** [Slide 31](https://archive.dimacs.rutgers.edu/Workshops/HumanPopulation/Slides/Song.pdf#page=86) identifies perfect monogamy with a model of diploids that have two parents each. For that kind of model D. Diamantidis, W.-T. Fan, M. Birkner and J. Wakeley, [*Bursts of coalescence within population pedigrees whenever big families occur*](https://doi.org/10.1093/genetics/iyae030), *Genetics* 227 (2024), iyae030, Theorem 1 with Remarks 2 and A1, give the limit law of the coalescence time of two gene copies given the pedigree. Their paper has no mutation. Adding it gives $`(1+\theta)^{-L}`$ again, so the haplotype ratio tends to 1.
* **The rate.** For fixed $`L`$ the ratio is a rational function of $`N`$, so once the limit is known an error $`O(1/N)`$ is implicit. Both papers of Song also shorten their equations by powers of $`1/N`$ (§5.3 in 2007, [§7.3](https://pmc.ncbi.nlm.nih.gov/articles/PMC2687981/#SEC7.3) in 2009), without a bound on the error of the ratio at this scale.
* **What we did not find** is the rate stated for $`L\ge2`$, or any version for genotypes. A genotype match involves four gametes, and the results above concern two.

## Related work

* C. Laurie and B. S. Weir, [*Dependency effects in multi-locus match probabilities*](https://doi.org/10.1016/S0040-5809%2803%2900002-9), *Theoretical Population Biology* 63 (2003), 207–219. Earlier calculations for random mating. The 2007 paper reports a correction to one of their genotype calculations (§5.2). That correction does not concern the conjectures.
* A. Bhaskar and Y. S. Song, [*Multi-locus match probability in a finite population: a fundamental difference between the Moran and Wright–Fisher models*](https://doi.org/10.1093/bioinformatics/btp227), *Bioinformatics* 25 (2009), i187–i195. Treats more loci. The discussion says that monogamy is not included.
* A.-S. Malaspinas, M. Slatkin and Y. S. Song, [*Match probabilities in a finite, subdivided population*](https://doi.org/10.1016/j.tpb.2011.01.003), *Theoretical Population Biology* 79 (2011), 55–63. Two subpopulations with migration, random mating. Also in Malaspinas's [thesis](https://escholarship.org/uc/item/5hp5q523) (2011).
* L. King, J. Wakeley and S. Carmi, [*A non-zero variance of Tajima's estimator for two sequences even for infinitely many unlinked loci*](https://doi.org/10.1016/j.tpb.2017.03.002), *Theoretical Population Biology* 122 (2018), 22–29 ([preprint](https://doi.org/10.1101/069989)). Dependence between unlinked loci, for another statistic.

These works cite the 2007 paper as background or for related questions. We found no statement about the two limits in them.

* P. J. Green and J. Mortera, [*Sensitivity of inferences in forensic genetics to assumptions about founding genes*](https://doi.org/10.1214/09-AOAS235), *Annals of Applied Statistics* 3 (2009), 731–763 ([arXiv:0908.2862](https://arxiv.org/abs/0908.2862)).
* T. Tvedebrink, [*Statistical Aspects of Forensic Genetics*](https://people.math.aau.dk/~tvede/thesis/thesis.pdf), PhD thesis, Aalborg University (2010).
* D. Taylor and J. Buckleton, [*Can a reference 'match' an evidence profile if these have no loci in common?*](https://doi.org/10.1016/j.fsigen.2021.102520), *Forensic Science International: Genetics* 53 (2021), 102520.
* M. A. Jobling, [*Forensic genetics through the lens of Lewontin: population structure, ancestry and race*](https://doi.org/10.1098/rstb.2020.0422), *Philosophical Transactions of the Royal Society B* 377 (2022), 20200422.

## Where the first idea came from

An earlier AI literature search for this project had already found the two numerical counterexamples at $`N=10\,000`$, the method of counting equality patterns, the two-locus haplotype formula and a sketch of how to remove mutation. The AI agent received these with the problem statement. It proved the reduction, checked the counts independently, derived the genotype formula, and proved the general comparisons and limits. The 2009 talk was found by the AI referee and by a separate AI check of earlier work. The referee also added the results in [two-loci.md](two-loci.md).

The results at every mutation rate and at fixed $`4Nu`$ ([all-rates.md](all-rates.md), [fixed-theta.md](fixed-theta.md)) came from a later run of the AI agent, which started from this page. Its referee, another AI agent, then found the extension in [genotypes-two-loci.md](genotypes-two-loci.md).

## The search and its gaps

Two AI searches were made on 22 December 2026. They used the title, the DOI, the authors and terms such as monogamy, haplotypic match, genotypic match, unlinked loci, Wright–Fisher, erratum and counterexample. They covered

* the eight works citing the 2007 paper that the indexes list (Semantic Scholar, OpenCitations, Europe PMC);
* the publication lists of both authors, which are partly dated;
* Zenodo, DataCite, arXiv, MathOverflow, OEIS and Crossref, which lists no correction to the paper;
* public repositories and trackers of AI-generated mathematics, including Left to Solve and Is It Solved.

Gaps: some queries timed out or were refused by rate limits, among them the OpenAlex list of citing works and GitHub's global search. The citing works were not all read in full. Whether the statements about growth of the limits in $`N`$ and $`L`$ in Sections 7 and 8 of the proof were known before was not examined separately.

Two more AI searches were made on the same day, one for the new part and one for the extension. They repeated the search of the citing works, public repositories, deposits and trackers with new terms, and found no earlier proof, counterexample or claim for the inequalities or for the growth with $`N`$. They had gaps as well. The OpenAlex list of citing works was again refused, and the eight works were recovered from other indexes. GitHub's global code search, MathDB and parts of MathOverflow could not be searched directly. New or unindexed work can be missed.
