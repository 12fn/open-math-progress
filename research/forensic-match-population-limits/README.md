# How far can monogamy raise a multi-locus match probability?

> **Checking status (22 December 2026): AI-generated, read by AI referees, no human review.** Written by an AI agent (OpenAI GPT-6.3 Astra, via Codex), then attacked by a separate AI referee from another vendor (Anthropic Claude). The referee found no error in the mathematics and asked for corrections to framing and credit, all applied since. The referee has not read the corrected text. **Re-checked on our other machine by a separate AI session** (also Anthropic Claude), which derived the results again with its own programs and found no error in the mathematics. It corrected two statements on this page: the opening answer was too broad, and an earlier version said the result had no bearing on real mutation rates, which does not follow. The referee also added the results in [two-loci.md](two-loci.md). One further AI session (also Anthropic Claude) derived them again with its own programs and agrees. **Lean checks component statements only.** It contains no model of the mating schemes, so it is not a formal disproof of the conjectures.

**In a large population the factors conjectured in 2007 are right to leading order. At a fixed population size, the limit for high mutation rates is slightly smaller. Whether the factors are upper bounds at every mutation rate is proved here only for haplotypes at two loci, and in some cases at fixed population sizes.** Song and Slatkin compared a population in which all couples are monogamous with one in which mating is random. They conjectured that for $`L`$ unlinked loci the match probability goes up by a factor of at most $`2^{L-1}`$ (haplotypes) or $`2^{2L-2}`$ (genotypes), and that this factor is reached as the mutation probability tends to 1.

* **Yun S. Song already restated the haplotype limit in 2009**, in a [talk at DIMACS on 27 April 2009](https://archive.dimacs.rutgers.edu/Workshops/HumanPopulation/Slides/Song.pdf#page=90) (slide 34), as $`2^{L-1}+O(1/N)`$ for a population of $`N`$ individuals. The slides give no proof.
* **We compute the limit exactly for every $`N`$ and $`L`$.** For $`L\ge2`$ it is always strictly below the 2007 value, by an amount of order $`1/N`$. So the two printed equalities fail at every fixed population size, and hold to leading order in $`1/N`$.
* **Part of the conjecture is true as printed.** For haplotypes at two loci, the upper bound 2 holds for every population size and every mutation rate.

This is a result about an idealised population model. It says nothing about the reliability of DNA evidence. The limit of high mutation rates is a mathematical one and is not a forensic setting.

**Links:** [proof](proof.md) · [two loci at every mutation rate](two-loci.md) · [prior work and credit](PRIOR_WORK.md) · [open questions](CONJECTURES.md) · [scope of the Lean proofs](lean/faithfulness.md) · [referee report](audit-opus/AUDIT.md)

## In plain words

A *locus* is a place on the genome. The variants found there are called *alleles*. The *match probability* is the chance that two people drawn at random from a population carry the same alleles at every locus examined. A *haplotype* is what one gamete (egg or sperm cell) carries, with one allele per locus. A *genotype* is what a person carries, with two alleles per locus and no record of which came from which parent.

Loci on different chromosomes are inherited independently. They are called *unlinked*. The *product rule* therefore multiplies the match probabilities of the single loci. In a finite population this is not exactly right: two people may share recent ancestors, and then they tend to agree at several loci at once.

Song and Slatkin asked how much the mating pattern matters. Under *random mating* a child's two parental gametes are drawn independently, so half siblings are common. Under *perfect monogamy* the parental gametes form fixed couples, and a child draws one couple. There are full siblings, but no half siblings. For one locus the match probability is the same in both cases. For several loci monogamy usually raises it.

**Where the factor $`2^{L-1}`$ comes from.** Suppose almost every copy mutates. Then two gametes can match only if they copied all $`L`$ loci from the same parental gametes one generation back.

* Under monogamy they must draw the same couple, with probability $`1/N`$. Then they must pick the same member at each locus, with probability $`2^{-L}`$.
* Under random mating a shared parent is typically only one of the two parents of each. Both gametes must then take all $`L`$ loci from that parent. To leading order this has probability $`\frac1{2N}\,2^{-2(L-1)}`$.

The ratio is $`2^{L-1}`$. A genotype match needs two such pairs, which gives $`2^{2L-2}`$. In a finite population there are a few extra ways to match, for instance when a gamete under random mating draws the same parent twice. They are rare, of order $`1/N`$, but they help random mating more than monogamy. This pushes the ratio below the round number.

## Exact statements

The source is Song and Slatkin, [*A graphical approach to multi-locus match probability computation: Revisiting the product rule*](https://doi.org/10.1016/j.tpb.2006.11.005), *Theoretical Population Biology* 72 (2007), 96–110. The model is a neutral Wright–Fisher population of $`N`$ diploids at equilibrium, with infinitely many alleles and the same mutation probability $`u`$ at each of $`L`$ unlinked loci. The ratio $`R`$ divides the match probability at $`L`$ loci by the product of the one-locus match probabilities. The letters $`h`$ and $`g`$ stand for haplotypes and genotypes, M for perfect monogamy, U for random (unconstrained) mating. The one-locus probabilities are equal under M and U, so they cancel below.

[Conjectures 1 and 2 in §5.6](https://people.eecs.berkeley.edu/~yss/Pub/matchProb-TPB.pdf#page=32) state

```math
\lim_{u\uparrow1}\frac{R_h^M(L)}{R_h^U(L)}=2^{L-1},\qquad
\lim_{u\uparrow1}\frac{R_g^M(L)}{R_g^U(L)}=2^{2L-2},
```

together with the inequalities that the ratios never exceed these values, for all $`u`$. The paper adds: "The above conjectures are independent of $`N`$."

**How we read this.** The paper assumes throughout that $`N`$ is large (§2). Its §5.6 nevertheless prints exact equalities, calls them independent of $`N`$, and says that a larger $`N`$ only speeds the approach as $`u`$ increases. We therefore test the equalities at fixed $`N`$. If they are read instead as leading-order statements for large $`N`$, they are correct, and Section 6 of the [proof](proof.md) proves them.

**Theorem 1 (fixed population).** Let $`D=2N`$. For every $`N`$ (at least 1 for haplotypes, at least 2 for genotypes) both limits exist and are given by an exact formula, equation (2) of the proof. For $`L=1`$ they equal 1. For every $`L\ge2`$ they are strictly smaller than $`2^{L-1}`$ and $`2^{2L-2}`$, and they increase strictly with $`N`$. For haplotypes, with $`z=2^{L-1}`$,

```math
\lim_{u\uparrow1}\frac{R_h^M(L)}{R_h^U(L)}
=\frac{z}{1+\dfrac{3(z-1)}{D}+\dfrac{(z-1)(z-2)}{D^2}}
=2^{L-1}-\frac{3z(z-1)}{2N}+O(N^{-2}).
```

This agrees with the 2009 statement and gives its error term. For genotypes at two loci,

```math
\lim_{u\uparrow1}\frac{R_g^M(2)}{R_g^U(2)}
=\frac{2D^3(4D+1)}{2D^4+11D^3+28D^2-30D+5}.
```

| population size N | haplotypes, L=2 (2007 value: 2) | genotypes, L=2 (2007 value: 4) |
|---|---|---|
| 1 | 4/5 = 0.8 | not defined |
| 2 | 8/7 = 1.142857... | 1.404777... |
| 10 | 40/23 = 1.739130... | 3.095997... |
| 100 | 400/203 = 1.970443... | 3.896490... |
| 10,000 | 40000/20003 = 1.999700... | 3.998950... |

At $`N=10\,000`$, the size used in the paper's Tables 2 and 4, the relative error of the printed constants is about $`1.5\times10^{-4}`$ for haplotypes and $`2.6\times10^{-4}`$ for genotypes. That is too small to see in the paper's plots. In very small populations monogamy can even lower the match probability, as the first row shows.

**Theorem 2 (large population).** Fix $`L`$. The ratios tend to $`2^{L-1}`$ and $`2^{2L-2}`$ as $`N\to\infty`$ at any fixed $`0<u<1`$, and also when $`N\to\infty`$ and $`u\uparrow1`$ together in any way. The convergence is not uniform as $`u\to0`$. If $`N\to\infty`$ while $`Nu`$ stays bounded, the two-locus haplotype ratio tends to 1, not 2. So the correction is of order $`1/N`$. It is nonzero at every finite population size and vanishes in the large-population limit.

The number of loci must stay fixed. At a fixed population size, the limits as $`u\uparrow1`$ eventually fall to zero as $`L`$ grows (Section 7 of the proof).

## A part of the conjecture that is true

**Theorem 3 (two loci, haplotypes).** For every $`N\ge1`$ and every $`0<u<1`$,

```math
R_h^M(2)<2\,R_h^U(2).
```

At each fixed $`u`$ the ratio $`R_h^M(2)/R_h^U(2)`$ increases strictly with $`N`$ and tends to 2. So the constant 2 cannot be improved, even at a single mutation rate.

This is the inequality of Conjecture 1 for two loci. The proof and some further certified cases are in [two-loci.md](two-loci.md): three loci for every $`N`$ from 1 to 200 and for $`N=10\,000`$ and $`100\,000`$, four loci for two sizes, and genotypes at two loci for seven sizes. The inequalities in general remain open, see [CONJECTURES.md](CONJECTURES.md).

## What this does not say

* **Nothing about casework.** The limit $`u\uparrow1`$ means that almost every copy of a gene mutates. The paper takes $`u=0.0001`$ with $`N=10\,000`$ as typical of the loci used in forensics, and finds the product rule very accurate there, even with complete monogamy. At those values the two-locus haplotype ratio between the two mating patterns is about 1.0003. The ratio depends on both numbers: for large $`N`$ and small $`u`$ it is close to $`(3+16c)/(3+8c)`$ with $`c=Nu^2`$, so in this model it is about 1.73 at $`N=1\,000\,000`$ and $`u=0.001`$. The model is too simple (infinitely many alleles, constant size, no population structure) to draw conclusions for real cases from such numbers. Our result changes none of the paper's tables.
* **Nothing against the leading-order picture of the 2007 paper.** Its constants are right for large populations. Theorem 2 proves this.
* **Only this model.** The results are for a neutral population of constant size with equal mutation probabilities, infinitely many alleles and unlinked loci.

## What Lean proves and what it does not

Lean 4 with Mathlib verifies component statements only: the finite count tables, the implication from an assumed first-step bound to the limit, the two-locus arithmetic, and the all-length inequalities for explicitly given sums. It contains no construction of the mating model, does not derive the assumed bound or the two-locus coefficients from it, and does not link its three files to each other. It is therefore not a formal disproof of the conjectures. Theorems 2 and 3 are not in Lean. See [lean/faithfulness.md](lean/faithfulness.md).

## Credit

* **The question, the model and the method** are from Song and Slatkin (2007). Their paper already contains the recursions for two loci (Figs. 10 and 11) and the inclusion–exclusion for genotypes. Our two-locus haplotype limit follows from their equations by keeping the constant terms.
* **The haplotype limit with an error term** $`O(1/N)`$ was stated by Yun S. Song in 2009, as described above. The slide gives no proof, does not say whether the error can be zero, and does not treat genotypes.
* **Earlier calculations** for random mating are due to [Laurie and Weir](https://doi.org/10.1016/S0040-5809%2803%2900002-9) (2003).
* **The first idea**, with the two numerical counterexamples at $`N=10\,000`$, the two-locus haplotype formula and a sketch of the argument, came from an earlier AI literature search for this project. It was given to the AI agent with the problem statement.
* **What we add** is the exact value for every $`N`$ and $`L`$, the proof that the error is nonzero and negative for every $`L\ge2`$, the genotype case, the large-population and joint limits, and the inequality for two loci.

The search for earlier work was incomplete, and we do not claim to be first. See [PRIOR_WORK.md](PRIOR_WORK.md).

## Running the checks

From this folder, run `bash verify.sh`. It takes about two minutes. The Python programs in it need only the standard library. The Lean step needs `lean` on the path and a checkout of [formal-conjectures](https://github.com/google-deepmind/formal-conjectures) with a built Mathlib. Its place is read from the variable `FC`, and the default is `~/lean/formal-conjectures`. We used Lean 4.33.1. Without them the script says that the Lean step was skipped.

| Command | What it checks |
|---|---|
| `python3 checks/check.py` | The count tables behind the exact formula, by listing all parental draws; the two formulas for two loci; the values at N = 10,000. |
| `python3 checks/check_comparison.py` | The signs used in Section 8 of the proof. |
| `python3 checks/mutation_test.py` | That ten damaged certificates are rejected. |
| `python3 checks/two_loci.py` | Theorem 3: derives the equations from the mating model and checks the sign of every coefficient. Two false claims are rejected. |
| `python3 checks/fixed_population.py` | The certified cases in [two-loci.md](two-loci.md), in exact fractions, after a comparison with the paper's Table 2. About one minute. With `quick` it does fewer cases. |
| `bash lean/check.sh` | Compiles the three Lean files. Only the axioms `propext`, `Classical.choice` and `Quot.sound` may occur. |
| `bash verify.sh` | All of the above. |

`checks/make_comparison.py` writes the certificate `checks/comparison.json` again.

The programs in `audit-opus/` are the referee's and are not part of `verify.sh`. They need numpy, and `figs10_11.py`, `ext_two_locus.py` and `sec4_7.py` also need sympy. The output of each is in the `.log` file of the same name.
