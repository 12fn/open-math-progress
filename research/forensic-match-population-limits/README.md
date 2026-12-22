# How far can monogamy raise a multi-locus match probability?

> **Checking status (22 December 2026): AI-generated, read by AI referees, no human review.** The page has three parts with different status.
>
> 1. **The older part** (limits as $`u\uparrow1`$, large populations, haplotypes at two loci, fixed populations). Written by an AI agent (OpenAI GPT-6.3 Astra, via Codex), then attacked by a separate AI referee from another vendor (Anthropic Claude). The referee found no error in the mathematics and asked for corrections to framing and credit, all applied since. **Re-checked on our other machine by a separate AI session** (also Anthropic Claude), which derived the results again with its own programs. Its two required corrections to wording are applied. The first referee also added the results in [two-loci.md](two-loci.md), and one further AI session (also Anthropic Claude) derived them again.
> 2. **The new part** ([all-rates.md](all-rates.md) and [fixed-theta.md](fixed-theta.md)). Written by the same kind of AI agent, read by one AI referee (Anthropic Claude), who found no error in the mathematics. The haplotype bound is computer-assisted.
> 3. **The extension** ([genotypes-two-loci.md](genotypes-two-loci.md)). Written by that AI referee, checked by one more AI session (also Anthropic Claude) with its own programs. It is computer-assisted throughout.
>
> The referees have not read the corrected texts. **Lean checks component statements only.** It contains no model of the mating schemes, so it is not a formal proof or disproof of the conjectures.

**The upper bound conjectured in 2007 for haplotypes is true, for every number of loci, every population size and every mutation rate. For genotypes it is proved here for two loci. The factors are right to leading order in a large population, but at a fixed population size the limit for high mutation rates is slightly smaller.** Song and Slatkin compared a population in which all couples are monogamous with one in which mating is random. They conjectured that for $`L`$ unlinked loci the match probability goes up by a factor of at most $`2^{L-1}`$ (haplotypes) or $`2^{2L-2}`$ (genotypes), and that this factor is reached as the mutation probability tends to 1.

* **The upper bound for haplotypes holds**, with strict inequality, for all $`L\ge2`$, $`N\ge1`$ and $`0<u<1`$ ([all-rates.md](all-rates.md), new).
* **The upper bound for genotypes holds at two loci**, for all $`N\ge2`$ and $`0<u<1`$ ([genotypes-two-loci.md](genotypes-two-loci.md), new). For three or more loci it is open.
* **The two printed equalities fail at every fixed population size**, and hold to leading order in $`1/N`$. We compute the limit exactly for every $`N`$ and $`L`$. For $`L\ge2`$ it is always strictly below the 2007 value, by an amount of order $`1/N`$.
* **Yun S. Song already restated the haplotype limit in 2009**, in a [talk at DIMACS on 27 April 2009](https://archive.dimacs.rutgers.edu/Workshops/HumanPopulation/Slides/Song.pdf#page=90) (slide 34), as $`2^{L-1}+O(1/N)`$ for a population of $`N`$ individuals. The slides give no proof.
* **At low mutation rates the effect of monogamy vanishes.** If $`N`$ grows while $`4Nu`$ stays fixed, both ratios are $`1+O(1/N)`$ ([fixed-theta.md](fixed-theta.md), new). For haplotypes the limit itself follows from earlier work.

This is a result about an idealised population model. It says nothing about the reliability of DNA evidence. The limit of high mutation rates is a mathematical one and is not a forensic setting.

**Links:** [proof of the limits](proof.md) · [haplotypes at every mutation rate](all-rates.md) · [genotypes at two loci](genotypes-two-loci.md) · [low mutation rates](fixed-theta.md) · [the older two-locus proof](two-loci.md) · [prior work and credit](PRIOR_WORK.md) · [open questions](CONJECTURES.md) · [scope of the Lean proofs](lean/faithfulness.md) · [referee report, older part](audit-opus/AUDIT.md) · [referee report, new part](audit-opus/ALL-RATES-AUDIT.md)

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

**Theorem 2 (large population).** Fix $`L`$. The ratios tend to $`2^{L-1}`$ and $`2^{2L-2}`$ as $`N\to\infty`$ at any fixed $`0<u<1`$, and also when $`N\to\infty`$ and $`u\uparrow1`$ together in any way. The convergence is not uniform as $`u\to0`$. If $`N\to\infty`$ while $`Nu`$ stays bounded, the two-locus haplotype ratio tends to 1, not 2 (Theorem 6 below treats every $`L`$). So the correction is of order $`1/N`$. It is nonzero at every finite population size and vanishes in the large-population limit.

The number of loci must stay fixed. At a fixed population size, the limits as $`u\uparrow1`$ eventually fall to zero as $`L`$ grows (Section 7 of the proof).

## The upper bounds

**Theorem 3 (haplotypes, any number of loci). New.** For every $`L\ge2`$, every $`N\ge1`$ and every $`0<u<1`$,

```math
R_h^M(L)<2^{L-1}\,R_h^U(L).
```

This is the inequality of Conjecture 1, with strictness. The proof is in [all-rates.md](all-rates.md). It reduces all $`L`$ to a finite list of averages, which a certificate of 120 rational numbers bounds for every $`N`$.

**Theorem 4 (genotypes at two loci). New.** For every $`N\ge2`$ and every $`0<u<1`$,

```math
R_g^M(2)<4\,R_g^U(2).
```

This is the inequality of Conjecture 2 at two loci. The proof in [genotypes-two-loci.md](genotypes-two-loci.md) computes the ratio as an explicit quotient of polynomials in $`u`$ and $`N`$ and checks the signs of their coefficients.

By Theorem 2 neither constant can be improved, even at a single mutation rate.

**Theorem 5 (growth with the population).** At each fixed $`0<u<1`$ the ratio $`R^M/R^U`$ increases strictly with $`N`$ for haplotypes at two loci ([two-loci.md](two-loci.md)), and, **new**, for haplotypes at three and at four loci and for genotypes at two loci ([genotypes-two-loci.md](genotypes-two-loci.md)).

**Theorem 6 (low mutation rates). New.** Fix $`L`$ and $`\theta=4Nu>0`$. As $`N\to\infty`$, both ratios $`R^M/R^U`$ are $`1+O(1/N)`$. An explicit bound is in [fixed-theta.md](fixed-theta.md). It is far too weak to be used at realistic population sizes.

What is still open is listed in [CONJECTURES.md](CONJECTURES.md).

## What this does not say

* **Nothing about casework.** The limit $`u\uparrow1`$ means that almost every copy of a gene mutates. The paper takes $`u=0.0001`$ with $`N=10\,000`$ as typical of the loci used in forensics, and finds the product rule very accurate there, even with complete monogamy. At those values the two-locus haplotype ratio between the two mating patterns is about 1.0003. The ratio depends on both numbers: for large $`N`$ and small $`u`$ it is close to $`(3+16c)/(3+8c)`$ with $`c=Nu^2`$, so in this model it is about 1.73 at $`N=1\,000\,000`$ and $`u=0.001`$. The model is too simple (infinitely many alleles, constant size, no population structure) to draw conclusions for real cases from such numbers. Our result changes none of the paper's tables.
* **Nothing against the leading-order picture of the 2007 paper.** Its constants are right for large populations. Theorem 2 proves this.
* **Only this model.** The results are for a neutral population of constant size with equal mutation probabilities, infinitely many alleles and unlinked loci.
* **Only perfect monogamy against random mating.** Song and Slatkin also suggest that their bounds cover intermediate levels of monogamy. That is not treated here.
* **Nothing about genotypes at three or more loci**, beyond the limits in Theorems 1, 2 and 6.

## What Lean proves and what it does not

Lean 4 with Mathlib verifies component statements only: the finite count tables, the implication from an assumed first-step bound to the limit, the two-locus arithmetic, and the all-length inequalities for explicitly given sums. For the new part it verifies the quadratic bound, the argument that turns the certificate into a bound, the comparison of the two explicit sums at all lengths, and arithmetic for low mutation rates. It contains no construction of the mating model, does not derive the assumed bounds or coefficients from it, does not check the certificate, and does not link its five files to each other. It is therefore neither a formal disproof of the equalities nor a formal proof of the inequalities. Theorems 2, 4 and 5 are not in Lean at all. See [lean/faithfulness.md](lean/faithfulness.md).

## Credit

* **The question, the model and the method** are from Song and Slatkin (2007). Their paper already contains the recursions for two loci (Figs. 10 and 11) and the inclusion–exclusion for genotypes. Our two-locus haplotype limit follows from their equations by keeping the constant terms.
* **The haplotype limit with an error term** $`O(1/N)`$ was stated by Yun S. Song in 2009, as described above. The slide gives no proof, does not say whether the error can be zero, and does not treat genotypes.
* **Earlier calculations** for random mating are due to [Laurie and Weir](https://doi.org/10.1016/S0040-5809%2803%2900002-9) (2003).
* **The first idea**, with the two numerical counterexamples at $`N=10\,000`$, the two-locus haplotype formula and a sketch of the argument, came from an earlier AI literature search for this project. It was given to the AI agent with the problem statement.
* **The two inequalities** are Song and Slatkin's, stated without strictness in §5.6. They tested them numerically at $`N=10\,000`$ (Tables 4 and 5). Song's 2009 slide 33 extends the haplotype table to nine loci. The equality of the two mating patterns at one locus is also theirs (§5).
* **Low mutation rates.** For haplotypes the limit 1 follows by combining Song's 2009 slides 27 and 31, [Bhaskar and Song (2009)](https://doi.org/10.1093/bioinformatics/btp227) and [Diamantidis, Fan, Birkner and Wakeley (2024)](https://doi.org/10.1093/genetics/iyae030). Details are in [fixed-theta.md](fixed-theta.md).
* **What we add** is the exact value for every $`N`$ and $`L`$, the proof that the error is nonzero and negative for every $`L\ge2`$, the genotype case, the large-population and joint limits, the haplotype inequality for every $`L`$, the genotype inequality for two loci, the growth with $`N`$ in the cases of Theorem 5, and a proof of the rate at low mutation rates for both kinds of match.

The search for earlier work was incomplete, and we do not claim to be first. See [PRIOR_WORK.md](PRIOR_WORK.md).

## Running the checks

From this folder, run `bash verify.sh`. It takes about five minutes, longer on a busy machine. Most Python programs in it need only the standard library. The proof for genotypes at two loci also needs [python-flint](https://pypi.org/project/python-flint/). If it is missing, the script says that this step was skipped. The Lean step needs `lean` on the path and a checkout of [formal-conjectures](https://github.com/google-deepmind/formal-conjectures) with a built Mathlib. Its place is read from the variable `FC`, and the default is `~/lean/formal-conjectures`. We used Lean 4.33.1. Without them the script says that the Lean step was skipped.

| Command | What it checks |
|---|---|
| `python3 checks/check.py` | The count tables behind the exact formula, by listing all parental draws; the two formulas for two loci; the values at N = 10,000. |
| `python3 checks/check_comparison.py` | The signs used in Section 8 of the proof. |
| `python3 checks/mutation_test.py` | That ten damaged certificates are rejected. |
| `python3 checks/two_loci.py` | Haplotypes at two loci ([two-loci.md](two-loci.md), part A): derives the equations from the mating model and checks the sign of every coefficient. Two false claims are rejected. |
| `python3 checks/fixed_population.py` | The certified cases in [two-loci.md](two-loci.md), in exact fractions, after a comparison with the paper's Table 2. About one minute. With `quick` it does fewer cases. |
| `python3 checks/all-rates/check.py` | **New.** The certificate for Theorem 3, by exact arithmetic. The other programs in that folder rebuild it, damage it, and test the equations. |
| `python3 checks/exact-ratio/grid.py` | **New.** 182 exact values of the ratio, all below the bounds and increasing with N. A sample, not a proof. |
| `python3 checks/exact-ratio/signs.py 2 2` | **New.** Theorem 4 and the growth with N for genotypes. With `3 1` or `4 1` it does haplotypes at three or four loci. `verify.sh` leaves out `4 1`, which takes about ten minutes. |
| `bash lean/check.sh` | Compiles the five Lean files. Only the axioms `propext`, `Classical.choice` and `Quot.sound` may occur. |
| `bash verify.sh` | All of the above. |

`checks/make_comparison.py` writes the certificate `checks/comparison.json` again.

**The files of the new part.**

| File | Content |
|---|---|
| [all-rates.md](all-rates.md) | Theorem 3 with its proof |
| [fixed-theta.md](fixed-theta.md) | Theorem 6 with its proof |
| [genotypes-two-loci.md](genotypes-two-loci.md) | Theorem 4 and the new cases of Theorem 5 |
| [checks/all-rates/](checks/all-rates/) | the certificate, its checker, its generator and tests |
| [checks/exact-ratio/](checks/exact-ratio/) | the second session's programs for the extension, with their output |
| [lean/all-rates/](lean/all-rates/) | two Lean files with parts of the algebra |
| [audit-opus/ALL-RATES-AUDIT.md](audit-opus/ALL-RATES-AUDIT.md) | the referee's report on the new part |
| [audit-opus/all-rates/](audit-opus/all-rates/) | the referee's programs and their output |

The programs in `audit-opus/` are the referee's and are not part of `verify.sh`. They need numpy, and `figs10_11.py`, `ext_two_locus.py` and `sec4_7.py` also need sympy. The output of each is in the `.log` file of the same name. Those in `audit-opus/all-rates/` need sympy, mpmath or python-flint, and pass results to each other through files named on the command line.
