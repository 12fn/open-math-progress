# SOUND WITH FIXES

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*
>
> *`EXTENSION.md` is now [two-loci.md](../two-loci.md), checked since by one further AI session. The `.out` files are now `.log` files, and the authoring agent's checkers are in [checks/](../checks/). Passages in square brackets shorten the original. "Author" in this report mostly means the AI agent that wrote the draft.*

The mathematics is correct. I found no error in any theorem, formula or proof step. The required fixes are about framing and credit. The most serious is a missed prior source: Yun S. Song's 2009 talk already replaced the haplotype equality by 2^(L-1) + O(1/N).

"FIX" below means exact text to put in the author files. I changed no author file.

## Major

### M1. The 2009 talk is missing, and "no prior correction" is now wrong

Source: Yun S. Song, DIMACS talk, 27 April 2009, https://archive.dimacs.rutgers.edu/Workshops/HumanPopulation/Slides/Song.pdf. I read PDF pp. 84-90.

* Slide 34 (PDF p. 90) is headed "Upper bounds on the effect of monogamy for L loci". It gives this as a **Proposition** for the Wright-Fisher model with equal mutation rates: lim_{mu up to 1} (L-locus MP under perfect monogamy)/(L-locus MP under promiscuous mating) = 2^(L-1) + O(1/N_WF). There is no proof on the slides.
* The model is the same: no half sibs, 2N_WF gametes, with the 2007 split and merge rules repeated.
* "MP" there is the haplotypic probability. The slide 33 table (L=2..9) repeats the L=2..5 ratios of the 2007 Table 4.

So by 2009 one of the authors had stated the haplotype limit with a finite-population error term. The slide does not say that the error is nonzero, give its value or sign, or treat genotypes.

**Our values agree with it.** With z = 2^(L-1), the exact limit is z/(1+3(z-1)/D+(z-1)(z-2)/D^2) = 2^(L-1) - 3z(z-1)/(2N) + O(N^-2) at fixed L. I checked this numerically: N(z-F) tends to 3, 18 and 360 for L = 2, 3 and 5. At N = 10000 the exact limits for L=2..9 are 1.9997, 3.9982, 7.9916, 15.9641, 31.8518, 63.4002, 125.6023 and 246.5303. Each lies slightly above the slide's value at mu = 0.1 (1.995 up to 245.708), as it should.

[Replacement texts for the title, the verdict and the "Prior work" paragraph of RESULT.md, and for the opening paragraph of PRIOR_WORK.md: read at a fixed finite population the printed equalities fail, they hold as large-population statements, and the 2009 talk is to be credited first. Applied.]

### M2. The paper assumes large N, and RESULT.md does not say so

Section 2 of the paper says: "a single population containing N diploid individuals where **N is assumed to be large**." No author file quotes this. A reader who knows the paper will raise it first.

Could the authors have meant an approximation?

* **Against:** Section 5.6 prints "=", says the conjectures "are independent of N", and says that larger N only changes "the rate at which" the ratios "approach their respective upper bounds as u increases". That describes a limit in u at fixed N, so the literal reading is fair and the literal statement is false.
* **For:** N is assumed large, the evidence was numerical at N = 10000 and 100000, and the deficit there is about 0.0003 (haplotype) or 0.001 (genotype) at L=2. Figure 17 cannot show that. Keeping only the leading order in 1/N in the authors' recursions gives exactly 2^(L-1) and 4^(L-1).

So "false for every finite N" is right only together with "true to leading order in 1/N".

[Texts for RESULT.md and Section 1 of proof.md: the paper assumes N large; read as leading-order statements the equalities are correct; at N = 10,000 and L=2 the relative error is about 1.5e-4 for haplotypes and 2.6e-4 for genotypes; no bearing on forensic mutation rates. Applied.]

## Minor

**m1. RESULT.md, Trust section: what Lean covers.** The current text is honest but easy to over-read. [Replacement text: Lean verifies component statements only and is not a formal disproof of the conjectures. Applied.]

**m2. RESULT.md, last paragraph of "Correction".** [Replacement text: the correction is of order 1/N, is nonzero at every finite population size and vanishes in the large-population limit. Applied.]

**m3. RESULT.md: a small-population caveat worth adding.** The paper reports R^M >= R^U for all u. That fails at tiny N. For haplotypes with N=1 the L=2 limit is 4/5, and F<1 for every 0<u<1 (EXTENSION.md). [Optional text on N=1. Applied.]

**m4. lean/faithfulness.md.** [A corrected section number. Applied.]

**m5. Optional, if EXTENSION.md is adopted.** The statements in CONJECTURES.md, [a working note] and RESULT.md that the inequalities remain undecided need an exception for the cases settled there.

Not a defect of this folder: Table 5 of the paper prints 2.840 for the two-locus genotype ratio at u = 0.01. The paper's own Table 2 entries and my recursion give 2.830.

## 1. Model and source check

Read: the author PDF in full, plus the key quotations on PMC (retrieved through a page-reading tool, not compared word for word).

| Item | Paper | Folder |
|---|---|---|
| N | N diploids, 2N gametes | same, D=2N |
| U | two parental gametes drawn with replacement, may coincide | same |
| M | 2N gametes split into N disjoint pairs, one pair drawn with replacement; its two members always differ | same |
| Sample | gametes drawn without replacement, two for h, four for g | same, hence N>=2 for g |
| Individuals | an individual is a pair of sampled gametes; there is no separate diploid pedigree | same |
| Mutation | infinite alleles, probability u per copy | same |
| Loci | unlinked, each inheritance word 2^-L | same |
| R_h, R_g | match probability over product of one-locus values | same; the denominators cancel (stated in the paper, and checked) |
| Limit | u up to 1 | same |

The conjectures are quoted correctly.

**The authors' own recursions give the counterexample.** I transcribed Figs. 10 and 11 by hand for general r (`figs10_11.py`). Each equation passes the paper's consistency test at mu=0. Solving symbolically and letting u tend to 1 gives (D+3)/(4D^2) and 1/(2D), so the ratio is 2D/(D+3).

**The published tables are reproduced.** A separate engine built from the verbal model (`engine.py`, `table_check.py`) matches the paper's Table 2 (all haplotype and genotype entries) and the L=2,3 entries of Table 4 to the printed digits, apart from last-digit rounding (1.7798e5 against 1.7799e5, 19.857 against 19.858). It then gives, at N=10000:

| u | hap L=2 | hap L=3 | geno L=2 |
|---|---|---|---|
| 0.1 | 1.995271 | 3.992203 | 3.981237 |
| 0.9 | 1.999696 | 3.998189 | 3.998934 |
| 0.999 | 1.999700045 | 3.998200748 | 3.998950147 |
| folder's limit | 1.999700045 | 3.998200749 | 3.998950149 |

The paper tabulates nothing above u=0.1, so no printed number contradicts the correction.

## 2. Independent enumeration

`enumerate_limits.py` enumerates every parental draw. For a few small cases it also enumerates every inheritance word at every locus jointly.

* Haplotypes N=1..7 and genotypes N=2..4, each for L=1..8: exact agreement with equation (2) and with both L=2 formulas.
* L=2, 3 limits: haplotypes N=1: 4/5, 4/7. N=2: 8/7, 32/29. N=3: 4/3, 3/2. Genotypes N=2: 2176/1549, 22016/13997. N=3: 10800/5801, 12744/4799. N=4: 11264/5127, 204800/55569.
* Exact u->1 coefficients from the recursion engine equal (2) for L=3 haplotypes (N=2, 3, 10000) and L=2 genotypes (N=2, 3).

## 3. Line-by-line check of proof.md

* **Section 1.** Correct. The one-locus processes agree because, given the pairing, each transmitted label is uniform and independent.
* **Section 2, (1).** Correct. A mutated sampled copy cannot match. A match without label agreement needs two distinct unmutated parental copies, costing at most q^2 each and at most L p^2 q^2 in total. Checked numerically on the grid in `scan.py`.
* **Section 3, (2).** Correct, including homozygotes (one shared couple gives 1+4+1=6) and the single count of overlapping pairings.
* **Section 4.** Correct. I recomputed B_=, B_≠ and the polynomial by direct summation for D=4..7 (`sec4_7.py`).
* **Section 5.** Correct for all L>=2. Size-biasing gives (3). The spare-slot bound gives E[C_U^t] >= 1+(2^t-1)/D. The M excess is at most 3(2^t-1)/(2(2D-1)), smaller exactly when D>2, so D>=4 suffices. The large-N limit argument is valid.
* **Section 6.** Correct. Points I tested hardest: the charge for extra repeats is summed at the earliest completion time, so the series converges uniformly for q<=q0; exactly p repeats forces every repeat to be used at every locus; a sampled gamete therefore cannot split before its merger; the avoidance loss is linear in n and summable. Uniformity down to q=0 gives the joint limit. The constant depends on L, so L must stay fixed, as stated. Numerically D times the relative error in (4) at q=1/2 settles to a constant as N grows.
* **Section 7.** Correct. The telescoping identity, G_1-G_0 and all five rows of the tail table were re-derived symbolically. Monotonicity in N (L=2..15) and the rise-then-fall in L were also checked for N<40. Decay to zero in L is correct because the base 2^m exceeds every M base.
* **Section 8.** The argument is valid. Its coefficient signs rest on the author checker, which passed. I checked the conclusion only on a grid (N<30, t<25).

## 4. Lean and verify.sh

Run on a scratch copy: everything passed in 16 s, including the ten rejected corruptions. There is no `sorry`, `admit`, `native_decide` or declared axiom. Dependencies are none, or propext, Classical.choice and Quot.sound.

**Proved in Lean.** Weighted count tables from an explicit slot enumeration. A union bound from the fields of `Step`. Limits of ratios from `Bound` hypotheses. The two closed forms and witnesses. All-length strictness for the explicit sums H, G, HM and GM.

**Not proved in Lean.** That the mating model yields a `Step`: no instance is built. The coefficients enter through the hypotheses `Bound M 4 (hm d) K` and so on, and through the field `immediate`. `Moments` is not linked to `Counts`, nor either to `Limits`. Lean has no all-length limit theorem, population limit, monotonicity, or statement of the conjectures. The main modelling content is therefore in hypotheses. faithfulness.md says so; RESULT.md should be as plain (m1).

## 5. Not checked

* I did not re-derive the Section 8 sign certificate with my own code.
* I did not recompute the paper's L=4, 5 haplotype or L=3 genotype tables, nor slide 33 for L>=6. I only compared the slide values with the u->1 limits.
* I did not repeat the literature search. Web search was unavailable in this session, so another later statement by the authors, including one on genotypes, cannot be excluded. The final typeset journal version was not compared with the author manuscript.
* Whether a proof of the 2009 proposition was ever written down is unknown to me. Asking the authors would settle it.

## Files

`engine.py`, `table_check.py`, `figs10_11.py`, `enumerate_limits.py`, `scan.py` and `sec4_7.py` support this audit. The `ext_*.py` files support EXTENSION.md. Matching `.out` files hold the output. My engine's first version omitted a transitive-closure step and failed to match the paper's genotype table. I corrected it before obtaining any number reported here.
