# Spreading the numbers 1 to n evenly around a circle

**In plain English.** Place the numbers 1 to n on a circle, in any order. Add up every group of k neighbours. On average such a sum is k(n + 1)/2. How close to this average can **all** the sums be at the same time? The best possible largest distance is called $`D(n,k)`$, the *discrepancy*.

**An example you can check by hand.** Take the numbers 1 to 7 and groups of three. The average is 12. The arrangement

```math
1,\ 4,\ 7,\ 3,\ 2,\ 6,\ 5\qquad\text{(closed to a circle)}
```

has the sums 12, 14, 12, 11, 13, 12, 10. All are within 2 of 12. Nothing does better: leave out the number 1. The other six numbers form two groups of three neighbours with total 27, so one group has at least 14. Hence $`D(7,3)=2`$.

In 2002 Anstee, Ferguson and Griggs found a lower bound of this kind for all n and k without a common factor, and conjectured that it is the truth, or at most 1 away from it (Conjecture 14). **We confirm the conjecture for several infinite families. It is not settled in general.** Several parts of these families were known before, and [the table below](#the-families) says which.

**A hypothesis from 2010, now proved.** In a master's thesis in Belgrade, Milan Stefanović found by computer that for groups of eight the best distance is 2 whenever n leaves the remainder 3 or 5 on division by 8, up to n = 33. The thesis states it as a hypothesis for all such n > 16. [HYPOTHESIS-38.md](HYPOTHESIS-38.md) proves it on one page.

**What this does and does not say:**

1. **This is a partial result.** We have neither a proof nor a counterexample for the whole conjecture.
2. **The bound is meant after rounding** to the next value that a sum can really have. The authors use it in this way themselves (p. 6).
3. **For three pairs the conjecture uses up its allowance.** $`D(30,11)=D(34,13)=D(36,11)=5/2`$, exactly 1 above the rounded bound 3/2. This agrees with the conjecture. It rests on computer searches.
4. **Status:** see the next two notes.

> **Checking status (22 December 2026):** hand proofs, and exact integer computations for the rows of the table marked so. **Nothing is checked in Lean.** Written by one AI agent (OpenAI's GPT-6.3 Astra), then checked by one separate AI referee (Anthropic's Claude) with its own programs. The referee found one wrong statement, about the case c = 1 in the first row of the table, and asked for a fairer description of the rounding. Both are repaired here. HYPOTHESIS-38.md and KNOWN-CASES.md were written after that by another AI agent (Claude). A second AI referee (also Claude) then checked these two files completely and the table row by row, with its own programs. It found no error in the proofs. It asked for a correction in the list of open cases, for an earlier credit for n = 2k + 1, and for smaller changes, all made here. There has been no peer review, and no human expert has checked any of it.

> **Prior-work audit (22 December 2026): partly known.** A separate AI audit found earlier results inside almost every family. They are listed row by row below. For the remaining parts we found no earlier proof. **On GitHub one repository on this subject was read, clockface-ksums (see below). Later the same day GitHub was searched for the topic, in issue titles and texts and in the files of four public proof projects, with no further hit.** GitHub search does not cover everything. The audit could not compare the journal text of the source. We make no claim of priority.

## The source

Richard Anstee, Ron Ferguson and Jerrold R. Griggs, *Permutations with Low Discrepancy Consecutive k-sums*, Journal of Combinatorial Theory, Series A 100 (2002), 302–321 ([DOI](https://doi.org/10.1006/jcta.2002.3304), [authors' manuscript](https://people.math.sc.edu/griggs/disc.pdf)). Page numbers are the printed ones of the manuscript. [On p. 16](https://people.math.sc.edu/griggs/disc.pdf#page=18):

> **Conjecture 14** Let $`n,k`$ be given with $`\gcd(n,k)=1`$. Then the bound of Theorem 11 is exact in the cases either $`k`$ is even or both $`k`$ and $`n`$ are odd. In the case $`k`$ is odd and $`n`$ is even we believe the bound is off by at most 1.

**The bound.** Groups of k and groups of n − k have opposite deviations, so let $`2\le k<n/2`$. Let b be the smallest positive number such that $`bn`$ leaves the remainder 1 or k − 1 on division by k. Theorem 11 says $`D(n,k)\ge k/(2b)`$.

**The rounding.** If n is odd (and k has no common factor with it), $`D(n,k)`$ is a whole number. If n is even, it is a whole number plus 1/2. Let **B** be $`k/(2b)`$ rounded up to such a value. On p. 6 the authors get $`D(n,3)\le3/2`$ for even n and $`D(n,3)\le2`$ for odd n and note "that Theorem 11 shows that these are tight". There $`k/(2b)=3/2`$ in both cases, so they round. In this form the conjecture says:

```math
D(n,k)=B\ \text{ for odd }n,\qquad D(n,k)\le B+1\ \text{ for even }n .
```

**What stands.** Everything the authors prove. Nothing on this page contradicts their paper.

## The families

Let t be the smallest positive number such that $`tk`$ leaves the remainder 1 or n − 1 on division by n. Write $`n=2dt+c`$ with $`0<c<2t`$. Always $`\gcd(n,k)=1`$ and $`2\le k<n/2`$. The rows overlap. For example, Hypothesis 38 also lies in row 1. What one row lists as known is known in every other row too.

| Pairs (n, k) | What we prove | What was known before |
|---|---|---|
| **1.** 0 < c < t | The rounded conjecture: B for odd n, at most B + 1 for even n. [Hand proof](LOOPS.md) | c = 1 with n odd (Corollary 12 of the authors, which we use there). Lengths 2 and 3. Many single values |
| **2.** t < c < 2t and d ≥ 2 | At most B + 1. Exactly B if n is even and c > t + 1. For odd n this is **weaker** than the conjecture. [Hand proof](LOOPS.md) | Even k with n ≡ −1 (mod k), where Corollary 12 even gives B. Many single values |
| **3.** n ≡ ±1 (mod k) | Exactly B. [Hand proof](LOOPS.md#b-the-residues-one-away-from-a-multiple) | **All even k** (Corollary 12). **k = 3** (Theorems 4 and 11). By [short deductions](KNOWN-CASES.md) also **odd multiples of 3 with n even** and **n = 2k + 1**, both from the 2002 paper, and **n = k² + 1** with some multiples of k, from Yang and Zhang (2026). The remaining pairs with odd k are what we add |
| **4.** n odd. Let K = 2h be the even one of k and n − k, and s the smallest positive number with sn ≡ ±1 (mod K). Condition: h ≡ 1 (mod s), or s = 1 | Exactly B, which is h/s rounded up. [Hand proof](PROOF.md#3-a-family-with-unbounded-inverse-step-hand) | s = 1 (Corollary 12, and Corollary 6 for n = 2k + 1). **k = 8 with n ≡ ±3 (mod 8) was stated by Stefanović (2010) as Hypothesis 38** and checked there up to n = 33 |
| **5.** t ≤ 16 | The rounded conjecture. Exactly B except in three progressions, which start at the three pairs of point 3 above. [Lifting lemma](PROOF.md#4-a-reduction-to-two-ranges-per-inverse-step-hand) and exact computation | **At least 155 of the 316 base values** ([count](KNOWN-CASES.md#4-the-base-table-for-t--16)). We found no earlier version of the lemma that extends them to all n |
| **6.** b ≤ 4, with n even, or with n and k odd and k ≡ 1 (mod 2b). This includes all n prime to k for k = 5 and k = 9 | The rounded conjecture. [Reduction by hand and exact computation](AFFINE.md) | For k = 5 Stefanović (2010, p. 31) prints a formula that fits all values up to n = 37. For k = 9, even n ≡ ±1 (mod 9) follows from the 2002 paper |

**About length 5.** The formula of the thesis agrees with B for all n prime to 5. We prove it for odd n and for even n ≡ ±1 (mod 5). **For even n ≡ ±2 (mod 5) we do not prove it in full:** it says 3/2, and we get 3/2 or 5/2, with 3/2 certain up to n = 38.

**The three exact minima.** We found no earlier source for $`D(30,11)=D(34,13)=D(36,11)=5/2`$. The published table that covers n ≤ 40 leaves these pairs out.

**How the proofs work.** Read the circle in steps of k instead of one by one. Then the deviations of the k-sums form a circular word, and the numbers 1 to n, each minus their mean, reappear as the sums of t neighbours in this word. So one can design small deviations first. For the families we use lists that rise by 3 and by 2 and then fall, as the authors do, or that rise through the odd numbers and fall through the even ones. The lifting lemma inserts new pieces into a word for n and gives one for n + 4t. This reduces everything to $`2t<n\le6t`$ for each t.

## What is ours and what is not

**Not ours:**

- **Anstee, Ferguson and Griggs (2002):** the problem in this form, the conjecture, Theorem 11 and the loop argument behind it, which is half of our reformulation, Corollaries 6 and 12, Proposition 5, and the shapes of the lists (Theorems 9 and 13).
- **Milan Stefanović (2010),** *Permutacije sa malom varijacijom suma k uzastopnih članova*, master's thesis, Belgrade ([record](http://elibrary.matf.bg.ac.rs/handle/123456789/421)): Hypothesis 38 (p. 43), the formula for length 5 (p. 31) and many computed values.
- **Milan Stefanović and Miodrag Živković (2015),** [*Permutations with Constrained Consecutive k-sums*](http://ipsitransactions.org/journals/papers/tir/2015jan/tir2015jan.pdf): the last case of k = 3, n = 6t + 3, which has a common factor and is outside our families.
- **Milena Bogdanović, Zoran Maksimović, Ana Simić and Jelisavka Milošević (2017),** [YUJOR 27, 125–132](https://doi.org/10.2298/YJOR160104005B): 88 values for n ≤ 40.
- **Yaoran Yang and Yutong Zhang (2026),** [Mathematics 14, 1252](https://doi.org/10.3390/math14081252): the smallest range for n = 2k + 1 and n = k² + 1. This settles our problem there (for n = 2k + 1 the 2002 paper already does), because for n ≡ 1 (mod k) a smallest range k forces the sums to lie symmetrically around the mean ([derivation](KNOWN-CASES.md#2-the-results-of-yang-and-zhang-on-the-range), which also treats odd k in n = 2k + 1).
- **Akihiro Higashitani and Kazuki Kurimoto,** [arXiv:1801.00416](https://arxiv.org/abs/1801.00416): the *one-sided* problem, where only sums above the mean count, for n ≡ ±1 (mod k). In the 243 cases that the audit evaluated, their arrangements are not optimal for both sides.

**Related and different: one-sided bounds of Victor Nidal Bassem Nagib.** The public repository [clockface-ksums](https://github.com/victornagib2/clockface-ksums) (30 October 2026) gives lower bounds for the one-sided optimum: for odd k, at least 2 if n is odd and n > (k + 3)·gcd(n, k), and at least 3/2 if n is even and not 2k. It also gives exact values for n = mk. A one-sided lower bound is also a lower bound for D, so we compared ([details](KNOWN-CASES.md#3-one-sided-bounds)):

- **Lower bounds.** For our pairs with k ≥ 3 these bounds imply $`D\ge2`$, respectively $`D\ge3/2`$. This is never more than B, so it gives nothing beyond Theorem 11. Where B is 2 or 3/2, for example in Hypothesis 38, it is a second source for the lower half of our exact values. The arrangements are still needed for the upper half.
- **The three minima 5/2 are not implied.** At (30, 11), (34, 13) and (36, 11) the bound gives 3/2. No one-sided bound can give more, because we have arrangements there in which no sum is more than 3/2 above the mean ([one_sided.py](one_sided.py)).

We cite the repository as the audit describes it, and have not checked its proofs.

**Ours, as far as the audit found:**

- row 1 and row 2 outside the known cases;
- row 3 for the pairs with odd k that are not listed as known;
- row 4 for s ≥ 3, including the proof of Hypothesis 38;
- the lifting lemma, the other half of the reformulation, and with them row 5 for all n;
- row 6 outside the known cases;
- the three exact minima.

## What stays open

- **Odd n with c > t,** outside rows 3 to 6: is it B? For d ≥ 2 we know that it is B or B + 1. For d = 1, that is 3t < n < 4t, we do not even have the bound B + 1. The smallest such pair is (53, 25).
- **Even n with 3t < n < 4t,** outside rows 3 to 6: is it at most B + 1?
- **The three progressions** from the exceptional pairs. Beyond the first pair of each we only know that the value is B or B + 1.
- **Length 5 with even n ≡ ±2 (mod 5)** beyond n = 38, see above.

## Check it yourself

```sh
sh check.sh        # a few seconds, needs Python 3.9 and g++
sh check.sh all    # also the referee's programs, about half a minute,
                   # needs NumPy as well
```

Set `PYTHON` and `CXX` to choose an interpreter and a compiler. Rows 1 to 4 rest on the hand proofs, and the programs only test them. Rows 5 and 6 and the three minima need the computations.

| Program | What it does |
|---|---|
| [example.py](example.py) | The example above, and the one for n = 19, k = 8 ([example.out](example.out)) |
| [hypothesis38.py](hypothesis38.py) | The arrangement for groups of eight, for 1,000 sizes up to 4005 ([hypothesis38.out](hypothesis38.out)) |
| [verify.py](verify.py) | Row 5: all 316 arrangements in [seeds.txt](seeds.txt), each lifted twice. The construction of row 4 on all 4,041 pairs with odd n up to 201, also where the condition of row 4 fails and it misses B. All pairs up to n = 9 by trying everything ([verify.out](verify.out)) |
| [loops.py](loops.py) | Rows 1 to 3 on 2,770 and 490 pairs ([loops.out](loops.out)) |
| [affine.py](affine.py) | Row 6: the finite computation that the proof needs ([affine.out](affine.out)) |
| [exclude.cpp](exclude.cpp), [path.cpp](path.cpp) | Two different searches showing that 3/2 is impossible at (30, 11), (34, 13) and (36, 11) ([exclude.out](exclude.out), [path.out](path.out)) |
| [one_sided.py](one_sided.py) | The comparison with the one-sided bounds ([one_sided.out](one_sided.out)) |
| [known.py](known.py) | The count of 155 known base values ([known.out](known.out)) |
| [audit/optimum.cpp](audit/optimum.cpp) (written by the referee, like all programs in `audit/`) | $`D(n,k)`$ from the definition for all 19 pairs with n ≤ 14. All equal B ([optimum.out](audit/optimum.out)) |
| [audit/certificates.py](audit/certificates.py) | The 316 arrangements again, each lifted three times ([certificates.out](audit/certificates.out)) |
| [audit/families.py](audit/families.py) | Rows 1 to 4 for n ≤ 130. It lists the 216 pairs with c = 1 and n odd, where the construction gives only B + 1 and Corollary 12 is used instead ([families.out](audit/families.out)) |
| [audit/residues.py](audit/residues.py) | Row 6 by direct addition ([residues.out](audit/residues.out)) |
| [audit/words.cpp](audit/words.cpp) | A third search that excludes 3/2 at the three pairs ([words.out](audit/words.out)) |

The file [audit/windows.py](audit/windows.py) has the referee's common functions.

**Fixes applied.** After the referee's report: the value of B for c = 1 is corrected and the case is taken from Corollary 12, and the program now tests it. The conjecture is stated with the rounding that the authors use. After the audit: the known part of each row, the credits to the thesis and to Yang and Zhang, and the comparison with the one-sided bounds were added. An earlier version of our notes said that a bound on the range need not place the sums symmetrically around the mean. For n ≡ 1 (mod k) at the smallest possible range it must, and this is corrected. After the second referee's report: the open case 3t < n < 4t for odd n is stated, n = 2k + 1 is credited to the 2002 paper, and the one-sided consequence of Theorem 11 is added.

## Not checked

- The journal text of the 2002 paper. We compared the statements and page numbers with the authors' manuscript.
- The proofs in the cited papers. From the thesis we read the definitions, pp. 31 and 36 and Hypothesis 38 in the original Serbian.
- The repository clockface-ksums and its proofs.
- Computed values in the thesis one by one. The count of 155 uses the ranges it states.
- The audit covers what was public and findable on 22 December 2026. GitHub was searched, and only the repository named above was read. It could not obtain Keith Morris's thesis (South Carolina, 2000) on the one-sided problem. Recent or unindexed work may be missing.

## Use of AI

The proofs in PROOF.md, LOOPS.md and AFFINE.md and the programs `verify.py`, `loops.py`, `affine.py`, `exclude.cpp` and `path.cpp` were written by an AI system (OpenAI's GPT-6.3 Astra). The programs in `audit/` were written by the AI referee (Anthropic's Claude), and the prior-work audit was also done by Claude. Another Claude agent compared the statements with the sources, applied the fixes and wrote this page, HYPOTHESIS-38.md, KNOWN-CASES.md, the other programs and `check.sh`. That agent also renamed the referee's programs and changed a few comments and labels in them. The work was directed by Finnegan Norris. Please cite Anstee, Ferguson and Griggs for the problem, the conjecture and the lower bound, and Stefanović for Hypothesis 38.
