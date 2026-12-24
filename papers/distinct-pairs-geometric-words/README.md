# How many different neighbours are there in a random word?

## In short

Toss a coin until heads comes up and write down the number of tosses. Do this again and again. You get a random word of numbers, for example

**1 2 1 1 3 1 2 1**

Look at the neighbours: 12, 21, 11, 13, 31, 12, 21. The pair 12 occurs twice, and so does 21. If we count each pair only once, there are five: one pair of **equal** neighbours (11) and four pairs of **different** neighbours (12, 21, 13, 31).

How do these two counts behave for a very long word? Small numbers are frequent, so their pairs all occur. Pairs of large numbers are rare. The outcome is decided by the pairs in between, which may or may not occur. G. Louchard, W. Schachinger and M. D. Ward studied this in 2023, for a coin with any probability p of heads. The averages were known from a paper of Archibald and others (2021). Louchard, Schachinger and Ward found the variances, and they stated four conjectures. **We prove the four conjectures.**

- **Different neighbours:** the count follows the bell curve more and more closely as the word grows. But this is slow: the variance only grows like the logarithm of the length n.
- **Equal neighbours:** the count behaves as if the pairs 11, 22, 33, … occurred independently of each other.
- **Pairs without a common letter**, such as 12, 35 and 44: they occur almost independently. The error is at most a constant divided by n.

![Two graphs of the variance of the number of distinct pairs of different neighbours against the length n from 100 to 100 million, on a logarithmic scale. For p = 1/2 the curve approaches a straight line. For p = 9/10 it swings around a straight line, and the swings grow](figure/variance.svg)

*The variance of the number of distinct pairs of different neighbours. Solid: exact values. Dashed: the formula of Louchard, Schachinger and Ward without its periodic terms.*

**Status.** Draft. The proofs are by hand. They were checked by separate AI sessions, some parts by one reader only. No peer review, no human expert. Details are [below](#status).

## The results

The letters are independent, and the letter i has the probability p·qⁱ⁻¹ with q = 1 − p. Let X₁ be the number of distinct pairs of equal neighbours in a word of length n, and X₃ the number of distinct pairs of different neighbours. Here p is fixed, and constants may depend on p.

| Conjecture | Theorem in the paper |
|---|---|
| **4.14:** X₃ is asymptotically Gaussian | (X₃ − E X₃)/√Var X₃ tends to the normal law N(0,1). The distance (Kolmogorov) is at most C·(ln ln n)²/√ln n and at least c/√ln n. The same for X₁ + X₃ |
| **3.1** and **3.4:** X₁ is close to a sum ξ of independent variables | The total variation distance of X₁ and ξ is at most C·(ln n)^(3/2)/√n. The differences of all absolute and signed central moments tend to 0. So Theorems 3.2 and 3.5 of the source hold without a condition |
| **4.12:** pairs with disjoint letter sets are asymptotically independent | For k such pairs, joint probability minus product is at most C(k)/n in size, for every law of the letters. The exact term of order 1/n is given, and so the order 1/n is best possible |

**Three remarks on the source.**

- The printed Conjecture 4.14 gives no centring and no scale. That we use the mean and the true standard deviation is our reading.
- Conjecture 3.4 is printed for a fixed number t. Then both probabilities tend to 0. The limit law in the source (Theorem 3.5) needs the statement uniformly in t, and this is what we prove.
- A side remark on p. 31 of the source gives (ln 2/ln²q)·ln n as the leading term of a variance. The formula (2) there is right and has one more term of the same order, which is periodic in ln n. It vanishes only if q = 2^(−1/m) with an integer m, for example for p = 1/2. In the picture one sees it for p = 9/10. No theorem of the source depends on the remark.

## An example by hand

Take words of length n = 3 for p = 1/2, and the pairs 12 and 21. The letter 1 has the probability 1/2 and the letter 2 has 1/4.

- 12 occurs at one of two places, never at both: probability 2 · 1/8 = **1/4**. The same for 21.
- Both occur only in the words 121 and 212: 1/16 + 1/32 = **3/32**.
- If they were independent, this would be 1/4 · 1/4 = 2/32.

So pairs with a common letter help or disturb each other. For frequent letters this never goes away, however long the word is. That is the difficulty of Conjecture 4.14.

## How the proofs work

1. **Few pairs have a frequent letter.** Fix one letter i and look at the row of pairs (i,1), (i,2), (i,3), … For small partners nearly all pairs occur, for large partners nearly none. So each row changes the count only by a bounded amount. We take away about ln ln n rows. This costs little against √ln n, and no independence is needed.
2. **The other pairs are nearly independent.** This is a bound of Chen–Stein type. The paper proves it in full, on less than a page.
3. A sum of many independent yes/no variables is nearly normal. This gives 4.14. Conjectures 3.1 and 3.4 follow from the same two steps.
4. **For 4.12** there is a simple generating function. It is a case of formula (44) of the source.

The authors' own heuristic argument for 4.14 has the right picture. The proof follows it and adds the control of the dependent pairs.

## Files

| Path | Contents |
|---|---|
| [paper/paper.pdf](paper/paper.pdf) | The draft paper, 9 pages. **Start here.** Section 1 has the results, Section 3 the proof of 4.14, Section 5 of 3.1 and 3.4, Section 6 of 4.12 |
| [check/check.py](check/check.py) | Tests of the formulas and statements, each one also with a planted error |
| [check/pairs.py](check/pairs.py) | Exact mean and variance of X₃ |
| [check/logs/check.log](check/logs/check.log) | Stored output, with the numbers quoted in the paper |
| [figure/figure.py](figure/figure.py) | Draws the picture |

## Check it yourself

```sh
sh check/run.sh        # about 10 seconds, should end with ALL CHECKS PASS
cd paper && tectonic -X compile paper.tex
```

This needs Python 3.9 or later and no packages. The variable `PYTHON` selects the Python program. **The proofs do not depend on any program.** The tests include all words of length up to 6 over four letters, with exact fractions.

## What is still open

- The exact speed of convergence for X₃, between 1/√ln n and (ln ln n)²/√ln n.
- For X₁ the computed distances look like a constant times 1/√n. The factor (ln n)^(3/2) may be unnecessary.
- How the constants depend on p. For X₃ they get worse both when p tends to 0 and when p tends to 1.

## Credit and prior work

- **The conjectures, the variances, and much of what is used here for comparison:** G. Louchard, W. Schachinger, M. D. Ward, *The number of distinct adjacent pairs in geometrically distributed words: a probabilistic and combinatorial analysis*, Discrete Math. Theor. Comput. Sci. 25:2 (2023), [doi 10.46298/dmtcs.9293](https://doi.org/10.46298/dmtcs.9293), [arXiv:2203.14773](https://arxiv.org/abs/2203.14773). Their Theorem 2.2 is the case of equal letters of 4.12. Together with their Lemma 4.3 it is already close to Conjectures 3.1 and 3.4.
- **The averages:** M. Archibald, A. Blecher, C. Brennan, A. Knopfmacher, S. Wagner, M. Ward, Discrete Math. Theor. Comput. Sci. 22:4 (2021).
- **The method of step 2:** R. Arratia, L. Goldstein, L. Gordon, Ann. Probab. 17 (1989), 9–25, whose theorem could be used instead, and A. D. Barbour, J. Appl. Probab. 25A (1988), 175–184.

**The longer first version of the source** (arXiv 2203.14773, version 1, Section 4.7) has first steps towards Conjecture 4.14. They treat all pairs as independent and end with another conjecture, that the corrections stay bounded. Our proof goes a different way.

**What we have not read:**

- The proofs in the paper of Archibald et al. We know it mainly through the source.
- The papers of Arratia, Goldstein and Gordon and of Barbour are quoted from memory. No proof depends on them.

**What the searches found.** On 23 December 2026 DataCite, zbMATH and the web were searched, with few queries, one of which failed. No proof of the four conjectures was found. arXiv was searched with one query only. Crossref, MathSciNet and lists of papers that cite the source were not searched. If you know of earlier work, please open an issue.

## Status

- **Conjectures 3.1 and 3.4** were proved first. A separate AI session refereed this proof, corrected it, and gave the rate.
- **Conjectures 4.14 and 4.12** were proved by that referee. A second AI session refereed both proofs with its own programs, found no gap, and asked for small corrections, which are included.
- **These parts have had fewer readers.** The second referee proposed four additions: the full proof of the Chen–Stein bound, the explicit centring and variance, the speed of convergence in 4.14, and the exact term of order 1/n in 4.12. Each was proved again line by line when the paper was written. The speed of convergence for X₁ + X₃ was added then, and two proofs were shortened: the bound for one row (Lemma 4) and the moments in Theorem 2. Apart from the writer, only the third referee (next point) has read these parts in their present form.
- **The text of the paper** was refereed line by line by a third AI session, with its own programs. It found no gap and asked for small corrections, which are included.
- **Not in Lean.** No peer review, and no human expert has checked this work.

## Use of AI

The proofs, the programs, the refereeing, the search for prior work and the writing were done by Claude models (Anthropic).

## Cite

See [CITATION.cff](CITATION.cff). Please also cite Louchard, Schachinger and Ward for the conjectures.

## Licence

Code, figure files and logs: Apache 2.0 ([LICENSE](LICENSE)). Paper: CC BY 4.0 ([LICENSE-paper](LICENSE-paper)).
