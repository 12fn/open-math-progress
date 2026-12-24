# Alternating power towers: is the one with the larger number at the bottom smaller in the end?

**In short.** Take two numbers 1 < a < b. Build one tower of powers that begins with a, and one that begins with b, always alternating: a, a^b, a^(b^a), … and b, b^a, b^(a^b), …. Which one is larger at the same height? S. Manyama (2011) proved that the b-tower is larger at every odd height. At an even height the b-tower can be larger too, if b is close to a, but the a-tower is larger if b is large. Manyama conjectured that the value of b where this changes comes down to a as the height grows, for every a > 1. **This is false for 1 < a < e^(1/e) = 1.4447, and true for a ≥ e^(1/e).**

- **One example is enough, and it needs almost no calculation.** For a = 1.1 and b = 2 the b-tower is larger at every height. So for a = 1.1 the value of b where the order changes is above 2 at every even height, and it never comes near 1.1.
- **The true limit is known exactly.** Write a = exp(u e^(−1/u)) with 0 < u < 1. Then the change tends to β(a) = exp(e^(−u)/u), and this is always larger than a. For a = 1.1 it is 2.74975.
- **For a ≥ e^(1/e) the conjecture is right:** for each b > a the a-tower is larger at all large even heights.

![The pairs (a, b) with a from 1 to 1.7 and b from 1 to 6. Between the line b = a and a falling curve beta(a), which meets the line at 1.4447, the a-tower is smaller at every height. Above, the order is reversed at all large even heights. Four thin curves show where the order changes for the heights 4, 6, 10 and 20; left of 1.4447 they come down to beta(a), not to the line, and right of it they come down to the line.](picture.svg)

> **Status (24 December 2026):** settled, false for 1 < a < e^(1/e) and true for a ≥ e^(1/e). Proved by hand ([PROOF.md](PROOF.md)), and the whole theorem is also **proved in Lean 4** ([lean/](lean/)), so a computer has checked every step. The conjecture was found to be false, with the exact limit, by one AI session. Another AI session (both are Claude models) checked the statement in the paper and every step of the proof, wrote the Lean proof and this page. A further AI session (also a Claude model), which had no part in that work, refereed the page on 24 December 2026. It derived every step again, compiled the Lean proof and compared its definitions with the paper. It found no error in the theorem or its proof, and corrected some details of this page. Its own program gave the same numbers for the table below. No human expert has checked the page. We found no earlier answer in the places searched, but one paper with a close title could not be read, see [prior work](#prior-work).

## An example for a pocket calculator

Take a = 1.1 and b = 2. Begin with the pair (1.1, 2). In each step the new pair is

(1.1 to the power of the second number, 2 to the power of the first number).

| height n | tower with 1.1 at the bottom | tower with 2 at the bottom |
|---|---|---|
| 1 | 1.1 | 2 |
| 2 | 1.1² = 1.21 | 2^1.1 = 2.1435 |
| 3 | 1.1^2.1435 = 1.2267 | 2^1.21 = 2.3134 |
| 4 | 1.2467 | 2.3403 |
| 5 | 1.2499 | 2.3730 |
| 6 | 1.2538 | 2.3782 |
| 10 | 1.2555 | 2.3872 |

The numbers settle down, and the second one stays larger. **Here is why this never changes.** Suppose that at some height the first number is at most 1.5 and the second at most 3. Then in the next step

- the first number is at most 1.1³ = 1.331, which is less than 1.5;
- the second number is at most 2^1.5 = √8, which is less than √9 = 3.

At the beginning we have 1.1 and 2. So the first number is at most 1.5 at every height. The second number is at least 2, because 2 to a power larger than 1 is larger than 2. So the second tower is always the larger one.

Now take b = 2.8 instead. The first tower is again smaller at the heights 1 to 37. But at height 38 it is about 3142, and the second one is only about 344. From then on it is larger at every even height.

For large numbers the order changes early. With a = 2 and b = 3 we have 2³ = 8 < 9 = 3² at height 2, but 2^(3^8) is much larger than 3^(2^9) at height 4.

## What was asked

**Seiichi Manyama**, *On the inequality with power-exponential function*, The Australian Journal of Mathematical Analysis and Applications 8 (2011), no. 1, Article 12, 3 pages, [free PDF](https://ajmaa.org/searchroot/files/pdf/v8n1/v8i1p12.pdf). The starting point is a problem in Crux Mathematicorum (1998), which asks for the larger one of the two towers of height six with the numbers 2 and 3. Definition 1.1 takes positive numbers a < b and puts a₁ = a, b₁ = b, a_{n+1} = a^(b_n), b_{n+1} = b^(a_n). Theorem 2.1 says for a > 1

b_{2m}/a_{2m} < b_{2m−1}/a_{2m−1} < b_{2m+1}/a_{2m+1}.

Section 3 has two conjectures. The first one, with ⋚ for the three stacked signs <, =, >:

> "Conjecture 3.1. If n is an even number and 1 < a, there is only one real ε_{a,n} such that b ⋚ a + ε_{a,n} ⟺ a_n ⋚ b_n."

The author then notes that a_{2m+2} < b_{2m+2} implies a_{2m} < b_{2m}, and goes on:

> "If Conjecture 3.1 is true, ε_{a,2m} ≥ ε_{a,2m+2}. So there exists α = lim_{m→∞} ε_{a,2m}.
> Conjecture 3.2. If 1 < a, then lim_{m→∞} ε_{a,2m} = 0."

So a + ε_{a,n} is the value of b where the order changes at height n. If the a-tower is larger for every b > a, then ε_{a,n} = 0. This happens for example for n = 2 and a ≥ e. This page is about Conjecture 3.2. As in the definition, b is larger than a.

## The answer

For 0 < u < 1 let a = exp(u e^(−1/u)). This gives every a between 1 and e^(1/e) exactly once. Put β(a) = exp(e^(−u)/u).

**Theorem.**

1. If 1 < a < e^(1/e), then β(a) > a, and for a < b ≤ β(a) we have a_n < b_n for every n.
2. If 1 < a < e^(1/e) and b > β(a), then a_n > b_n for all large even n.
3. If a ≥ e^(1/e) and b > a, then a_n > b_n for all large even n.

So the limit in Conjecture 3.2 is β(a) − a for a < e^(1/e), and 0 for a ≥ e^(1/e). We do not prove Conjecture 3.1, and the theorem does not need it. Without it one can say this. For even n look at all b > a for which the b-tower is not larger at height n. Let T_n be the lower end of this set of numbers, that is, the largest number that is not above any of them. Then T_n tends to β(a) for a < e^(1/e), and to a for a ≥ e^(1/e).

**The idea of the proof.** For b ≤ β(a) neither tower grows beyond a fixed number. So the a-tower settles down to a number x and the b-tower to a number y, with x = a^y and y = b^x. If x ≥ y, then a^y < b^y ≤ b^x, so x < y, a contradiction. So the b-tower is larger in the limit. By Manyama's remark, a reversal at some even height would stay for ever, so there is none. For b > β(a) both towers grow without bound. If there were no reversal, the ratio b_n/a_n would come close to log b/log a, and the distance would be about a constant divided by a_n. By Theorem 2.1 this distance grows from each odd n to n + 1. So a_{n+1} could not be much larger than a_n. But a_{n+1} is an exponential of b_n > a_n.

Values of b where the order changes (rounded; [check.py](check.py) encloses each change with certified bounds):

| a | n = 2 | n = 4 | n = 6 | n = 10 | n = 20 | n = 100 | n = 1000 | limit β(a) |
|---|---|---|---|---|---|---|---|---|
| 1.1 | 43.558 | 7.0788 | 4.4802 | 3.3739 | 2.9175 | 2.7573 | 2.7498 | 2.74975 |
| 1.2 | 19.576 | 4.1955 | 2.8759 | 2.2898 | 2.0429 | 1.9556 | 1.9515 | 1.95143 |
| 1.4 | 9.2614 | 2.6548 | 1.9827 | 1.6744 | 1.5429 | 1.4962 | 1.4940 | 1.49397 |

## What is known and what is added

- **From the source:** the question, Theorem 2.1, and the remark that a reversal at an even height stays. The proof uses both, and proves both again.
- **Classical:** for which pairs (a, b) such towers converge. For one number, a = b, the answer e^(−e) ≤ a ≤ e^(1/e) was known to Euler. D. F. Barrow (*Infinite exponentials*, Amer. Math. Monthly 43 (1936), 150–160) treated towers with different numbers. For two alternating numbers, M. Creutz and R. M. Sternheimer (Fibonacci Quarterly 18 (1980) and 19 (1981)) had a partial answer, and **I. N. Baker and P. J. Rippon** the complete one: *A note on infinite exponentials*, Fibonacci Quarterly 23 (1985), 106–112, [free PDF](https://www.fq.math.ca/Scanned/23-2/baker.pdf). The towers converge exactly if log a = s e^(−t) and log b = t e^(−s) for exactly one pair (s, t) with |st| ≤ 1 (log is the natural logarithm). For a, b > 1 the boundary is st = 1, and this is our curve β(a) with s = u, t = 1/u. We have read this paper. It does not compare the two towers with each other. A. P. Bulanov (*Infinite iterated power with alternating coefficients*, Sbornik: Mathematics 192 (2001), 1589–1620) also treats towers with two alternating numbers, written as powers of one complex number. By its review in zbMATH, which is all we have read of it, the subject is again the convergence. Euler's result and the papers of Barrow and of Creutz and Sternheimer are quoted here from it.
- **Not found elsewhere** (with the gap named under [prior work](#prior-work))**:** the link between this boundary and the order of the two towers, that is, the theorem above.
- **Not answered:** Conjecture 3.1. We tried 40 values of a from 1.04 to 2.6, eight even heights up to 100, and 72 values of b for each, with ordinary rounded computer numbers. The order never changed more than once. This is no proof, and the scan is not part of check.py.

This is a small, elementary answer to a question at the end of a short note.

## Prior work

**The search (24 December 2026).** We found no earlier answer in these places:

- the PDF of the source, read in full, and the paper of Baker and Rippon;
- zbMATH: the titles with "infinite exponentials", "hyperpower", "tetration", "power towers" and "iterated powers", and papers on inequalities with "power-exponential" (40 of 45 records looked at). Judged by titles and reviews, the later papers on such inequalities deal with sums like a^(2b) + b^(2a). For one of them, M. Miyagi and Y. Nishizawa, *Proof of an open inequality with double power-exponential functions* (2013), no review was shown, and we know only the title;
- DataCite: records with Manyama as author (none), and records on power towers, infinite exponentials, iterated exponentials, hyperpowers and power-exponential inequalities, judged mostly by their titles;
- OpenCitations: the eight papers listed as citing Baker and Rippon and the two that cite the first paper of Creutz and Sternheimer, by title. The paper of Manyama has no DOI, so papers that cite it cannot be found in this way;
- one extended web search for the comparison of such towers and for papers that cite the source;
- our own list of results, and public lists of recent proofs made with AI.

**One paper that we could not read.** Karol Gryszka, *How to compare power towers?*, Lithuanian Mathematical Journal 62 (2022), 192–206, [doi:10.1007/s10986-022-09562-z](https://doi.org/10.1007/s10986-022-09562-z). The title is close to our subject. We had access only to the title, the keywords ("power tower, tetration, iterated exponentiation, large numbers") and the list of nine references. This list has neither Manyama nor Baker and Rippon. So we do not know whether the paper compares alternating towers. Whoever can open it should look.

**Not searched:** Crossref, GitHub, and arXiv by its own search. The zbMATH queries for the title words "iterated exponentials", "infinite exponential" (singular) and "exponentials reiterated", and for the papers of Manyama, failed.

## Checking

```sh
sh check.sh                                  # about two seconds, needs Python 3.9
FC=/path/to/project sh lean/check.sh         # less than a minute, needs Lean 4.33.1 with Mathlib
```

[check.py](check.py) uses only standard Python. It works with intervals of 60 digits that are rounded outward in every step, so rounding cannot decide anything. It checks the example, Theorem 2.1 on a grid, the values of β(a), and the table ([check.out](check.out)). At the end, seven false statements must be recognised as false ("planted errors" in the output). [picture.py](picture.py) draws the picture. The folder [lean/](lean/) has the proof of the whole theorem in Lean 4 with Mathlib, without gaps (`sorry`) and with the three standard axioms only. The table is not in Lean.

## Use of AI

The answer, the proofs, the Lean file, the programs, the picture, the search, the referee report and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite Manyama for the question, and Baker and Rippon for the region of convergence.
