# Loaded dice that add up like fair dice: twelve sides are always enough

**In short.** Can several dice all be loaded, while their sum behaves exactly like the sum of fair dice? E. Behrends (1999) showed that r loaded dice with k sides can do this if k ≥ 16(r − 1) (for three dice: 32 or more sides), and wrote that the smaller numbers of sides must be examined one by one with a computer. **The exact answer hardly depends on r.**

- **It works for every number of dice r ≥ 2 if the dice have 12 or more sides.** The bound does not grow with r.
- **Dice with 10 sides work exactly if r is even.**
- **Dice with at most 9 sides, or with 11 sides, never work.** There all the dice must be fair, for every r.

![Top: two loaded dice with twelve sides. The first shows 1, 3, 4, 6, 7, 9, 10, 12 with probability 1/8 each. The second has the probabilities 1/18 and 2/18. Middle: their sum has the probabilities 1/144, 2/144, up to 12/144 and back, as for two fair dice. Bottom: the numbers of sides that work, for an even and for an odd number of dice.](picture.svg)

> **Status (24 December 2026):** settled for all r and k, with a proof by hand ([PROOF.md](PROOF.md)). The whole theorem and the two examples with twelve sides are also **proved in Lean 4** ([lean/](lean/)), so a computer has checked every step of a proof; the directing session compared the definitions in Lean with this page. A first AI session found the answer and a part of the proof. Another AI session found the proof for all cases and wrote this page. A program with exact arithmetic confirms the examples, the small cases and the tables of the proof. A further AI session (also a Claude model) refereed the proof and this page on 24 December 2026. It proved every step again and found no wrong step in the proof of the theorem. Its corrections are included, among them a wrong side remark and two unclear statements of the result. Its own program, written before it read ours, went through all possible dice with 3 to 14 sides for up to five dice and agrees. No human expert has checked the proof. For two dice (r = 2) the answer was known. For more dice we found no earlier answer in the places searched, see [prior work](#prior-work).

## An example to check by hand

Take two dice with the sides 1 to 12.

| side | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| first die, in 8ths | 1 | 0 | 1 | 1 | 0 | 1 | 1 | 0 | 1 | 1 | 0 | 1 |
| second die, in 18ths | 1 | 2 | 2 | 1 | 1 | 2 | 2 | 1 | 1 | 2 | 2 | 1 |
| fair die, in 12ths | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 |

The first die never shows 2, 5, 8 or 11. Still, nobody who sees only the sums can notice it. The products of the weights are in 144ths, because 8 · 18 = 144 = 12 · 12.

- Sum 2 is only 1 + 1, with the weight 1 · 1 = **1**.
- Sum 3 is 1 + 2 or 2 + 1, with 1 · 2 + 0 · 1 = **2**.
- Sum 4 is 1 + 3, 2 + 2 or 3 + 1, with 1 · 2 + 0 · 2 + 1 · 1 = **3**.
- Sum 13 has all twelve sides of the first die. The sides that occur meet the weights 1, 2, 1, 2, 2, 1, 2, 1 of the second die, together **12**.

Two fair dice give the same 1, 2, 3, …, 12, …, 3, 2, 1.

**Three dice.** These three loaded dice give the sum of three fair dice with twelve sides (6 · 18 · 16 = 12³):

| side | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| in 6ths | 1 | 0 | 0 | 1 | 1 | 0 | 0 | 1 | 1 | 0 | 0 | 1 |
| in 18ths | 1 | 2 | 2 | 1 | 1 | 2 | 2 | 1 | 1 | 2 | 2 | 1 |
| in 16ths | 1 | 1 | 2 | 2 | 1 | 1 | 1 | 1 | 2 | 2 | 1 | 1 |

**Ten sides.** Here √5 is needed. The numbers are the same for the sides s and 11 − s:

| side | 1, 10 | 2, 9 | 3, 8 | 4, 7 | 5, 6 |
|---|---|---|---|---|---|
| first die | (5 − √5)/20 = 0.1382 | 0 | √5/10 = 0.2236 | 0 | (5 − √5)/20 = 0.1382 |
| second die | (5 + √5)/100 = 0.0724 | (5 + √5)/50 = 0.1447 | 1/10 | (5 − √5)/50 = 0.0553 | (15 − √5)/100 = 0.1276 |

## What was asked

**Ehrhard Behrends**, *Über das Fälschen von Würfeln*, Elemente der Mathematik 54 (1999), 15–29, [doi:10.1007/s000170050051](https://doi.org/10.1007/s000170050051). On page 28, about r dice with k sides:

> „Etwas präziser ausgedrückt heißt das: Zu jedem r gibt es ein K_r, so daß sich für jedes k ≥ K_r Summen von r echt gefälschten Würfeln wie Summen fairer Würfel verhalten können. Der Beweis liefert noch, daß K_r als (r − 1)16 gewählt werden kann. Die verbleibenden k in {1, …, K_r − 1} müssen mit Computerhilfe jeweils gesondert untersucht werden."

In English: "Put a little more precisely, this means: for each r there is a K_r such that for every k ≥ K_r sums of r genuinely loaded dice can behave like sums of fair dice. The proof also shows that K_r can be chosen as (r − 1)16. The remaining k in {1, …, K_r − 1} must each be examined separately with the help of a computer."

What the words mean in the paper:

- A die may have sides with probability 0, and the dice may differ from each other.
- The paper mentions two versions. In the first one, not all dice are fair. In the second one, which the author calls slightly stricter, no die is fair. We read "genuinely loaded" as the second version, and we answer both.
- The author adds that for "small" k only the trivial solution exists. The paper does not say which k are small, and it gives no table for r ≥ 3.

## The answer

**Theorem.** Let r ≥ 2.

1. There are r loaded dice with k sides whose sum has the same law as the sum of r fair dice, that is, every sum has the same probability if and only if k ≥ 12, or k = 10 and r is even. So the smallest possible K_r is 12 for every r.
2. If only at least one of the dice must be loaded, the condition is k = 10 or k ≥ 12.
3. If all r dice must be loaded and every side of every die must have a positive probability, the condition is k ≥ 13, or k = 12 and r is even. (If only at least one die must be loaded, it is k ≥ 12.)

**Why it is true.** Write a die as the polynomial p₁ + p₂x + … + p_k x^(k−1). Adding dice means multiplying polynomials. A fair die is, up to a factor, 1 + x + … + x^(k−1). This is a product of simple quadratic factors q₁, q₂, …, one for each pair of complex zeros that are mirror images of each other. (For even k there is also a factor 1 + x, which every die must have once.) Loaded dice with the right sum come from dealing these factors out in another way. The only difficulty is that no coefficient may be negative.

- **Many sides.** Replace the factor q_j of a fair die by q_i. For i > j all coefficients stay positive. For i < j one comparison of two cosines is enough: they stay ≥ 0 if cos²(iπ/k) ≤ cos(jπ/k). This holds for (i, j) = (3, 4) and (4, 5) as soon as k ≥ 12. For k = 12 and (3, 4) it is an equality, cos² 45° = cos 60°. So q₃, q₄, q₅ can be exchanged in a pair of dice, or in a circle of three dice. Pairs and triples together give every r ≥ 2.
- **Few sides.** No die can contain the factor q₁ twice, whatever k is. The r dice share r copies of q₁, so each die has exactly one. For small k the same then holds for q₂, and so on up to the last factor but one, because a die with two copies has a negative coefficient. For the last factor nothing is left to choose. In the end every die is fair. This argument does not need to know r. For k = 10 one exception is left, and it always comes in pairs.

## What is known and what is added

- **Two dice.** L. C. Robertson, R. M. Shortt and S. G. Landry, *Dice with fair sums*, Amer. Math. Monthly 95 (1988), 316–328, treated r = 2. Behrends corrected their list (k = 13 was missing) and proved that two dice work exactly for k = 10 and k ≥ 12.
- **More on two dice.** I. Morrison and D. Swinarski, *Can you play a fair game of craps with a loaded pair of dice?*, Amer. Math. Monthly 123 (2016), 136–148, [arXiv:1308.6816](https://arxiv.org/abs/1308.6816), describe all pairs by dealing out the factors q₁, q₂, … (their Proposition 6.2.3). **Our example with ten sides is in their Table 7.1.3.** They note three pairs with 12 sides. The exchange of q₃ and q₄ among them is our example with twelve sides, and the exchange of q₄ and q₅ is the smallest pair in which every side has a positive probability. So for two dice the third part of the theorem agrees with their computations. They also ask which pairs of dice with *different* numbers of sides exist, and they write that their examples "make it clear how to produce exotic sacks with more dice".
- **More dice.** The existence for k ≥ 16(r − 1), and the idea to exchange neighbouring factors in a circle, are from the paper of Behrends.
- **Added here,** as far as we found: the exact answer for all r ≥ 3, the bound 12 that does not depend on r, the simple test cos²(iπ/k) ≤ cos(jπ/k), and the versions 2 and 3 of the theorem for r ≥ 3. In version 2 the existence is immediate from two dice: add fair dice to a loaded pair.
- **Not ours:** the examples with two dice. They may also be in the paper of Robertson, Shortt and Landry, which we have not been able to read.

This is a small answer to a side remark in a paper with other main results. Related but different questions are dice with other numbers on their sides (Sicherman dice), and dice whose sum is uniformly distributed.

## Prior work

**The search (24 December 2026).** We found no earlier answer for three or more dice in these places:

- DataCite: records on loaded, biased or fair dice and their sums, on dice and cyclotomic polynomials, and records with the names of the authors above. We judged the hits by their titles, and four of them by their summaries;
- zbMATH: title searches in English and German for dice together with *loaded*, *load*, *fair*, *sum*, *uniform*, *problem* and *relabeling*. Some titles are hidden there for licence reasons, and some other searches gave no answer;
- OpenCitations: the few papers listed as citing Behrends or Robertson, Shortt and Landry, by title or number only;
- one extended web search for papers that cite the source;
- our own list of results, and public lists of recent proofs made with AI.

**The nearest paper** is the one of Morrison and Swinarski named above. We read its arXiv version on 24 December 2026. It has no statement on which numbers of sides are possible for three or more dice, and it does not cite Behrends.

**Other questions.** I. Morrison, *Sacks of dice with fair totals* (2018), and S. Asgarli, M. Hartglass, D. Ostrov and B. Walden, *A Fair Shake* (2024), ask for sums that are uniformly distributed or nearly so. A. C. Li, *Nonnegative Cyclotomic Products and Square-Sided Dice* ([doi:10.5281/zenodo.22804633](https://doi.org/10.5281/zenodo.22804633)), is about fair dice with other labels. We read the introduction of the first one in the version [arXiv:1411.2272](https://arxiv.org/abs/1411.2272), and know the others from their summaries.

**Not searched:** GitHub and Crossref.

## Checking

```sh
sh check.sh          # about ten seconds, needs only Python 3.9
python3 check.py     # the checks alone
```

[check.py](check.py) uses exact integers and rational bounds, and no decision depends on floating-point numbers. It multiplies out the examples of this page. For 3 to 12 sides it goes through all possible dice, and it finds the numbers of loaded dice up to r = 5 that work. This uses the translation into factors (Section 2 of the proof), but not the argument of Section 4, and it agrees with the theorem. It also checks that the tables of the proof are complete and that every coefficient in them has the right sign, and the dice of the general construction for 12 to 40 sides. At the end, six false statements must be recognised as false ("planted errors" in the output, [check.out](check.out)). For all larger k and r the result rests on the proof. [lean/](lean/) has a proof of the theorem in Lean 4 with Mathlib, without gaps (`sorry`) and with the three standard axioms only. It differs from the hand proof in some steps. [lean/README.md](lean/README.md) explains the statements and says what is not in Lean: the table of the ten-sided dice and the remarks in Section 6 of the proof. [picture.py](picture.py) draws the picture.

## Use of AI

The proof, the Lean file, the programs, the picture, the search, the referee report and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite Behrends for the question.
