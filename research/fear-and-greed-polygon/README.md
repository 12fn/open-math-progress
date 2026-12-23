# The polygon of fear and greed values: it can have many more sides than conjectured

**In short.** Several people each decide alone: cooperate, or defect? Take one of them and call this player "you". You ask two questions about the others:

- **Fear.** If a group of them defects, how much better is it for me to defect too?
- **Greed.** If the same group cooperates, how much better is it for me to defect anyway?

With two players there is one group and one pair of numbers (fear, greed). With more players you can ask for every group, and for every guess about the players outside the group. So there are many pairs. Draw each pair as a point in the plane and stretch a rubber band around all points. The band has the shape of a polygon. **How many sides can it have?**

For two players such numbers are older. Ambrosio Valencia-Romero and Paul T. Grogan extended them to any number of players in 2024, with this picture. For three players they state that there are at most 4 sides. For n > 2 players they conjectured: **at most 4(n − 2) sides.**

**This is true for three and four players, and false for every larger number.** With five players there can be 16 sides instead of 12, as in the picture. The largest possible number M(n) grows about as fast as 2ⁿ:

```math
2^{\,n-2}+4\;\le\;M(n)\;\le\;2^{\,n}-2\qquad(n\ge4).
```

If your payoffs depend only on *how many* of the others cooperate, and not on who they are, then the conjecture is true.

![A polygon with 16 corners, drawn in a plane with fear on the horizontal and greed on the vertical axis. All other pairs, shown as small circles, lie inside or on the border](figure.svg)

*Five players: the 65 pairs of the example below (two of them fall on the same place). Black: the 16 corners.*

> **Checking status (23 December 2026):** short hand proofs, with exact computer tests. One step, that 8 is the maximum for four players, is a complete computer count over 40320 cases. The notes behind this page were refereed once, by a separate AI session with its own programs. That referee found the counterexamples right, replaced the general proof by a stronger one, and added the results for four players and for payoffs that depend only on numbers. These additions were proved again line by line and tested when this page was written. The text of this page, with all proofs, was then refereed once, by another AI session with its own programs. It rebuilt the example from the definitions of the paper, repeated the count for four players and found no error in the proofs. Its corrections, all small, are included. Nothing is checked in Lean. There has been no peer review, and no human expert has checked it.

> **Prior work (23 December 2026):** we found no earlier answer. The search was limited. See [Not checked](#not-checked) and [audit/PRIOR_WORK.md](audit/PRIOR_WORK.md).

## The source

A. Valencia-Romero, P. T. Grogan, *The strategy dynamics of collective systems: Underlying hindrances beyond two-actor coordination*, [PLOS ONE 19 (2024) e0301394](https://doi.org/10.1371/journal.pone.0301394). In Section 3.2 they write:

> All structural fear and greed value pairs that form a strategic hindrance space in a 3 × 2 game can be contained within a convex polygon with at most four sides—we conjecture that the number of sides of the convex polygon containing all fear and greed value pairs in an individual strategic hindrance space is at most 4(n − 2) for n > 2.

"n × 2 game" means n players with two actions each. The "strategic hindrance space" is the list of all pairs, by Definition 4 of the paper. We read "the convex polygon containing all pairs" as the *smallest* one, the convex hull. (Without this word nothing would be left to count, because every finite set of points fits into a triangle.)

**What this does not touch.** The conjecture is a side remark. We saw no place in the article where the number of sides is used. The definitions, the pictures and the application to an urban transit system are not affected.

## The pairs, in simple terms

For a set x of other players let f(x) be the gain from defecting, compared with cooperating, when exactly the players in x cooperate. (The paper divides by the range of your payoffs. This only changes the scale of the picture.)

Take a group, and a guess about the players outside it. Let x be the set of the outside players who cooperate. If the group defects, exactly x cooperates. If the group cooperates, a larger set y cooperates: x and the group. So

**the pairs (fear, greed) are exactly the pairs (f(x), f(y)), where x is contained in y and y is larger.**

And f can be any function. For n players there are 2^(n−1) sets, and 3^(n−1) − 2^(n−1) pairs.

## The example, by hand

Five players: you and four others, called 1, 2, 3, 4. If you cooperate, you get −f(x)/2 points, and if you defect, you get f(x)/2 points. Here x is the set of the others who cooperate, and f(x) is given in the second column of the table. For all four, f = 0.

All pairs of one set x have the same fear f(x). They lie on one vertical line. So only the lowest and the highest one matter: the least and the greatest value of f on the sets that are larger than x.

| x | f(x) | least f(y) | greatest f(y) |
|---|---:|---:|---:|
| {1,4} | −12 | **0** | **7** |
| {3,4} | −11 | **−6** | 7 |
| {2,3} | −10 | **−8** | 0 |
| {1,2,3} | −8 | 0 | 0 |
| {2} | −7 | **−10** | **12** |
| {2,3,4} | −6 | 0 | 0 |
| nobody | −1 | **−12** | 12 |
| {4} | 0 | −12 | **12** |
| {1,2,4} | 1 | 0 | 0 |
| {1} | 6 | **−12** | **11** |
| {1,3,4} | 7 | 0 | 0 |
| {3} | 8 | **−11** | **10** |
| {1,3} | 10 | −8 | **7** |
| {1,2} | 11 | **−8** | 1 |
| {2,4} | 12 | **−6** | **1** |

For instance, {3} is contained in the larger sets {1,3}, {2,3}, {3,4}, {1,2,3}, {1,3,4}, {2,3,4} and {1,2,3,4}, with the values 10, −10, −11, −8, 7, −6, 0. The least is −11, the greatest is 10.

The 16 bold entries are the corners. Start at (−12, 0) and go around once, first along the bottom to the right:

(−12, 0), (−11, −6), (−10, −8), (−7, −10), (−1, −12), (6, −12), (8, −11), (11, −8), (12, −6), (12, 1), (10, 7), (8, 10), (6, 11), (0, 12), (−7, 12), (−12, 7).

The steps are

(1, −6), (1, −2), (3, −2), (6, −2), (7, 0), (2, 1), (3, 3), (1, 2), (0, 7), (−2, 6), (−2, 3), (−2, 1), (−6, 1), (−7, 0), (−5, −5), (0, −7).

Each step points a little more to the left than the one before. So this is a convex polygon with 16 corners. The entries that are not bold lie inside or on the border. For example (−11, 7) is below the side from (−12, 7) to (−7, 12), which has the height 8 there. The full list is in [PROOF.md](PROOF.md).

So there are 16 sides, and the conjecture allows 4 · 3 = 12.

## What is proved

Let M(n) be the largest number of sides for one player in a game with n players.

| players n | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---:|---:|---:|---:|---:|---:|---:|
| conjecture: at most 4(n − 2) | 4 | 8 | 12 | 16 | 20 | 24 | 28 |
| M(n) is at least | **4** | **8** | 16 | 27 | 41 | 68 | 132 |
| M(n) is at most | **4** | **8** | 30 | 62 | 126 | 254 | 510 |

- **For all n ≥ 4: 2^(n−2) + 4 ≤ M(n) ≤ 2ⁿ − 2.** So the conjecture is false for every n ≥ 5: for n = 5 by the example, from n = 6 on by the lower bound (20 > 16 for n = 6, and the left side almost doubles each time).
- **M(3) = 4 and M(4) = 8.** So the conjecture is true for n = 3 and n = 4. For n = 3 the bound is stated in the paper. For n = 4 the upper bound uses a computer: whether a pair can be a corner depends on the order of the 8 values of f, and the program goes through all 40320 orders.
- **If your payoffs depend only on your own action and on the number of the others who cooperate, there are at most 2n − 3 sides.** This is never more than 4(n − 2). So a counterexample needs a player who distinguishes between the others.

The examples with 27 and 41 sides were found by a search. They are in [check.py](check.py), and they are tested with whole numbers.

**The idea of the lower bound.** Single out one of the others, z. For each set x of the remaining n − 2 look at only one pair: x without z, and x with z. Let f(x) and f(x ∪ z) be the two coordinates of a point on a quarter of a circle, with a different point for each x. This gives 2^(n−2) points on an arc. They are all corners if no other pair lies outside. To achieve this, larger sets get smaller angles. Four more corners lie at the bottom and at the right.

All proofs are in [PROOF.md](PROOF.md).

## What was known, and by whom

- **Valencia-Romero and Grogan (2024):** the definition of the pairs for any number of players, their number 3^(n−1) − 2^(n−1), the bound 4 for three players, and the conjecture. For two players, fear and greed as numbers go back to earlier work that they cite.
- We know of no other work on the number of sides.

## What is not proved

- **The exact maximum M(n) is open for every n ≥ 5.** For n = 5 three searches with different programs always stopped at 16. This suggests M(5) = 16, but it is not a proof.
- We do not know whether M(n) is closer to 2^(n−2) or to 2ⁿ for large n.
- We say nothing on how often such games occur in practice. The examples are made to have many sides. For payoffs that depend only on numbers, there are few.

## Check it yourself

```sh
sh check.sh        # about four seconds, needs Python 3.9
```

Set `PYTHON` to choose an interpreter. [check.py](check.py) works with whole numbers and fractions only. It builds the pairs word by word from Definition 4 of the paper, and it finds the corners for the sample game of the paper, the example above, the two larger examples and the general construction (n = 4 to 9, with rational points on the circle). It goes through all orders for n = 3 and n = 4, and it tries random payoffs that depend only on numbers ([check.out](check.out)). [figure.py](figure.py) draws the picture, and check.sh draws it again and compares. The search programs are not included.

## Not checked

- The S1 Appendix of the paper was searched for words such as "polygon", "convex" and "side". Nothing on the number of sides was found. It was not read in full.
- The quotation was compared with the web page of the journal, not with the PDF.
- Crossref, zbMATH, arXiv, Google Scholar and MathSciNet were not searched for this question. The list of citing papers comes from Europe PMC and may be incomplete.

## Use of AI

The notes, the programs, the picture, both rounds of refereeing, the search for prior work and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite Valencia-Romero and Grogan for the definitions and the conjecture.
