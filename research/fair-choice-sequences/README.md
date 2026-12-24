# In which order should two captains choose their players?

**In short.** Two team captains choose players in turn. The first one has an advantage if they simply alternate. Which order of the turns is fair? W. J. Keith and S. Grindatti (2019) study this question for two people who do not know each other's wishes. They state two conjectures about it, after computations for small cases.

**Both conjectures are false.** The first one is true up to 70 items and fails for every even number of items from 72 on. The second one fails for the first time with 18 items.

![Above: two orders of 72 turns, which differ in four turns near the end. Below: the difference of Luis's advantage for 40 to 100 items. It is positive up to 70 items, −1/2640 at 72 items, and negative after that.](picture.svg)

> **Status (24 December 2026):** one AI session found counterexamples to both conjectures. A second session proved and computed everything again, added the exact range for the first conjecture, and wrote this page. Both counterexamples are checked in [Lean 4](lean/README.md), from the rules of the game on. A third session refereed this page and computed everything again with its own programs. It found no error in the results; its corrections are included. That the first conjecture is true up to 70 items depends on computer programs and is not in Lean. No human expert has checked this page. We found no earlier answer in the places searched, see [prior work](#prior-work).

## The question

Luis and Rita share 2n items. Each of them ranks all items. The best item counts 2n points for this person, the next one 2n − 1, and so on down to 1. The two rankings are independent, and all are equally likely. An order of turns is a word with n letters L (Luis) and n letters R (Rita). At each turn this person takes the item that this person likes best among those left.

The *advantage* L_adv is the expected total of Luis minus the one of Rita. An order is *fairer* if |L_adv| is smaller.

**An example by hand: four items.** Read the word from its end. If p items are left, the person who chooses goes from u to p + u, and the other one from u to (p + 1)/p · u. (The second rule holds because the item that is gone is a random one for the other person. It is Lemma 4 of the paper.) For LRRL:

| items left | turn | Luis | Rita |
|---|---|---|---|
| 1 | L | 1 | 0 |
| 2 | R | 1 · 3/2 = 3/2 | 2 |
| 3 | R | 3/2 · 4/3 = 2 | 3 + 2 = 5 |
| 4 | L | 4 + 2 = **6** | 5 · 5/4 = **25/4** |

In the same way LRLR gives 20/3 and 45/8. So LRRL is fairer: the difference is 1/4 and not 25/24. The order RLLR gives the same as LRRL with the names exchanged.

## Conjecture 10: dominance

Each word belongs to a partition: write down for each R how many letters L come after it. For LRRL this is (1, 1), for RLLR it is (2, 0). The *rank* is the sum, here 2 for both. One word *dominates* another one if the first k numbers always have at least the same sum. So RLLR dominates LRRL, and it is indeed better for Luis: +1/4 against −1/4. The paper says (page 22; page 30 repeats it with σ₁ and σ₂):

> **Conjecture 10.** Among choice sequences σ_i of the same rank, if S₁ dominates S₂, then S₁ has higher average advantage for Luis than S₂.

"This has been verified computationally for all ranks of all posets in boxes of sizes up to 10 × 10, but not proven generally." That is up to 20 items.

**Answer: true for 2n ≤ 70 items, false for every 2n ≥ 72.** The example with 72 items is

- S₁ = L³³ R²⁸ **RLLLR** R⁶, with the partition (3, …, 3, **3, 0**, 0, …, 0),
- S₂ = L³³ R²⁸ **LRLRL** R⁶, with the partition (3, …, 3, **2, 1**, 0, …, 0).

S₁ dominates S₂, but Luis's advantage in S₁ is smaller by 1/2640. The [proof](PROOF.md#2-conjecture-10-is-false-for-72-items-and-for-every-larger-even-number) needs a table with five lines. The reason: going from S₂ to S₁, *both* players lose. What counts is who loses more. Every early turn of Rita makes the later loss of Luis larger, and the other way round. In the example Rita has all early turns just before the change, where this effect is strong.

## Conjecture 16: fair and good for the weaker one

The *Boolean set* has the words that consist of pairs LR and RL. In each round both have one turn, and only the order in the round can change. An order is *min-max optimal* if the person with the smaller expected total gets as much as possible. The paper says (page 29):

> **Conjecture 16.** The fairest policy among those in the Boolean set is the min-max optimal policy.

**Answer: false for 18 items.** The fairest order in the Boolean set is F below, up to exchange of the names. But the person who is worse off gets more with W, which is also in the Boolean set.

| order | difference of the expected totals | smaller expected total |
|---|---|---|
| F = LRLRRLRLRLRLLRRLLR | 0.0048 | 111.3223 |
| W = LRLRLRLRLRRLLRRLRL | 0.0478 | **111.3261** |

The conjecture is true for 2, 4, …, 16 and for 20 items. It is false for 18 and for 22, 24, …, 36 items; we did not go further. For 26 and 28 items the min-max optimal orders are not in the Boolean set at all. For 26 items one of them is LRLLRRRLLRLRLRLRLRRLRLRLRL.

*A remark on Table 1 of the paper.* For 18 items it gives LRRLLRRLLRRLLRLRRL as the fairest order of this kind. By our computation its difference is 247/20160 = 0.0123, the second smallest one of this kind, so F is fairer. The conjecture fails for the order in the table as well, since its smaller total is 111.3159. For 2 to 16 items our computation agrees with the table.

## What remains true

- **Theorem 11 of the paper:** in the Boolean set, a step from LRRL to RLLR always helps Luis. So Conjecture 10 is true for two words of the Boolean set. [PROOF.md](PROOF.md#3-a-simpler-move-76-items) shows where the proof uses this assumption.
- **Conjecture 10 for up to 70 items**, by an exact computation that covers all pairs of words. The referee session confirmed it with a second method. [PROOF.md](PROOF.md#4-conjecture-10-is-true-up-to-70-items-by-computer) explains why a short program is enough.
- The differences are small. For 72 items it is 1/2640 of a point, with totals above 1000.

We do not know for which numbers of items above 36 Conjecture 16 is true.

## What is known

- **The rules and the recursion:** S. Bouveret and J. Lang (2011) study such orders and list the min-max optimal ones up to 12 items. T. Kalinowski, N. Narodytska and T. Walsh (2013) prove the recursion, and that strict alternation has the largest sum of the expected totals.
- **The conjectures, the notion of fairness, the link to partitions, Theorem 11:** Keith and Grindatti, *Fair choice sequences*, Involve 12 (2019), 13–30, [doi 10.2140/involve.2019.12.13](https://doi.org/10.2140/involve.2019.12.13).
- **Added here:** the counterexamples, the exact range for Conjecture 10, and the values in the table for 18 to 36 items.

The methods are elementary. For Conjecture 16 the counterexample is only a little larger than the known list of min-max optimal orders, which ends at 12 items. For Conjecture 10 it is far beyond the 20 items that were computed for the paper.

## Prior work

**The search (24 December 2026).** We found no earlier answer to the two conjectures in the places searched:
- three extended web searches, with the names of the authors and in plain words;
- OpenCitations: no paper is listed that cites the source. This list is not complete;
- DataCite: no record with the name Grindatti; 48 records with "picking sequence(s)" or "choice sequences", and 14 on sequential allocation and fairness, titles only;
- zbMATH: the first 50 titles since 2019 on picking sequences and sequential allocation;
- public lists of results by other AI-assisted projects.

One later paper that cites the source is I. J. L. Diaz, *Fair turn orders for N players*, [arXiv 2612.33660](https://arxiv.org/abs/2612.33660) (20 December 2026). It mentions the fairest orders up to 18 items. We searched its text and found nothing on the two conjectures. K. F. Celine, W. Suksompong and S. M. Yuen, [arXiv 2512.17604](https://arxiv.org/abs/2512.17604), compare orders in which each person has one turn in every round, by worst-case guarantees. M. Anholcer, M. Bartkowiak, B. Bosek and J. Grytczuk, [arXiv 2611.41596](https://arxiv.org/abs/2611.41596), ask which orders are fair for all rankings, not on average. Of these two papers we read only the abstracts. Crossref and GitHub were not searched.

## Checking

```sh
sh check.sh        # a few seconds, needs Python 3.9
```

[check.py](check.py) works with exact integers and fractions ([check.out](check.out)). It plays the game for all rankings with up to 6 items and compares the result with the recursion. It tests both examples and the formulas, Conjecture 10 for all moves up to 72 items, and Conjecture 16 for up to 36 items. Planted errors must be caught. [picture.py](picture.py) draws the picture. The [Lean file](lean/README.md) has its own check.

## Use of AI

The counterexamples, the proofs, the Lean file, the programs, the picture, the search and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite Keith and Grindatti for the question and the conjectures.
