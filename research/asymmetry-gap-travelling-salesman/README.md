# The asymmetry gap of the travelling salesman problem

**In short.** A salesman wants to visit n towns and come back, on the shortest round trip. Often the way from i to j is not as long as the way back, for example if one goes uphill and the other downhill. Many methods work better, or come with a better guarantee, if this asymmetry is small. So one wants to measure it.

In 1988 Bernd Jeromin and Frank Körner compared two measures. The first one, S, looks at the single distances, after all asymmetry has been removed that has no influence on round trips. The second one, ST, compares every round trip with the same trip in the opposite direction. S is easy to compute, ST is hard. The quotient d = S/ST is called the **asymmetry gap**. The authors conjectured that it is never larger than about n/4.

**This does not hold, for any n ≥ 4. The gap can come as close to n − 2 as we like, but it never reaches n − 2.** For n = 3 the conjecture is true, and the gap is always 1.

**An example you can check by hand.** Towns 1, 2, 3 lie on a hill, in this order from bottom to top. Every way up costs 1, every way down costs 0. Town 4 is far away: from and to each of the others it costs 3.

- **Round trips.** The trip 4 → 1 → 2 → 3 → 4 costs 3 + 1 + 1 + 3 = 8, and in the opposite direction 3 + 0 + 0 + 3 = 6. All other round trips cost 8, 7 or 6, so ST = 8/6 = 4/3.
- **A small circle.** 1 → 2 → 3 → 1 costs 1 + 1 + 0 = 2, and in the opposite direction 1 + 0 + 0 = 1. S is never smaller than such a quotient, also for circles that leave out some towns. So S is at least 2, and S = 2 can be reached.
- **The gap** is 2 : 4/3 = **3/2**. The conjecture says that for n = 4 it is at most **4/3**.

**With positive distances:** let up be 10, down be 1, and let town 4 be at distance 100. Then the small circle costs 21 one way and 12 the other way, and the most unequal round trip costs 220 one way and 202 the other way. The gap is (21/12) : (220/202) = 707/440 = 1.606…

**Why it happens.** One far town makes every round trip look almost symmetric, because the long way there and back counts in both directions. The asymmetry among the other towns does not go away.

> **Checking status (23 December 2026):** short hand proof, with exact computer tests. The notes behind this page were refereed once, by a separate AI session with its own programs. The verdict was "sound with fixes": small gaps in the proof, for distances 0 and for the word "never", which are closed here. Every step was worked through again when this page was written. The text of this page was then refereed once, by another AI session, against the page images of the source and with its own programs. It found no error in the proof. Its corrections, all small, are included. Nothing is checked in Lean. There has been no peer review, and no human expert has checked it.

> **Prior work (23 December 2026):** we found no earlier answer to the conjecture. The search was short, and no list of papers that cite the source was available. GitHub issues were searched by name and topic on the same day, with nothing relevant. See [audit/PRIOR_WORK.md](audit/PRIOR_WORK.md).

## The source

Bernd Jeromin and Frank Körner, *Some remarks on two degrees of asymmetry in the traveling salesman problem*, RAIRO Recherche opérationnelle 22 (1988), no. 3, 301–308, [Numdam](http://www.numdam.org/item?id=RO_1988__22_3_301_0). The distances $`c_{ij}`$ form a matrix C with the triangle inequality, called (TI):

```math
c_{ij}\le c_{ik}+c_{kj}\qquad\text{for all distinct }i,j,k.
```

- For a vector u let C(u) have the entries $`c(u)_{ij}=c_{ij}-u_i+u_j`$. This does not change the length of any round trip.
- S(C) is the largest quotient $`c_{ij}/c_{ji}`$ with $`c_{ji}\ne0`$. If $`c_{ij}`$ and $`c_{ji}`$ have different signs for some pair, or only one of them is 0, then S(C) = +∞ (p. 303). And u* is a vector u for which S(C(u)) is smallest. In the example with the hill S(C) = +∞, but S(C(u*)) = 2.
- ST(C) is the largest quotient of the length of a round trip and the length of its reversal (p. 306).
- The asymmetry gap d(C) is defined by S(C(u*)) = d(C) ST(C) (p. 307).

On p. 307 the authors write:

> If the asymmetry gap is large the estimations (1) and (2) are bad.

> Further, we conjecture that the following inequality is true:
>
> $`1\le d(C)\le\begin{cases}n^2/(4(n-1))&\text{if }n\text{ is even},\\(n+1)/4&\text{if }n\text{ is odd}\end{cases}`$
>
> for all matrices C with (TI).

**Where the number comes from.** The paper has a family of examples, called (7), with a parameter k from 1 to n − 1. Its gap is k(n − k)/(n − 1). The conjectured bound is the largest of these values. So it says that this natural family is the worst case.

**Our example is the same family with one more town.** Take (7) for n − 1 towns with k = n − 2, and add one far town.

**What stands.** The left half of the conjecture, 1 ≤ d(C). The conjecture stands at the end of the paper, and nothing else there depends on it.

## What is proved

**Theorem.** Let n ≥ 4.

1. d(C) < n − 2 for every n × n matrix C with (TI).
2. There are matrices with (TI) for which d(C) is as close to n − 2 as we like, also with all distances positive.
3. So the conjectured bound fails for every n ≥ 4.

For n = 3 we have d(C) = 1 for every C, and the conjecture is true.

For the example with distances 1 (up), 0 (down) and M ≥ 1 (far town) the gap is exactly

```math
d=\frac{2M(n-2)}{2M+n-2}.
```

| n | conjectured bound | gap for M = n | gap for M = 1000 | limit n − 2 |
|---:|---:|---:|---:|---:|
| 4 | 4/3 = 1.33… | 8/5 = 1.6 | 1.998… | 2 |
| 5 | 3/2 = 1.5 | 30/13 = 2.30… | 2.995… | 3 |
| 6 | 9/5 = 1.8 | 3 | 3.992… | 4 |
| 7 | 2 | 70/19 = 3.68… | 4.987… | 5 |

The proof is about one page. It is in [PROOF.md](PROOF.md).

## How the proof works

- **A formula for S.** S(C(u*)) is the largest quotient of the length of a *circle* and the length of its reversal, over circles through any number of towns. This is the standard fact that suitable numbers $`u_i`$ exist exactly if no circle has a positive sum.
- **The upper bound.** By the triangle inequality a circle through k towns is at most k − 1 times as long as its reversal. If the worst circle goes through all n towns, it is a round trip, and the gap is 1. Otherwise k ≤ n − 1, and S ≤ n − 2.
- **Why n − 2 is never reached.** Then ST would have to be 1, so that every round trip is as long as its reversal. For n ≥ 4 this forces S = 1 too.

## What is not proved

- We do not say how large the gap is for typical or for practical distances.
- We do not know which matrices with bounded entries have the largest gap.

## What was known, and by whom

- **Jeromin and Körner (1988):** the measure ST and its comparison with S (for S they build on an article of Körner of 1986), the gap, the family (7), the inequalities 1 ≤ ST(C) ≤ S(C(u*)) ≤ n − 1 and the conjecture.
- For the statement that ST(C) = 1 only if some C(u) is symmetric, the paper refers (p. 307) to W. Schiebel, J. Terno and G. Unger (1979). We did not open that article, and give a short proof.
- The criterion with circles is standard in the theory of shortest paths.

## Check it yourself

```sh
sh check.sh        # a few seconds, needs Python 3.9
```

Set `PYTHON` to choose an interpreter.

[check.py](check.py) works with exact fractions and with the definitions of the paper. It checks both examples with four towns, the table above, the authors' family (7) for n ≤ 7, and the bounds for 1500 random matrices with n ≤ 6 ([check.out](check.out)). The programs test finitely many cases. The theorem rests on the proof.

## Not checked

- **Not seen:** F. Körner, *On the degree of asymmetry in the traveling salesman problem*, Zastosowania Matematyki 19 (1986), 117–123, which the source cites as [9], the article of Schiebel, Terno and Unger, and any later paper that cites the source.
- The definitions, formula (7) and the conjecture were compared with the page images.

## Use of AI

The notes, the programs, the refereeing, the search for prior work and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite Jeromin and Körner for the notion and the conjecture.
