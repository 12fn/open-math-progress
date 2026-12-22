# Weaving patterns from skew polygons: a conjecture with two readings and two answers

**In plain English.** Take a closed polygon in space that does not lie flat. Extend its edges to infinite lines, and repeat those lines by shifting them along the edges, by k times the edge length. For good shapes and scales the lines form the skeleton of a three-dimensional weave. Draghicescu conjectured in 2024 that some scale k > 1 works for every such polygon whose non-neighbouring edge lines do not already meet. The answer depends on what "works" means:

- **Under the formal rule on p. 260 of the paper, the conjecture is true.** That rule only says *which* lines may meet: lines that come from neighbouring edges. We prove more than was asked: every large enough whole number k works, and we give the exact cut-off.
- **Under the stronger wording on pp. 259–260, it is false.** There the crossings must also be in the right *places*: no "extraneous" crossings, and every crossing a shifted copy of a corner of the polygon. A small pentagon with whole-number corners breaks this for every real k > 1.

We do not know which reading the author has in mind. Both are in the text.

> **Checking status (22 December 2026):** both answers are hand proofs, with exact computations as a cross-check. **Nothing is checked in Lean.** The first answer was written by one AI agent (OpenAI's GPT-6.3 Astra). A separate AI referee (Anthropic's Claude) checked it with its own programs, found it correct for the formal rule, and found the pentagon that gives the second answer. The pentagon was then rechecked by hand and by a new program while this page was written. **No human expert has reviewed it.**

> **Prior-work audit (22 December 2026): not found elsewhere.** An AI audit found no extension of the paper to general skew polygons and no other claim about large scales. The audit covered the first answer. A short separate search for the second answer (web, Zenodo, DataCite, arXiv) found no earlier claim either. The searches are limited, and we make no claim of priority.

## The source

Mircea Draghicescu, *3D Weaving Patterns and Modular Kirigami*, Bridges 2024, pp. 259–266 ([PDF](https://archive.bridgesmathart.org/2024/bridges2024-259.pdf)). The conjecture is on p. 260:

> We conjecture that for any skew polygon P, if C(P) then there exists a k > 1 such that P, k generates a weaving pattern.

C(P) says that the lines through any two non-consecutive edges do not meet. Parallel edges are assumed to have equal length.

| Reading | Where in the paper | Answer |
|---|---|---|
| Two lines of the pattern "intersect only if" they come from adjacent edges | the formal definition, p. 260 | true, for every large enough integer k |
| In addition, "no pattern lines meet at some 'extraneous' intersection point", and the set of intersection points "is V(P, k)", the shifted corners | p. 259, just before the definition, and p. 260, just after it | false: one pentagon fails for every real k > 1 |

**What stands.** The constructions and models in the paper are not in doubt. We tested four of its polygons, H₁, H₂, O and Q, and all of them satisfy both readings at every scale. The paper's statement that planar triangles and parallelograms work for every k > 1 is not affected either.

## The formal rule: true

For each pair of non-consecutive edges there is a whole number m ≥ 1, called the content of the pair, which can be computed from the corners (the recipe is in [PROOF.md](PROOF.md)). Let M be the largest content.

**Theorem 1.** A whole number k > 1 fails exactly if it divides one of the contents. So every whole number k > M works, and M itself fails if M > 1.

- **No bound depends on the number of edges alone.** The pentagons (0,0,0), (1,0,0), (1,0,t), (1,1,t), (0,2,1) with t = 2, 3, 4, … have M = 2t − 1.
- **Real scales.** Among real k > 1 the failing scales are either finitely many, namely the numbers m/s for the contents m and 1 ≤ s < m, or countably many and dense. Both happen. With rational corners only the first happens. In every case almost every scale works.

## The stronger wording: false

**Theorem 2.** Let P be the pentagon with corners

(0,0,0), (0,2,1), (0,0,2), (1,0,0), (1,1,0).

C(P) holds. For every real k > 1 there are two lines of the pattern that cross at a point that is not a shifted corner.

**You can check this by hand.** The first edge lies on the line (0, 2r, r). The second lies on x = 0, y + 2z = 4. The fourth edge is (0,1,0), so the second line may be shifted by k in the y direction. It then crosses the first line at

X = (0, 2 + k/2, 1 + k/4).

All shifts together are the vectors whose three coordinates are whole multiples of k. So X is a shifted corner only if X minus some corner has that form.

- The corners (1,0,0) and (1,1,0) are impossible, because −1 is not a multiple of k.
- The corner (0,2,1) leaves (0, k/2, k/4), which is not of that form.
- The corner (0,0,0) needs 1 + k/4 to be a multiple of k. The only k > 1 for which this holds is 4/3.
- The corner (0,0,2) needs k/4 − 1 to be a multiple of k. The only k > 1 for which this holds is 4.

At the two scales 4/3 and 4 the pentagon already fails the formal rule, because lines from non-adjacent edges meet. (Shifting by 2k instead of k also gives a crossing outside the shifted corners at those two scales.) So no scale is left.

At every scale except 4/3, 2 and 4 the pentagon passes the formal rule. So the two readings really differ.

This is not rare. Among 3,000 random polygons of each size with corner coordinates 0, 1 or 2 that satisfy C(P), such crossings persist for all large k in none of the quadrilaterals, 1,110 pentagons, 1,781 hexagons and 2,069 heptagons.

**When both readings agree.** Suppose that whenever a combination a·dᵢ + b·dᵢ₊₁ of two consecutive edge vectors is an integer combination of all edge vectors, a·dᵢ alone is one too. Then every crossing that the formal rule allows is a shifted corner. This covers all skew quadrilaterals.

## What is ours and what is not

- **Mircea Draghicescu:** the weaving patterns, the definitions, the conjecture and the examples. The paper already says that C(P) is necessary but not sufficient for all k.
- **New as far as we found:** Theorem 1 with its exact cut-off, the description of the failing real scales, Theorem 2, and the sufficient condition.

## Check it yourself

```sh
sh check.sh        # a second, needs only Python 3.9
sh check.sh all    # also the referee's programs, about a minute, needs SymPy
```

Set `PYTHON` to choose an interpreter.

| Program | What it does |
|---|---|
| [pentagon.py](pentagon.py) | Theorem 2 in exact arithmetic, for all real k > 1, and a direct test of the definitions at 84 rational scales ([pentagon.out](pentagon.out)) |
| [check.py](check.py) | Compares Theorem 1 with a direct search over shifted lines for six polygons ([check.out](check.out)) |
| [audit/exact.py](audit/exact.py) (written by the referee, like all programs in `audit/`) | 3,000 random polygons: all 17,789 predicted failures (pair of edges and scale) have an explicit meeting point, and no others were found. Then a search for polygons that fail the stronger wording ([exact.out](audit/exact.out)) |
| [audit/brute.py](audit/brute.py) | Search from the definition alone on 40 polygons, no contradiction ([brute.out](audit/brute.out)). In 15 predicted failures the short search range found no meeting point |
| [audit/examples.py](audit/examples.py), [audit/large_k.py](audit/large_k.py) | The paper's four polygons, the examples in the proof, and the random counts above ([examples.out](audit/examples.out), [large_k.out](audit/large_k.out)) |

**Referee fixes applied.** The second reading, the integer pentagon and the sufficient condition are added. An earlier version blamed only an example with irrational corners. The program now computes the contents of parallel edges instead of assuming them.

## Not checked

- Which polygons satisfy the stronger wording for some k. We have one counterexample and one sufficient condition, not a classification.
- Whether threads along these lines can really be interlaced over and under.
- The remark in the paper that patterns for different scales are essentially the same.
- For the second answer, papers citing the source were not checked, because the citation service refused the query.

## Use of AI

The proof of Theorem 1 and the first version of `check.py` were written by an AI system (OpenAI's GPT-6.3 Astra). The AI referee (Anthropic's Claude) found Theorem 2 and the sufficient condition and wrote the programs in `audit/`. Another Claude agent applied the fixes, wrote `pentagon.py`, the short proof of the sufficient condition and this page. These have not been refereed separately. The work was directed by Finnegan Norris. Please cite Draghicescu for the question.
