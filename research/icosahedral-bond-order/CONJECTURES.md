# Open questions

None of this is used in the [proof](proof.md). $`E`$ is the parameter of equation (15) in [arXiv:2602.10779](https://arxiv.org/abs/2602.10779), and all points lie on a sphere in space.

## Evidence used below

`python3 checks/search_pools.py SEED` (needs numpy) was run with seeds 1 to 4. For each $`k`$ it swaps points among eight fixed collections: vertices, face centres and edge midpoints of the icosahedron and the octahedron, and layered sets with 5-, 6-, 8-, 10- or 12-fold symmetry. The best values found are lower bounds only.

| $`k`$ | best $`E`$ found | | $`k`$ | best $`E`$ found |
|---|---|---|---|---|
| 13 | 4.2394 | | 20 | 5.4551 |
| 14 | 4.4400 | | 21 | 5.1567 |
| 15 | 4.6280 | | 22 | 5.0830 |
| 16 | 4.8185 | | 23 | 5.0679 |
| 17 | 4.9834 | | 24 | 5.1886 |
| 18 | 5.1456 | | 25 | 5.3062 |
| 19 | 5.3030 | | 26 | 5.4193 |

**This is a weak search.** With seed 1 it missed the true maximum at $`k=11`$ (it found 3.9583, the true value is 4.4328). A better set outside the collections would not be seen. The referee ran two searches of another kind for 13, 14 and 15 points and found nothing above the values in the table.

## A. Is the icosahedron best for up to 15 points?

**Conjecture.** $`E(X)\le4.6958`$ for every $`X`$ with 14 or 15 points. Then 15 would be the exact limit, because 16 points can do better (proved).

* **Evidence.** The table: 4.4400 for 14 points with multiplicities 30, 30, 15, 12, 4, and 4.6280 for 15 points with 37, 31, 16, 16, 5. `python3 checks/dodecahedron_small.py` finds the same values as the best among all subsets of the dodecahedron.
* **Confidence.** The margin for 14 points is large. For 15 points it is only 0.068, so we are less sure there.
* **What is missing.** For 14 points the sum $`\sum n_i\log_2 n_i`$ must stay below 427.3. Our bounds on single angles are too weak for this. Even at most 38 pairs in the largest class and 70 in the two largest (the second is not proved) would allow 38, 32, 11, 10, with the sum 430.7. A useful bound on the third class is needed.

## B. Is the dodecahedron the only best set of 20 points?

**Conjecture.** For 20 points $`E\le5.4551`$, with equality only for the regular dodecahedron, multiplicities 60, 60, 30, 30, 10.

* **Evidence.** The search found nothing better.
* **What is missing.** The counting method allows up to 66 equal oblique angles, against 60 in the dodecahedron. That leaves far too much room.

## C. Are subsets of the dodecahedron best for 14 to 19 points?

**Conjecture, with weaker evidence.** For each of these numbers the best value found is that of the best subset of the dodecahedron. For 13 points the pattern fails: a layered set with 10-fold symmetry has $`E=4.2394`$, and the best subset of the dodecahedron has 4.2347.

## D. How does the maximum change with the number of points?

It can go down. The maximum for exactly 13 points is below 4.685, and for 12 points it is 4.6958 (both proved). The table suggests another drop after 20 points. That is not proved, because only lower bounds are known for 21.

## Two bounds found by the AI referee, not reviewed further

These came with the referee's report. **Nobody has refereed them**, and nothing else on this page or in the proof depends on them.

**Thirteen points: $`E<4.6594`$.** The proof page has 4.685. By a computer result of Szöllősi and Östergård ([arXiv:1804.06040](https://arxiv.org/abs/1804.06040), Theorem 3.4) a set on the sphere with exactly four distances has at most 12 points. So 13 points make at least five different angles, and the four largest classes have at most 77 of the 78 pairs. In the second case of Step 4 of [Section 8](proof.md) the multiplicities are then majorised by 35, 29, 12, 1, 1. With $`f(n)=n\log_2 n`$ this gives

```math
E(X)\le\frac{f(35)+f(29)+f(12)}{78}<4.6594 .
```

The first case gives less than 4.611.

**Fourteen points: no angle occurs more than 38 times.** Simple counting gives 39.

* *Right angles.* Pair up points as in Lemma 3. Seven lines carry an orthogonality graph without 4-cycles, which has at most 9 edges (a known value). This gives at most $`4\cdot9+1=37`$.
* *Oblique angles.* Suppose there are 39 pairs. The degrees $`d(x)`$ sum to 78, and $`\sum d(d-1)/2`$ is at least 180 and at most $`14\cdot13=182`$. Let $`\delta_x`$ be the sum of (2 − codegree) over all pairs that contain $`x`$. Then $`\sum_x\delta_x\le4`$, and the degrees of the neighbours of $`x`$ add up to $`26+d(x)-\delta_x`$.
  * If eight degrees are 6 and six are 5, every point of degree 5 needs $`31-\delta_x`$ from five neighbours of degree at most 6. So $`\delta_x\ge1`$ six times, too often.
  * Otherwise $`\sum_x\delta_x\le2`$, all degrees are between 4 and 7, and 4 or 7 occurs. A point of degree 4 needs $`30-\delta_x`$ from four neighbours, so all four would have degree 7, which exceeds the bound 182. So every degree is at least 5, and seven neighbours of a point of degree 7 add up to at least 35. But only $`33-\delta_x`$ is available.
