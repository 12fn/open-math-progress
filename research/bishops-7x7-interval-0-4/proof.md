# The minimum is 19 bishops

Number rows and columns from 0 to 6. A position is a subset of the 49 squares. Only vacant squares contribute to the five counts. On each of the four open diagonal rays from a vacancy, the closest bishop, if any, attacks it. Every further bishop on that ray is blocked. Thus the attack count equals the number of nonempty rays, an integer from 0 to 4.

Write $h_i$ for the number of vacancies attacked exactly $i$ times. We require all five counts to equal a common positive integer $t$. If there are $K$ bishops then

```math
K+5t=49.
```

## Attainment

Here each digit gives the attack count at that vacancy.

```text
B0B2BBB
0B1B3BB
B1424BB
B324141
B33140B
B423030
B2B120B
```

Each digit occurs six times. There are 19 bishops. For example, the 4 at row 2, column 2 sees bishops at (1,1), (1,3), (4,0) and (6,6). The bishop at (0,0) is blocked. The entire display is reproduced by `verify.cpp`. Lean's `witness` checks the placement directly.

## Lower bound by two colour classes

Split the board into even and odd squares by the parity of row plus column. Both coordinates change by one at each diagonal step, preserving parity. No choice on one side of the split changes the status or the attacks of a vacancy on the other side. For each colour separately, use $k$ for its number of bishops and $h_i$ for its own counts. Define

```math
L=h_0+h_1,\quad W=h_3+2h_4,\quad F=h_4,\quad Z=h_0.
```

On a balanced board the two colours' values of $(L,W,F,Z)$ sum componentwise to $(2t,3t,t,t)$.

**Finite lemma.** On either colour, if $k\le3$ then $L\ge15$. The following are upper bounds on $W$. Each column applies to *at most* the indicated number of bishops.

| Maximum k | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Even | 2 | 4 | 8 | 10 | 12 | 16 | 19 |
| Odd  | 2 | 4 | 8 | 10 | 12 | 16 | 18 |

Two implications handle the equality case.

* On even squares with $k\le10$, if $W=19$, then $Z=0$ and $F\ge7$.
* On odd squares with $k\le4$, if $W=2$ and $F=0$, then $Z\ne7$.

The proof of the finite lemma by exhaustive evaluation is given below. The table states sufficient bounds, with no assertion that each is best possible.

Suppose now that $`K<19`$. Then $7\le t\le9$. For $t\ge8$, there are at most nine bishops in total, so one colour has at most four. The sum of the weights is at most $2+16=18$, less than $3t\ge24$.

This leaves $t=7$ and $K=14$. Each colour must have at least four bishops, since even a single $L\ge15$ exceeds the available total of 14. The following sums of bounds must accommodate a total weight of 21.

| Even bishops | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Odd bishops | 10 | 9 | 8 | 7 | 6 | 5 | 4 |
| Upper bound on total W | 20 | 20 | 20 | 20 | 20 | 20 | 21 |

Only the last column can work, and it requires both weights to attain their bounds. The even side has $W=19$, so it supplies no zeroes and at least seven fours. The odd side must supply all seven zeroes and no fours. This contradicts the second implication for its weight 2. This proves the lower bound.

## Proof of the finite lemma

There are 25 even and 24 odd squares. For a fixed colour, traverse the squares in column order, breaking ties by row. At each square branch once to leave it vacant and once to occupy it. At each leaf evaluate the five counts and test the displayed inequalities and implications. Induction on the number of remaining squares gives exactly one leaf per subset, since the two branches are disjoint and exhaustive.

Here is how the standalone checker evaluates a leaf. For each diagonal in each direction store the minimum and maximum rows of its bishops, initially 7 and −1. Adding a bishop updates both endpoints on each of its two lines. Restore the previous endpoints after the occupied subtree. These operations preserve the endpoint invariant at every node. For each vacancy in row $r$, add the two indicators

```math
[\min < r]+[r<\max]
```

on each of its two lines. These are exactly the nonempty half-lines, including the case of an empty line where both are false. Tally the result. Grouping identical profiles loses no information for the lemma since $k$ equals the size of the colour minus the sum of the five counts.

`verify.cpp` implements this algorithm in `Walk::visit` and `Walk::audit`, checking some stronger per-size bounds as well. It checks the entire certificate against its regenerated counts. The independent Lean proof of the lemma is `Bishop.bound`. It uses parallel Boolean evaluation and proves the encoding correct, as detailed in [the formalization guide](lean/faithfulness.md). Neither proof uses a symmetry assumption or discards positions by bishop count.

## A second lower bound and exact enumeration

Let $A(h)$ and $B(h)$ be the multiplicities of profile $h$ on even and odd squares. Define them to be zero outside their supports. Each pair of subsets gives one placement by taking its union, and restriction to the two colours is the inverse. Therefore for fixed $t$ the exact number of placements is

```math
\sum_h A(h) B((t,t,t,t,t)-h).
```

The certificate has 9,375 even and 6,070 odd profiles, with multiplicities adding to 33,554,432 and 16,777,216 respectively. The search loops over subset masks and tests each vacancy's four precomputed rays by bitwise intersection. It looks up the complementary profile. The checker instead traverses the Cartesian product of the two regenerated tables and tests all five sums directly.

| t | Bishops | Compatible profile pairs | Placements |
|---:|---:|---:|---:|
| 9 | 4 | 0 | 0 |
| 8 | 9 | 0 | 0 |
| 7 | 14 | 0 | 0 |
| 6 | 19 | 56 | 904,616 |

The three zeroes independently give the lower bound. The last entry counts subsets of a fixed labelled board, with indistinguishable bishops. No quotient by rotations or reflections is taken. All multiplicities and sums fit signed 64-bit arithmetic because even the set of all boards has size only $2^{49}$. The largest mask has 25 bits for a single colour or 49 bits for the witness, using unsigned 32- and 64-bit storage respectively. The multiplicity calculation is outside the Lean theorem.
