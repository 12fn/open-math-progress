# Proof: the full library of line-optimal six-team schedules loses at most 9/193

[Back to the page](README.md). This is a computer-assisted proof, AI-generated, read by one AI referee, with no human review. "The paper" is Hoshino and Kawarabayashi, JAIR 45 (2012).

**Theorem.** Take the paper's 295 line-optimal schedules (Theorem 2) under all 720 team permutations, and evaluate travel in the given metric. Let $`X^*`$ be the least travel among these and $`X`$ the least travel of any legal schedule. For every six-city metric,

```math
193 X^* \le 202 X .
```

Equality occurs. Up to permutation and multiplication by a positive constant, the only metric attaining equality has upper triangle

```math
D_0=(30,30,39,42,69,\quad42,69,30,39,\quad33,72,39,\quad39,34,\quad33).
```

Thus the answer to [Problem 1, p. 276](https://arxiv.org/pdf/1401.6049#page=20) at six teams is $`OG_6=9/193`$.

This concerns the full library, as in the paper's Section 7. It is not a guarantee for the procedure in the paper's Section 6, which fixes one order of the teams and can lose more (see the [README](README.md)).

Triangle inequalities are not required to be strict, as in the paper. The extremal metric has eight triangles with equality: 05 = 01 + 15, 05 = 02 + 25, 13 = 01 + 03, 13 = 14 + 34, 24 = 02 + 04, 24 = 12 + 14, 24 = 23 + 34 and 24 = 25 + 45. For strict metrics 9/193 is the supremum and is not attained. For example, the distances $`1000D_0+100`$ are strict and give 1,548,400 against 1,620,300, a loss of about 0.046435.

## 1. Definitions and reduction to vectors

Number the teams and their cities from 0 to 5. A legal schedule consists of ten directed perfect matchings. Each ordered pair (host, visitor) occurs once. Consecutive matchings have no undirected edge in common. Each team has at least one home and at least one away game in every four consecutive rounds.

For each team, prepend and append its own city to its ten venues. Count a leg for each change of city between consecutive entries of this list. For a schedule write $`w`$ for the total multiplicities of undirected legs in the order

```
01 02 03 04 05   12 13 14 15   23 24 25   34 35   45
```

An edge can occur at most twice for each endpoint team, since that team visits the other endpoint just once. Each of the other four teams visits each endpoint just once and can use the edge at most once. Consequently each multiplicity is at most eight, and a word of 15 digits specifies the vector unambiguously. Travel is $`w\cdot D`$. Write $`W`$ for all such vectors and $`V`$ for those in the line library, closed under relabeling. Put

```math
X=\min_{w\in W} w\cdot D,\qquad L=X^*=\min_{v\in V} v\cdot D .
```

Both are positive for any nonzero nonnegative symmetric distance matrix satisfying the triangle inequalities. Indeed a team starting at one endpoint of a positive distance visits the other and returns, traveling at least twice that distance. The proof includes pseudometrics for **evaluation**, excluding the zero matrix when taking ratios.

## 2. Which schedules count

As in [§7, p. 275](https://arxiv.org/pdf/1401.6049#page=19), take all potentially optimal schedules from Theorem 2 over all labelings. This is exactly the set optimal for some order of distinct points on a line with positive consecutive gaps. The gaps must be strictly positive. If even one gap could vanish, more schedules would tie for optimal and the quantity would change. For example, with gaps (1,0,0,0,0) every schedule in which some city has only 14 incident legs is optimal. The extremal schedule below is of that kind, and so is the 43-trip schedule in Table 15 of the paper, which the paper states is not a line solution. The paper's 295 templates are exactly the positive-gap optima.

For an order $`p`$, let $`c_i`$ count all legs crossing from the first $`i`$ cities to the rest, in either direction. For line gaps $`g_i>0`$ the cost is $`\sum c_i g_i`$, by decomposing each leg into its gaps. Hence strict componentwise domination (weak in every coordinate, strict in at least one) rules out optimality. The exhaustive computation below recovers the entire undominated set. Here are the profiles and fixed-first-day schedule/order counts, in the order of Theorems 1–2.

| set | profile | hits | per fixed order modulo reversal of time |
|---|---|---:|---:|
| 1 | 14 18 20 18 14 | 2676 | 223 |
| 2 | 16 16 20 18 14 | 48 | 4 |
| 3 | 14 16 22 18 14 | 96 | 8 |
| 4 | 14 16 20 22 14 | 288 | 24 |
| 5 | 14 18 20 16 16 | 48 | 4 |
| 6 | 14 18 22 16 14 | 96 | 8 |
| 7 | 14 22 20 16 14 | 288 | 24 |

All seven are optimal for positive gaps. Taking all gaps equal to one attains the minimum for profiles 1, 2, 3, 5 and 6. Taking $`(3,3,3,1,3)`$ exposes profile 4, and reversing these gaps exposes 7. This recovers the paper's Theorems 1 and 2, ties included, without assuming them.

The hits count both directions of each city order. Multiply by 120 directed first days and divide by 720 orders, since all first days are equivalent and all orders are equivalent under relabeling. Divide again by two for time reversal. This involution preserves travel and interchanges which of the two games of a chosen pair is first. The resulting total is 295. For the optimization we keep the full relabeling closure and merge equal vectors.

## 3. A finite certificate for all real metrics

The method extends the paper's proof of Theorem 4, which shows zero loss for four teams. That proof also works with vectors of leg counts, and it compares them with the library through the triangle inequality and by averaging library schedules. Here the averages carry general integer weights found by linear programming.

Write $`e_{ij}=e_{ji}`$ for an edge coordinate vector. Use the columns

```math
C=v\in V \quad\text{or}\quad C=e_{ik}+e_{kj}-e_{ij}\quad(i,j,k\text{ distinct}).
```

Give a library column indicator $`b=1`$ and a triangle column indicator $`b=0`$. Then $`C\cdot D\ge bL`$ in either case. A certificate row for $`w`$ consists of an integer $`d>0`$ and a list of columns with positive integer weights $`a_j`$. The checker establishes

```math
\sum_j a_j C_j\le d w\quad\text{coordinatewise},\qquad
 Y=\sum_j a_j b_j,\qquad 202Y\ge193d.\qquad(1)
```

Nonnegative distances give

```math
d(w\cdot D)\ \ge\ \sum_j a_j(C_j\cdot D)\ \ge\ Y L\ \ge\ (193/202)dL.\qquad(2)
```

The first inequality accommodates unused capacity. For a relabeling of $`w`$ apply the same permutation to all columns. This preserves admissibility because both column families are invariant. Thus one row per orbit suffices. Taking a true minimizing schedule proves the upper bound. There is no approximation, discretization of the metric cone or assumption that the input distances are rational.

## 4. Attainment and uniqueness

Use $`D_0`$ above with these venue lists, in team order, one digit per day.

```
3002540010
1011234115
1452223022
3301433352
4415444320
4355520155
```

The verifier checks the metric, all game and travel rules, and $`w_0=\mathtt{644202044404424}`$, with $`w_0\cdot D_0=1544`$. The least dot product of the 42,120 library vectors with $`D_0`$ is 1616. Hence $`X\le1544`$ and (2) implies $`X\ge 193\cdot1616/202=1544`$. The gap is $`72/1544=9/193`$.

Only the row for $`w_0`$ has $`202Y=193d`$. Its complete identity is below. Other choices of columns are possible for this row. The ones shown are in [sharp-row.txt](sharp-row.txt). The weighted sum equals $`404w_0`$. Terms written as sums and differences represent triangle columns in edge notation. The weights of the other terms sum to 386.

```
469  01+15-05
 11  352313062314452
 35  254212262205424
 91  534312133504226
438  10+03-13
 34  445012053316424
 37  442222152406522
 18  453200145414623
  8  21+14-24
 44  262222154404522
 53  533213134602425
 42  452212242205624
 20  451222242502426
 55  23+34-24
  1  263412154303253
```

For equality, take any optimal unrestricted schedule. Since $`L>0`$, every row with strict ratio gives strict inequality in (2). Relabel the optimal vector to $`w_0`$, relabeling the metric too. Each positive weight must multiply a tight inequality, so the matrix $`A`$ whose rows are the 15 displayed columns transposed satisfies $`AD=L b`$. The matrix is nonsingular. The checker uses elimination modulo 1009, and separate rational elimination gives $`|\det A|=620544`$. One may also check the integer matrix $`B`$ in the Lean basis file with $`BA=620544 I`$. Since $`AD_0=1616 b`$, the metric is $`(L/1616)D_0`$. Conversely positive scaling and permutation preserve the ratio. This completes the proof subject to the finite verifications detailed below.

## 5. Exhaustion and verification details

The following describes the integer checker [check.cpp](check.cpp). It reads two files: [witness.txt](witness.txt) with the metric and schedule of §4, and `packing.txt` with one certificate row per class. The second file is about 30 MB, so [rebuild_packing.sh](rebuild_packing.sh) makes it instead of our shipping it. How it was made does not matter for the proof, because every row is tested.

### Enumerating all vectors

* Generate a day from a permutation of six cities. Its first three entries are hosts in increasing order and its last three their respective visitors. Every directed perfect matching has exactly one such representation. Any day can be relabeled to day zero, the first permutation. Since we will use all relabelings, fix that day.
* Number the days 0 through 119. Precompute bit sets of days sharing any directed game, and separately any undirected game, with each day. For a common opponent the two venue entries agree exactly when the direction is also the same. The recursion's available set excludes all days sharing a directed game with the prefix. Additionally exclude all days sharing an undirected game with its last day. At prefix length at least three, intersect with the days making each team that was home in all last three games go away, and vice versa. These are precisely the constraints on appending one day. The stored previous masks supply those three rounds after two extensions. Recursing through every remaining set bit explores exactly all admissible prefixes, by induction. At length ten the 30 distinct directed games exhaust the required games.
* Precompute leg counts between all successive pairs of days, using a separate all-home state for start and finish. Add the first transition, one per extension, and the final return. Four bits per coordinate in a 64-bit word suffice by the bound in §1, which holds for partial tours as well. No addition can carry between fields.
* For the orbit key, sort cities by $`\sum_j(64 w_{ij}^2+w_{ij})`$ ascending. Break ties by taking the minimum edge word over permutations preserving each tied block. The table of eligible permutations is made by requiring each prefix ending at a strict boundary to be preserved as a set. This considers every ordering consistent with the scores. The minimum is invariant under renaming, and equal keys exhibit a relabeling since each key itself represents a relabeled vector. Record every key's multiplicity. There are 54,427,728 leaves and 287,774 keys. The first number agrees with the count of six-team schedules with a fixed first round published by [Loyen, Bart, Richoux and van den Berg](https://doi.org/10.1007/978-3-032-15635-8_30). The search program uses a different key based on incident multiplicity histograms and a maximum word.

### Recovering the library

For each key compute cut counts for all nontrivial subsets by testing whether each edge has exactly one endpoint inside. Read five prefix cuts in each of the 720 orders. This covers every possible profile since permuting a vector simply permutes its orders, with multiplicity preserved. Every cut is even since each team makes a closed walk. Thirty away games give at most 60 legs, as a trip of length $`r\ge1`$ uses $`r+1\le2r`$ legs. Five base-32 digits storing half-counts therefore suffice.

Collect distinct profiles. The seven predicted ones have separate counters weighted by the key multiplicities and must each be seen. Sort **all** 6,240 distinct profiles lexicographically, keeping one unless an already kept profile dominates it. A strict dominator must be earlier, and any discarded dominator has a retained dominator by transitivity. The checker requires the resulting set to equal exactly the seven profiles in §2. It expands every key having such an order through all 720 permutations and requires set equality with the distinct certificate dictionary. There are 66 such orbits, giving 42,120 vectors. Among the fixed-day leaves there are 762 qualifying schedules with 726 distinct vectors.

The dictionary minimum is taken directly by integer dot products. As cross-checks the program also evaluates the JAIR example and the earlier 174 versus 168 example. In the unrestricted scan it uses the constant-one cost plus multiplicities on two disjoint edges for JAIR. For the 174 versus 168 example it uses four times the length, subtracting multiplicities on 02, 12 and 23 and adding three times those on 24 and 25 and twice that on 45. All permutations are tried.

### Checking the packings

The file starts with 42,120 space-separated words on the first line. Later lines have the form

```
w d number_of_terms column_id weight column_id weight ...
```

Column numbers 0 through 14 are reserved for unused capacity and disallowed as explicit terms. IDs 15 through 74 enumerate triangle columns, first by the negative edge in §1 order, then by intermediate city in increasing order skipping its endpoints. IDs from 75 onward list the dictionary in file order. The verifier consumes whitespace-separated tokens. It maps each row word to its own orbit key, removes that key exactly once, and requires the map to end empty and the input exhausted. It checks both inequalities of (1), counts every equality in the ratio, and requires exactly one, with the same vector as the separately parsed tours and with full rank. Elimination uses row swaps and nonzero pivot multiplication followed by subtraction modulo 1009, requiring all 15 pivots nonzero. Thus the determinant is nonzero modulo 1009 and over the reals.

Each row has at most 15 positive weights and both weights and denominator are at most $`10^9`$. With entries between −1 and 8 the largest absolute coordinate sum is at most $`120\cdot10^9`$, and $`202Y\le3030\cdot10^9`$, within signed 64-bit range. The rank check reduces entries after each step so intermediate differences are below $`2\cdot1009^2`$ in absolute value. The 120-day sets use unsigned 128-bit arithmetic. No numerical tolerance is used.

### Finding the certificate

For a fixed $`w`$ scale distances so that every library cost is at least one and minimize $`w\cdot D`$. In the dual, pack nonnegative multiples of library and triangle columns into coordinate capacities $`w`$ to maximize the total library weight. The search uses a revised simplex method with a small working set and scans the full dictionary for improving columns when needed. Once the ratio 193/202 is beaten the current feasible packing suffices. Scaling basic variables by the estimated basis determinant and rounding gives candidate integers. The stopping value is set just above $`193/202`$ to separate equality. The proof uses only weak duality in the elementary form (2), so neither LP solver correctness nor termination on other inputs is assumed.
