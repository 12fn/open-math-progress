# Unproven patterns

Write $K(a,b,c)$ for the uniform Pauling starphene index of [proof.md](proof.md). Both conjectures below concern **positive integers**. Neither is needed for a theorem here.

## 1. Strict increase under balancing — unproven

If $a\ge b+2$, then
```math
K(a-1,b+1,c)>K(a,b,c).
```

**Evidence.** All 70 distinct ordered transitions of sorted triples in the positive range $a+b+c\le12$ passed. The smallest increase was
$438725704501034127487/1266434638849991520$,
from $(1,1,3)$ to $(1,2,2)$. All results are exact. This would give the balanced maximum within the star family at every feasible total. The [eventual maximum theorem](maximum.md) proves an extremal statement at large size but does not prove the sign of every local change.

**Reasons and obstruction.** In the triangle lower bound (M3), both the matching-count factor and the cross-pair factor increase under the move. Specifically the product in $M$ increases by $(a-b-1)(c+1)$, and the arm sizes become more equal. I tried to transfer that sign through the formula. The longitudinal sum contains a length times a harmonic-number term, and the change also affects the transverse inverses on all three arms. The residual estimates in §5 of the maximum proof compare near-balanced stars with the balanced one. They do not control first differences for arbitrary ratios. A comparison just by matching count would also fail. At fixed total 11 the triples $(1,5,5)$ and $(2,2,7)$ have the same count 73 and different indices. At the same total $(1,4,6)$ has smaller count but larger index than $(2,2,7)$, as also happens with $(1,4,7)$ versus $(2,2,8)$ at total 12. Those pairs are incomparable by successive balancing in the required direction.

## 2. Strict increase under extension — unproven

For all positive $a,b,c$,
```math
K(a+1,b,c)>K(a,b,c).
```

**Evidence.** All 95 distinct ordered transitions of sorted positive triples with both totals at most 12 passed. The smallest increase was $3766218139/3250485$, from $(1,1,1)$ to $(1,1,2)$.

**Reasons and obstruction.** Extension raises the resistance of every join and adds four vertices. Again both factors of (M3) increase. I considered Rayleigh monotonicity on the old network. In (1), increasing $a$ with $P_1$ fixed increases the old even-step conductances on that arm and decreases the complementary odd-step conductances. The new end also supplies an extra connection across the old tip. There is no componentwise comparison in this argument. A larger lower bound alone proves neither conjecture.

## Data and rerun

From the project root run

```sh
python3 formula.py | cmp - certificates/stars.json
python3 check.py
python3 mutate.py
```

[stars.json](certificates/stars.json) contains the exact numerators, denominators and matching counts for all 53 unordered positive triples through total 12 and four boundary examples. [check.py](check.py) checks every row by reconstructing the graph and counting matchings. It compares the unordered triples as multisets, cancels common entries and reports minima over every permitted distinct pair of triples. Permuting arms gives isomorphic graphs. The two transition counts omit repetitions due to equal arms. The counterexample comparisons at four rings and the matching-count collisions are finite verified statements. I saw no further supported pattern from those isolated examples.
