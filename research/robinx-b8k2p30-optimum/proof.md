# A certified optimum for RobinX B8K2P30

**Theorem.** Among schedules with zero hard infeasibility for [B8K2P30 in SoftConstraintOptimization](https://robinxval.ugent.be/validator/Repository/SoftConstraintOptimization/Instances/B8K2P30.xml), the least objective is **10**.

## From the instance to integers

Use the XML IDs. Teams are 0 through 7, slots 0 through 13. A compact double round robin with no further game mode plays every ordered pair of distinct teams once, first team at home. Each team plays once per slot. There are no phase, mirroring or end-to-start conditions.

Write one word per team, with H for home and A for away. The 30 CA1 constraints forbid one role for a team in a slot. Thus they require the other role. In this array a dot leaves the role open.

```
   00000000001111
   01234567890123
0  .....A.H...A..
1  ......A......H
2  .....A.A......
3  ..AHA.H..HA...
4  ...H...A.A.A.H
5  .A..A.......A.
6  ...AHA....A.H.
7  .A..HA.....A..
```

Let $`B`$ be the number of equal adjacent pairs summed over the eight words, and $`W`$ the analogous count of constant triples, counting overlapping occurrences. For $`i<j`$, let $`s_{ij}`$ be the slot where $`i`$ hosts $`j`$ and $`s_{ji}`$ the reverse. Put

```math
D=\sum_{i<j}\max(0,4-|s_{ij}-s_{ji}|),\qquad
P=\max(0,B-6)+W+D.
```

The single BR2 is an upper limit of six on all regular breaks together. The two CA3 constraints bound the number of home and away games, respectively, by two in each three consecutive games of a team. Compactness makes these exactly three-slot windows. A violation has size one. SE1 requires at least three slots **strictly between** meetings. The number between is the absolute slot difference minus one. These four constraints are soft with weight one. This gives precisely $`P`$, using the [RobinX definitions, §§3.2–3.3](https://biblio.ugent.be/publication/8623970/file/8624025.pdf) and the [public checker, methods CA3, BR2 and SE1](https://github.com/Robin-X/RobinX/blob/master/source/validator/ClassConstraint.cpp). The optional source audit is described in [README.md](README.md).

## Attainment

The positive certificate is [the solution XML](certs/B8K2P30_Sol10.xml). For reading, each two-digit token below is home ID followed by away ID.

```
 0   43 51 60 72
 1   07 14 26 35
 2   20 45 63 71
 3   16 30 47 52
 4   01 23 64 75
 5   12 37 40 56
 6   05 24 31 76
 7   03 17 54 62
 8   25 36 41 70
 9   04 32 57 61
10   06 15 42 73
11   21 34 50 67
12   02 13 65 74
13   10 27 46 53
```

Each row contains all eight digits once. The 56 tokens cover all ordered pairs of distinct digits once. The checker verifies these properties, the fixed roles, the following word counts and all meeting distances directly from the XML.

|Team|Word|Breaks|
|---:|:---|---:|
|0|AHAAHAHHAHHAHA|3|
|1|AHAHAHAHAAHAHH|2|
|2|AHHAHAHAHAAHAH|2|
|3|AHAHAHHAHHAHAA|3|
|4|HAHHAHAAHAHAAH|3|
|5|HAAHAHAHAHAHAH|1|
|6|HAHAHAAHAHAHHA|2|
|7|HAHAHAHAHAHAHA|0|

No word contains a constant triple and every token is at least four rows from its reverse. Thus $`(B,W,D)=(16,0,0)`$ and $`P=10`$.

## Exclusion of all improvements

The two-stage method below (home-away patterns first, then showing that the games cannot be assigned) is standard; see Rasmussen and Trick, European Journal of Operational Research 177 (2007), 198–213, [doi:10.1016/j.ejor.2005.10.063](https://doi.org/10.1016/j.ejor.2005.10.063).

Suppose $`P<10`$. Integrality and $`B-6\le\max(0,B-6)`$ imply

```math
B+W+D\le 15.
```

This direction even covers $`B<6`$. Define the price of a word as its equal pairs plus its constant triples. All prices and deficits are nonnegative.

**Enumerating the words.** Every team hosts each of seven opponents, so choose seven of 14 positions. Enforce the given roles. In slot 5 teams 0, 2, 6 and 7 must be away, so the other four must be home. Every column must have four H entries. No two words can be identical, since otherwise those two teams could never play. These are necessary conditions. We do not presume that they suffice.

The independent Python verifier splits the teams into $`(3,4,5,6)`$ and $`(0,1,2,7)`$. Write $`m_i`$ for each team's minimum price among its allowed words. Starting with $`15-\sum_i m_i`$ for each half, choosing a word of price $`p_i`$ spends $`p_i-m_i`$. All expenditures are nonnegative. Thus cutting a half off when it overspends cannot lose a full assignment. The verifier considers every remaining choice of distinct words, breaking out of a sorted loop only after the price limit is exceeded.

For a word with home set $`H`$ its join key is $`\sum_{s\in H}10^s`$. The half keys add the four word keys. Each digit is at most four, so the exact complement to 44444444444444 has the required counts in every column, without borrowing. The verifier stores **all** first halves for a key, joins the complementary second halves, checks distinctness across halves and checks the combined expenditure. This produces exactly the candidate matrices. The unspent amount is $`w=15-B-W`$. The verifier matches these matrices one for one to the lines of [lower.txt](certs/lower.txt), rejecting omissions, duplicates and extras.

**Refuting each matrix.** Each certificate line consists of eight decimal masks in team order (bit $`s`$ means home in slot $`s`$) and a word encoding a tree in preorder. The alphabet `ABCDEFGHIJKLMNOPQRSTUVWXYZab` indexes the 28 pairs $`(0,1),(0,2),\ldots,(6,7)`$ in lexicographic order. A node names a pair $`i<j`$ still unassigned. Initially all 14 slots are free for each team. Intersect the two teams' free sets. Within the intersection, take every

* $`s\in H_i\setminus H_j`$ and $`t\in H_j\setminus H_i`$
* with $`d=\max(0,4-|s-t|)\le w`$.

Each choice has one child in increasing lexicographic order of $`(d,s,t)`$. In that child the pair is removed, both slots are removed from both free sets, and the budget decreases by $`d`$. A node with no choices is a closed leaf. There is no token for success. A call with no unassigned pair cannot accept any token. The verifier also requires exact end of stream.

For soundness, if a completion existed, its two actual dates for the named pair would be among these choices. They have the correct roles, do not collide with earlier games and cost at most the remaining budget by nonnegativity. Removing the two games leaves a completion of the corresponding child. Repetition would reach a call with no pair left, impossible in an accepted proof. This argument covers positive separation deficits too.

The complete replay gives the following counts. Each node is one checked pair label, including leaves.

|Initial $`w`$|Matrices|Nodes|
|---:|---:|---:|
|0|980|1,062|
|1|1,381|3,260|
|2|30|36|
|3|81|460|
|5|2|4|
|**Total**|**2,474**|**4,822**|

Thus a hypothetical improvement has a matrix in the forest and cannot complete that matrix, a contradiction. Together with attainment this proves the theorem.

## Independent kernel proof

[Lean](lean/faithfulness.md) checks the same theorem by another enumeration. It visits columns, branches on the eight roles, and bounds the remaining price by minima in eight binary trees. It even permits equal words through to the game test. The certificate only suggests which pair to split on. The proof of soundness and all sixteen closed computations are checked by Lean's kernel. Neither enumeration relies on a timeout or a solver status.
