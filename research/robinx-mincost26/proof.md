# A cheaper compact MinCost26 schedule and a certified floor

## What problem is being answered?

The exact heading of item 4 of the shortlist (unpublished scout note) is “MinCost26 — improve the 26-team cost record”. The three quoted cells are `MinCost26`, `(0, 10724)`, `(0, 15521)`, in that order. I checked them against the [RobinX cost table](https://robinxval.ugent.be/RobinX/costRepo.php) ([copy](data/costs.html)) and [row history](data/history.html). The two numbers within a cell are infeasibility and cost. The question settled here is whether zero infeasibility can be retained at strictly lower cost than 15,521.

There is no 26-team conjecture to quote from the cited arXiv paper. Van Doornmalen, Hojny, Lambers and Spieksma, [*Integer Programming Models for Round Robin Tournaments*](https://arxiv.org/pdf/2210.08292#page=2), §2, Problem 1 (SRR), give the general condition “such that every team plays a single match per round and each match is played in some round.” Their model uses unordered pairs. Van Bulck, Goossens, Schönberger and Guajardo, [*An instance data repository for the round-robin sports timetabling problem*](https://biblio.ugent.be/publication/8660937/file/8660938.pdf#page=7), §4.4, give the objective “Given these costs, the objective is to find a feasible timetable that minimizes the sum of the scheduled games’ costs.” Their Uthus paragraph covers sizes from 8 to 16. The specific larger instance and thresholds come from the repository itself.

## Statement

Use teams 0 through 25. In each of rounds 0 through 24, play 13 games so each team occurs once. Over the rounds use each unordered pair exactly once. Each game designates one team as home. Charge the literal nonnegative integer in [MinCost26.xml](data/MinCost26.xml) with `team1` equal to the home team, `team2` equal to the visitor and `slot` equal to the round. Let OPT be the minimum total.

**Theorem.** The [witness](cert/schedule.xml) is feasible and scores **11,712**, versus **15,521** for the [public schedule](data/MinCost26_SolALNS.xml). Furthermore **10,850 ≤ OPT ≤ 11,712**.

### Scope of the data

The [original XML](https://robinxval.ugent.be/validator/Repository/CostOptimization/Instances/MinCost26.xml) has SHA-256
`106e90b9003e8b872da6fc240e806d439c5a58117546dc8720441fb48d4f3e00`.
It specifies one league, one round robin, compactness C and objective CR. There are no additional games or populated side-constraint groups. The [RobinX classification paper](https://biblio.ugent.be/publication/8623970/file/8624025.pdf#page=2) defines a game with the home team first and defines compactness using the number of available slots. There is an inconsistency. Resources list 50 slots, while the price domain is exactly the 26 × 26 × 25 array on slots 0–24, including unused diagonal entries. The table lists 50 too. A compact single round robin here takes 25 rounds, since a team has 25 opponents. The [published solution](https://robinxval.ugent.be/validator/Repository/CostOptimization/Solutions/MinCost26_SolALNS.xml) uses precisely the priced rounds. Both schedules leave slots 25–49 idle. No missing price is accessed, extrapolated or set to zero. This affects the two bounds differently.

* The strict improvement also holds for the interpretation allowing 50 nominal slots with byes, so long as these two schedules are allowed and scored on their actual games.
* The floor is proved for schedules confined to priced slots. With this restriction even an “at most once per slot” condition forces each team to play once per priced slot. The proof gives no floor for schedules that could use extra slots at unspecified prices.

## Upper bound

For each of the two schedules, start with every two-element team subset unused, and a separate full set of available teams for each round. On reading a game, require a priced round, delete its unordered pair from the first set and both participants from that round's set, rejecting absent elements. Require all sets empty at the end. Thus both requirements in the SRR definition hold, and there are 26 × 25 / 2 = 325 games. Sum the directed XML costs, with no minimization during scoring. The witness round sums in increasing slot order are

```text
468 388 401 526 403   362 574 304 279 564   447 436 389 293 547
367 406 281 247 518   697 493 741 898 683
```

They sum to 11,712. The same test on the public schedule gives 15,521. [The Python checker](check.py) performs these tests with unbounded integers. [The Lean proof](lean/Model.lean) checks both schedules by permutations and kernel reduction. Its input correspondence is documented [here](lean/faithfulness.md).

## Lower bound

Write e for an unordered pair, r for a priced round and c(e,r) for the smaller of the two directed costs. Dropping orientation and using c can only decrease any given schedule's cost. In fact every such assignment can be independently oriented to attain that sum, since the instance imposes no further requirements on venue. For a floor the first inequality suffices.

The proof uses only the two exact cover conditions and a family of elementary counting inequalities. For any subset S of teams in round r, the number of matches entirely within S is at most floor(|S|/2), since these matches use distinct endpoints. We use odd sets. A list of such sets, each tagged with one round, is fixed throughout the tree. Write b(t) for this limit for set t, and I(e,r) for the indices t tagged r containing both endpoints of e.

### A certificate for one case

A case has allowed rounds D(e) for each pair. Empty D(e) implies impossibility. Otherwise take any integer y(i,r), of either sign, for every team in every round, and any nonpositive integer z(t) for each tagged set. Let K = 10,000. Compute

    p(e) = min over r in D(e) of
           [K c(e,r) − y(i,r) − y(j,r) − sum_{t in I(e,r)} z(t)]
    V = sum_e p(e) + sum_{i,r} y(i,r) + sum_t b(t) z(t),

where e = {i,j}. For every schedule in this case, apply the defining inequality for p(e) to its actual round. Sum over pairs. Each y appears exactly once. Each z(t) appears as many times as there are games within t, hence at most b(t) times. As z(t) ≤ 0, the contribution is at least b(t)z(t). Consequently the cost times K is at least V. Testing **V > K(10,850 − 1)** proves the desired cost floor by integrality. There is no rounding tolerance.

### Covering all schedules

Initially all D(e) contain every priced round. A branch names one pair e and one round r. The first child fixes e to r and removes r from all other pairs meeting e. The second child removes r only from D(e). Every feasible schedule represented at that node lies in one child, according to whether it uses (e,r). No schedule in the first child could use another pair meeting e in that round. Induction up the finite tree from the leaf bounds proves the theorem. No choice of branching order, claimed optimum of a relaxation, or success report from an optimizer enters this argument.

### Encoding and verification

Number pairs from 0 in lexicographic order of their increasingly written endpoints. The first 325 exact cover rows represent these pairs, followed by row 325 + 26r + i for team i in round r.

* In [lower.txt](cert/lower.txt) line 1 gives the scale and claimed scaled value of an auxiliary unbranched certificate. Line 2 gives pair prices and lines 3–27 give team prices, one round per line. Each subsequent line gives a positive multiplier followed by exact cover row numbers for an odd set. For the tree only the row numbers and their grouping matter. Each group is checked to consist of distinct team rows in one round.
* In [tree.txt.xz](cert/tree.txt.xz), decompress as text and read in preorder. A line `B h` has h = 25e + r and is followed by the two subtrees in the order above. A line `L` followed by integers is one leaf. It lists the 650 y values, round first and then team, followed by the z values in the order of the sets. Pair prices are recomputed from scratch. Both checkers require a complete tree with no extra nodes.
* [check_tree.py](check_tree.py) filters lists of available games and evaluates the minimum for every pair. [verify.cpp](verify.cpp) uses masks of permitted rounds, charging each price to its incident games before minimizing. Both check the sign and numerical inequality for every finite leaf. All tree arithmetic is exact. In C++ each coefficient has absolute value at most 10⁹, there are at most 1,000 sets, each b is at most 13 and each original price at most 1,000. Even 325 terms of size 1.01 × 10¹² plus the entire constant of absolute value below 1.4 × 10¹³ fit signed 64 bits.
* Separately, `check.py` verifies the auxiliary certificate by checking every directed game's column inequality with the stated pair prices and subtracting the positive multipliers for sets containing both team rows. For its more general row numbering, any game using at least two rows in a set counts once, so the same counting bound applies since no row can be used twice. Summation gives 1,057,037,904 / 100,000 and thus 10,571. The stronger tree uses fresh prices throughout. The checkers traverse 25,909 nodes including 12,955 leaves and report the weakest finite V as 108,490,691. Dividing by 10,000 gives 10,849.0691, sufficient to round up to 10,850.

Since 100 × 11,712 = 1,171,200 < 1,171,800 = 108 × 10,850, the witness is strictly less than 8% above the minimum. Costs from 10,850 through 11,711 have not all been excluded.
