# What if the scheduler knew the outcomes?

A tempting shortcut is to prove that every full outcome has some safe order and try to extract a policy. The quantifiers matter. Here is a precise positive result and a limitation on that approach.

Fix all pair outcomes. Call an order safe along that path if both players pass the paper's interval test before each match, with the test still considering all possible future results. This is an offline combinatorial property. No player is assumed to know future results.

**Every complete round robin with prescribed results has an order in which the two participants' own score intervals intersect before every match.** In particular it has a safe order. Here and below the guarantee applies along the prescribed path. There is no assumption of an online continuation for any other results.

Start with all games played. Restore (mark unplayed) any played pair for which the two intervals would intersect *after* restoration. This lowers the winner's lower endpoint and raises the loser's upper endpoint by one. We claim this can never get stuck with any played games left, even with arbitrary choices among the qualifying pairs.

Suppose we are stuck. Use integer intervals now, so $`|I_i|=r_i+1`$. Any two players with intersecting intervals have already had their mutual game restored, since otherwise it could be restored now. Consequently each $`I_i`$ meets at most $`|I_i|`$ intervals counting itself.

There is a bijection assigning each player $`i`$ an integer $`x_i\in I_i`$ among the $`n`$ possible scores. Indeed in any subfamily choose one interval, remove it and all intervals meeting it, and repeat until none remain. Each chosen interval contains at least as many integers as the number removed at that step. The chosen intervals are pairwise disjoint. Hence the union of the subfamily has at least its cardinality in integers. Apply Hall's marriage theorem.

For each $`i`$, every integer in $`I_i`$ is now assigned to a different player whose interval meets it. These exhaust the bound $`|I_i|`$, so **every** player $`j`$ meeting $`I_i`$ has $`x_j\in I_i`$. In particular intersection is transitive. Two intervals meeting $`I_j`$ both contain $`x_j`$. The classes are therefore blocks of identical intervals, each consisting precisely of the integers assigned to its class. They partition the scores into consecutive blocks. All within-block pairs are restored and no between-block pair can be restored already, since every player has used up all $`r_i`$ restored pairs within its own block.

If there are two or more blocks, all players of the lowest block have score zero in the still played games. Thus a player in the next block has beaten every member of the lowest block. Restoring any such pair lowers the higher player's lower endpoint to the highest integer of the lowest block, giving an intersection. This contradicts standstill. A single block means all games have been restored. Reading the restorations in reverse order proves the claim. For an empty field there is nothing to do.

**At a partial history, safety in hindsight need not imply online feasibility.** Consider five players $`a,b,c,d,e`$. Play the following matches in order, winner first.

```math
ba,\ ca,\ cb,\ db,\ dc,\ ec,\ ed.
```

This leaves $`ad,ae,be`$ with intervals $`[0,2],[1,2],[2,2],[2,3],[2,4]`$ respectively for the five players. The prefix passes the test, since these intervals still have a common point.

* Starting with $`ad`$ allows $`a`$ to beat $`d`$ and $`e`$ to win out, making $`e`$'s last game irrelevant to it. Starting with $`be`$ admits the reflected defeat of the policy.
* Starting with $`ae`$ allows $`e`$ to win. Now $`a`$ needs $`b`$ and $`e`$ needs $`d`$. On $`ad`$, let $`a`$ beat $`d`$ to strand $`e`$. On $`be`$, let $`b`$ beat $`e`$ to strand $`a`$.

Yet a scheduler with advance information can always succeed. Play $`ae`$ first if $`a`$ wins it, since then all remaining intervals meet the finished score 2. If $`e`$ wins it, it is still safe to start with $`ae`$ provided either $`d`$ will beat $`a`$ or $`e`$ will beat $`b`$. Play one of those favorable games second, which leaves the witness for the last game in place. In the remaining case play $`ad,be,ae`$ in that order. The intervals for the last game are $`[1,2]`$ and $`[2,3]`$.

This rules out induction based solely on the existence of safe orders for individual completions. It says nothing against a strategy avoiding the displayed history.

## Even direct comparisons in hindsight do not suffice

A second five-player example makes the separation stronger. Again list the winners first, with $`a,b,c`$ now left to play a triangle.

```math
da,\ ea,\ bd,\ eb,\ cd,\ ce,\ de.
```

The intervals are $`[0,2],[1,3],[2,4],[2,2],[2,2]`$. All contain 2, so the prefix even allows direct comparison at every match.

* Start with $`ab`$. Let $`a`$ win, then have $`c`$ win out. After one further game $`c`$ has score 3 and everyone else's ceiling is at most 2. Starting with $`bc`$ admits the reflected defeat.
* Start with $`ac`$. Let $`c`$ win. If $`ab`$ is next let $`a`$ win, isolating $`c`$. If $`bc`$ is next let $`b`$ win, isolating $`a`$.

Thus even third-party witnesses cannot save an online continuation. Yet every specification of the three results has an order with direct comparisons. If $`a`$ beats $`c`$, play that game first. Both intervals are then contained in $`[1,3]`$ and contain 2, and $`b`$ still has $`[1,3]`$. The remaining two games have direct comparison in either order, since $`b`$ retains 2 after one game. If $`c`$ beats $`a`$, play that game first and follow it with $`ab`$ if $`b`$ beats $`a`$, or with $`bc`$ if $`c`$ beats $`b`$. The first of these leaves $`b`$ with ceiling 3 for $`c`$, the second leaves $`b`$ with lower endpoint 1 for $`a`$. If neither applies, play $`ab,bc,ac`$. The middle game finds $`b`$ at $`[1,2]`$ and $`c`$ at $`[2,4]`$, and the last game finds $`a`$ at $`[1,2]`$ and $`c`$ at $`[2,3]`$.

The [referee’s exhaustive check](audit-opus/five.py) solves both three-game positions and tests all eight completions of each. The path example shows failure even without a cycle in the residual graph. The triangle shows failure even for a residual clique admitting a direct-comparison order for each orientation.
