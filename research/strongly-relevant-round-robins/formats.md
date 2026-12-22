# Quantitative bounds for three scheduling rules

Count bad appearances as in [the extremal theorem](extremal.md), one per participant without a stake at a match. Here $`n\ge 15`$ suffices throughout. The fixed and balanced impossibility results in §§6.1 and 6.3 of [Faella and Sauro](https://doi.org/10.1007/s10458-020-09483-6) motivate quantitative versions. Their weakly relevant format in §6.2 motivates the third result.

The [referee’s refinement](refinements.md) also gives a linear advantage counting each match once.

## Fixed schedule

For **every fixed order** some outcomes force at least $`(n-7)/2`$ bad appearances and at least $`(n-9)/2`$ distinct matches containing them.

At each snapshot let $`D,E`$ be the largest and second largest remaining degrees, including repetitions. Take the first time $`2D+E\le n-5`$. Each of $`D,E`$ can drop by at most one in a single match, so $`2D+E\ge n-7`$. Let $`a,b`$ be two players with those degrees. Prescribe all losses for $`a`$ and all wins for $`b`$. Within the remaining players orient the games played before the snapshot so each has numbers of wins and losses differing by at most one in those games. This is possible on every graph. Add a dummy vertex joined to the vertices of odd degree, orient along an Euler tour in each nontrivial component, then remove the dummy vertex.

Each remaining player has already played at least $`n-3-E`$ matches within that group. Hence each has at least $`\lfloor(n-3-E)/2\rfloor\ge D+1`$ wins and as many or more than this lower bound in losses. Their intervals all avoid $`[0,D]`$ and $`[n-1-E,n-1]`$, which are disjoint. Thus $`a,b`$ are isolated, accounting for at least $`D+E\ge(n-7)/2`$ appearances. Only their mutual match could be counted twice. The prefix graph used for prescribing results was independent of the outcomes, which is why this argument needs a fixed schedule.

## Bounded difference in games played

Suppose that along every path at every time the difference between the largest and smallest numbers of games already played is at most $`B`$. Put $`p=\lfloor(n-1)/2\rfloor`$. Some outcomes force at least

```math
2\max(0,\lfloor(p-B-1)/2\rfloor)
```

bad appearances. In particular a strongly relevant policy must allow a difference of at least $`p-2`$. With full rounds one can take $`B=1`$ for even $`n`$, and $`B=2`$ for odd $`n`$, where each round has a bye, forcing at least $`n/2-O(1)`$ bad appearances, with at most one duplication in counting distinct matches.

Indeed fix a player to lose out and a second to win out, with the others balanced within their group as above, now for the entire tournament. The middle players finish with at least $`p`$ wins and $`p`$ losses. These outcomes are compatible with any adaptive policy. When the losing player has $`r>0`$ games left, the others have at most $`r+B`$. Every other player has at least $`p-r-B`$ wins already. If $`2r+B<p`$, the loser is isolated. This accounts for the indicated number of final games of that player, and reflection gives the same for the winner along the same path.

## One player reserved until the end

Suppose all games among $`n-1`$ players must be played before a designated last player plays at all. The minimum over adaptive policies of the worst total bad appearances is exactly

```math
\lfloor n/2\rfloor-2.
```

The same is true counting distinct matches with a bad appearance. One can guarantee that only the designated player can ever lack a stake.

Write $`m=\lfloor n/2\rfloor`$. Call the designated player the center and the others leaves. All prefix games are strongly relevant because the center's interval covers every score. To see the lower bound, prescribe a balanced tournament among the leaves using the Euler argument. Let $`u`$ be the greatest leaf score, equal to $`m-1`$ for even $`n`$ and $`m`$ for odd $`n`$. Have the center win out. No leaf can exceed $`u+1`$ even with its game pending. After $`u+2`$ wins the center is isolated for its remaining $`n-1-(u+2)=m-2`$ games.

For the upper bound, a leaf entering this phase with $`s`$ points has interval $`[s,s+1]`$ until its game. A leaf whose score is repeated among leaves is permanently protected by a leaf with the same initial score, even after the latter finishes. For each remaining leaf with a unique score require the center's current interval to contain its unit segment, allowing at most one exception whose segment meets the center at just one endpoint. Initially there is no exception. Play the exception if present, otherwise choose freely. When the center's interval shrinks at one end, at most one distinct previously contained unit segment comes to touch it only at an endpoint, and none loses contact. This proves the invariant. Every leaf therefore has a stake in its last match.

For even $`n`$ the single-record estimate $`n-1-d>n/2`$ from the extremal proof gives $`d\le m-2`$ for the center. For odd $`n`$, only isolation with $`m-1`$ games left needs to be excluded. The odd case of that proof shows that for such isolation at the bottom every leaf must already have at least $`m`$ points. If any leaf entered this phase with at most $`m-2`$ this is impossible. Otherwise at least $`m`$ leaves entered with exactly $`m-1`$ points, since the $`2m`$ leaves averaged $`m-1/2`$. Reserve one of those repeated scores until the last two games, preventing this isolation. Use the reflected rule at the top, reserving if necessary one leaf initially on $`m`$ points. Neither reserved leaf can be a unique-score exception, so the two reservations respect the priority rule. This proves the upper bound.

This uses the idea in §6.2 of isolating the last player in the calendar and exploiting repeated scores. It gives a different order within the second phase and a sharp guarantee for this restricted class. Freedom to interleave the center's matches with other games is essential to any positive answer in large fields.

## A strict linear advantage from adaptivity

For the **appearance count**, every fixed order on $`n\ge1000`$ players has a path with at least $`0.52n-4`$ bad appearances. Thus the adaptive reserved-player policy saves a linear number in the worst case compared with the best fixed order. A match with two such participants counts twice for this comparison. The [separate match bound](refinements.md) saves a linear number even when each match counts once.

Return to the first snapshot with $`2D+E\le n-5`$ in the fixed-order proof. If $`E\ge0.04n`$, that proof already gives

```math
D+E\ge (n-7+E)/2\ge0.52n-3.5.
```

Otherwise $`D>(0.96n-7)/2`$. Move forward to the first snapshot with largest degree $`\lfloor0.41n\rfloor`$. The second largest degree is still below $`0.04n`$, since degrees can only decrease. Let $`a`$ be the player of largest degree. We prescribe the **whole prefix** using this later snapshot, independently of the result choices in the first proof.

Among the pending opponents of $`a`$ pick players one by one until the sum of their remaining degrees first reaches $`0.11n`$. This is possible since every such opponent contributes at least one. The chosen set $`S`$ has at most $`0.11n+1`$ members and degree sum less than $`0.15n`$. Let $`C`$ be everyone outside $`S`$ and $`a`$.

Give $`a`$ all losses. Balance the played games internal to $`C`$ by Euler tours as before. Each player of $`C`$ has played at least $`|C|-1-0.04n\ge0.85n-3`$ games in that group. Hence each has at least $`0.425n-2`$ wins and at least that many losses already, whatever happens in the other games. Their intervals lie strictly between $`\lfloor0.41n\rfloor`$ and $`\lceil0.58n\rceil`$.

Assign the players in $`S`$ consecutive **disjoint** blocks of integers starting at $`\lceil0.58n\rceil`$, using $`1+d_i`$ integers for a player of remaining degree $`d_i`$. They require fewer than $`0.26n+1`$ integers, so the largest assigned integer is at most $`0.84n+2`$. To realize these as their exact intervals, orient played games inside $`S`$ arbitrarily. Each member already has fewer than $`0.11n+1`$ wins this way, has not played $`a`$, and has at least $`|C|-0.04n\ge0.85n-2`$ played games against $`C`$. Orient those games independently for each member of $`S`$ to bring its current score to the start of its block. The estimates ensure this is possible.

Thus $`a`$ and all members of $`S`$ are isolated simultaneously. They contribute at least $`\lfloor0.41n\rfloor+0.11n`$ bad appearances, as required. The constants here were chosen for slack.
