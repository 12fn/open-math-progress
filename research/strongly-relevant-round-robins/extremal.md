# How many participants can lack a stake along one path?

Here the order of play may be **arbitrary**. Count an appearance of a participant in a match as bad if that player lacks a stake under the paper's rule. A game may contribute zero, one or two. Write $`R`$ for the total along a complete path.

**Theorem.** For $`n\ge 15`$ the maximum of $`R`$ over all orders and outcomes is

```math
\begin{cases}
n-4 & \text{for even }n,\\
n-5 & \text{for odd }n.
\end{cases}
```

These are also the maximum numbers of matches with at least one bad appearance. Thus every schedule guarantees that all but at most this many games have a stake for both players. The question in the journal article asks whether a suitable adaptive choice can guarantee *zero*.

The formula is not valid for every small n: for five players the maximum is two appearances in one match.

See [the separately checked extension](refinements.md) for smaller fields, including the distinction at seven.

## Charging disjoint intervals

Say a player is isolated if its score interval meets no other player's interval. Use integral scores throughout. Record each player the first time it is isolated with positive remaining degree. Order simultaneous records arbitrarily. If the recorded interval has $`d+1`$ integers, the player contributes exactly $`d`$ bad appearances. Indeed isolation persists, and exactly these $`d`$ games remain. The recorded intervals are pairwise disjoint by nesting. Write $`k`$ for the number of records and $`q`$ for the number of integers from $`0`$ through $`n-1`$ outside their union. Then

```math
R=n-k-q.
```

For $`k>0`$ we have $`k<n`$ since each recorded interval has size at least two. Every unrecorded player's final score avoids every recorded interval. Thus $`q\ge1`$. At the time of the last record every unrecorded player's *current interval* is also contained in the leftover set. In particular, if $`q=1`$, the last record has $`d\le k-1`$ because all unrecorded players are already finished.

Here are two further bounds on a single record $`[s,s+d]`$. Let $`l`$ other players lie below it and $`h`$ above, so $`l+h=n-1`$. If $`l>0`$ their average upper endpoint is at least $`(l-1)/2`$ by their internal games, and strictly greater if any game against the recorded player remains. Each of their ceilings is at most $`s-1`$. Thus $`s\ge(l+1)/2`$, strictly in that latter case. Similarly for $`h>0`$ the number of losses $`n-1-s-d`$ is at least $`(h+1)/2`$, strictly if a game against that side remains. In particular

```math
n-1-d>n/2,
```

since one nonempty side has a strict bound. For $`k=1`$ this suffices for the theorem's upper bounds. For $`k=2,q=1`$, the last record contributes at most one and the same estimate suffices. In all other cases with $`k\ge2`$ we have $`k+q\ge4`$, proving the even upper bound.

## The extra unit for odd fields

Put $`n=2m+1`$, $`m\ge7`$. Every record has $`d\le m-1`$. Call a record of degree $`m-1`$ maximal. For such a record only one side can be nonempty, since otherwise the two bounds above would require the sum of wins and losses to exceed its value $`m+1`$. By reflecting all outcomes we can assume the nonempty side is above. Then $`s=0`$ since the player's losses exceed $`m`$ and $`s`$ plus losses is $`m+1`$.

At this snapshot the other $`2m`$ players already have at least $`m`$ wins each. The total number of games is $`m(2m+1)`$, so at most $`m`$ games are unplayed, of which $`m-1`$ touch the recorded player. **Every other player now has degree at most two.** Also every other player has at most $`m+1`$ wins since the $`m-1`$ pending games leave at most one win of slack above the lower bounds.

It remains to exclude $`k+q=4`$, $`R=2m-3`$.

* For $`k=2,q=2`$, the degrees must be $`m-1,m-2`$. A maximal record cannot come first by the degree bound. If it comes second, reflect so it occupies $`[0,m-1]`$. The earlier interval of size $`m-1`$ lies above it. At least one unrecorded player still has a game against the maximal player, so the two leftover integers are adjacent. They form either $`[m,m+1]`$ or $`[2m-1,2m]`$. In the former case the earlier player's lower endpoint is $`m+2`$, contrary to the win bound. In the latter case all $`2m-1`$ unrecorded players already have at least $`2m-1`$ wins each, impossible.
* For $`k=3,q=1`$, the last record has degree at most two. The first two degrees sum to at least $`2m-5`$, so both are at least $`m-4\ge3`$. Write $`t`$ for the single leftover score. At the second record there is still a game against an unrecorded player, whose interval contains $`t`$ and at least one other integer. That interval avoids both of the first two recorded intervals. Therefore the last recorded interval is adjacent to $`t`$.
  
  The $`2m-2`$ unrecorded players finish at $`t`$. Counting their internal games and at most three additional wins per player gives $`m-3/2\le t\le m+3/2`$. Reflect if needed so $`t=m-1`$ or $`m`$. The first two intervals each have at most $`m`$ integers. Since the last has at most three, there must be one of the first two on each side of $`t`$.
  
  If $`t=m-1`$, the right side has $`m+1`$ integers, so the last interval must be there, adjacent to $`t`$. The three recorded players' final scores are then at most $`m-2,m+2,2m`$ in order from left to right. Their sum is at most $`4m`$, whereas subtracting $`(2m-2)(m-1)`$ from $`m(2m+1)`$ requires $`5m-2`$.
  
  If $`t=m`$, reflect again so the last interval is on the right. The left interval is $`[0,m-1]`$, a maximal record. The other large interval starts at least at $`m+3`$. It cannot follow the maximal one by the degree bound, and cannot precede it by the win bound.

This proves the odd upper bound.

## Constructions

Use two special players, one who loses all games and one who wins all games. Call the others the core. Play the core games, the game between the two special players, and all but the specified pending games between the special players and the core. The order within this prefix does not matter.

* For $`n=2m+1`$ give the $`2m-1`$ core players a regular tournament, each beating the next $`m-1`$ cyclically. Leave both special players with the same $`m-2`$ pending opponents. The special intervals are $`[0,m-2]`$ and $`[m+2,2m]`$. Every core interval lies within $`[m-1,m+1]`$. Both special players are isolated for $`2m-4=n-5`$ distinct games in total.
* For $`n=2m`$ delete one vertex from the same regular tournament on $`2m-1`$ vertices. Of the $`2m-2`$ core players, $`m-1`$ have $`m-1`$ wins and $`m-1`$ have $`m-2`$. Leave the losing special player with $`m-2`$ opponents from the former set and the winning one with $`m-2`$ from the latter. Every core interval is contained in $`[m-1,m]`$. The special intervals are $`[0,m-2]`$ and $`[m+1,2m-1]`$. Again both are isolated for the entire suffix, giving $`2m-4=n-4`$ distinct games.

The upper bound on appearances and the lower bounds on distinct games yield both assertions.
