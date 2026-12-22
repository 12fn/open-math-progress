# A necessary amount of play among unfinished players

**Theorem.** There are absolute constants $`c>0`$ and $`N`$ such that for every $`n\ge N`$, every strongly relevant policy has a history at which at least $`cn^2`$ games have already been played **between players who both still have games left**.

The proof gives no explicit values for $`c`$ or $`N`$. This rules out an entire class of potential inductive constructions, including keeping a clique of unfinished players with just a bounded number of exceptions. It does not prove existence or nonexistence of unrestricted policies.

## A local bound

Write $`I_i=[s_i,s_i+r_i]`$ for the closed real score interval of player $`i`$. Every outcome shortens one interval from the left by one unit and one from the right by one unit. Intervals never grow. The following statements apply at every node from which strong relevance is guaranteed.

1. Every unit segment $`[t,t+1]\subset I_i`$ with integral endpoints meets some $`I_j`$, $`j\ne i`$. Otherwise prescribe the outcomes of $`i`$'s next $`r_i-1`$ games to include exactly $`t-s_i`$ wins, choosing other results arbitrarily. At its last game its interval is exactly this segment, isolated from everyone else.
2. If the union of all intervals covers a nonempty closed real segment $`[a,b]`$ with integer endpoints, and exactly $`k`$ players have intervals meeting it (including at the endpoints), then

   ```math
   b-a\le 3(k-1).
   ```

Here is a proof of 2 by induction on $`k`$. For positive length we have $`k\ge1`$. Zero length with at least one interval is immediate. For one player use 1. For larger $`k`$ we first treat the case where **different** players can be chosen covering $`a`$ and $`b`$, respectively. In fact the bound then is $`3(k-1)-1`$ for positive length. Force the first always to lose and the second always to win, compatible even in their mutual game. Keep going until either coverage breaks or fewer than $`k`$ intervals meet the segment. As long as neither happens, the two designated players keep covering their endpoints. Indeed the first cannot pass below $`a`$ without leaving the segment entirely, and likewise at $`b`$. If such a departure causes the stopping event, an endpoint could be lost as well.

The event must occur by the end since finitely many points cannot cover a positive length. Clip the new intervals to the segment and omit empty intersections. Let $`q`$ be the number remaining, $`d`$ the number of connected components of their union, and $`D`$ the total length lost from the segment. Then $`D\le2`$, since just two unit pieces were removed. If $`q=k`$, both endpoints survive, so $`d\ge2`$. Otherwise $`q\le k-1`$. When $`q>0`$ we thus have $`q-d\le k-2`$, also true if $`q=d=0`$. Each component is covered by fewer than $`k`$ players, and the counts sum to $`q`$ since no interval straddles two components. Induction gives

```math
b-a\le D+3(q-d)\le 2+3(k-2).
```

It remains to treat a single common, exclusive owner of both endpoints. Assume $`b-a\ge2`$, since shorter lengths already satisfy the claim. Wait until this player's interval first ceases to cover one of them. Until then the others can only shrink and the common owner covers the whole segment. Suppose it loses $`a`$ by winning, with the other case obtained by reflection. Just before the match another player must meet $`[a,a+1]`$ by 1. Its lower endpoint is exactly $`a+1`$ by exclusivity and integrality. This player still covers $`a+1`$ afterwards, since the only other change can be a reduction of an upper endpoint. The common owner still covers $`[a+1,b]`$. Apply the distinct-owner bound to this shorter segment if the count is still $`k`$, and ordinary induction if it has decreased. Adding back one proves 2.

## Proof of the theorem

Suppose otherwise, and take a sequence of winning policies with $`n\to\infty`$ along which even the maximum number of such already played games is $`o(n^2)`$. Call players with games remaining active. At any snapshot with $`M`$ active players, all but $`o(n)`$ of them have remaining degree $`M-o(n)`$, since the sum of the numbers of missing neighbors is $`o(n^2)`$. The same error estimate works for counts of remaining neighbors in any subset. All asymptotic errors below may be taken uniform over the players outside the stated exceptional sets (for example discard those missing more than $`\sqrt{1+2H}`$ neighbors if $`H`$ is the maximum number of missing pairs).

We build a history in a fixed finite number of stages. Pass to subsequences as needed so all finitely many normalized counts and score parameters used at stage boundaries converge. Scores and intervals in what follows are divided by $`n`$. Statements about a group concern all but $`o(n)`$ of its players unless specified. Exceptional players are always included in the actual game. They can contribute only $`o(n)`$ intervals to any count. In particular, by 2 a segment covered by a player's interval and meeting only $`o(n)`$ intervals must have normalized length $`o(1)`$ (round inwards to integral scores before applying 2).

At a stage boundary we have $`M/n\to m>0`$. The active players are partitioned into groups of positive limiting sizes (fractions of $`n`$), with the following properties.

* In each group the current intervals converge uniformly, apart from exceptions, to a common interval $`[a,a+m]`$. These limiting intervals are pairwise disjoint with positive gaps.
* The scores of the finished players, apart from exceptions, are within $`o(1)`$ of a fixed finite set of points.

Initially one group satisfies both properties. We will increase the number of groups by one at each stage. We describe how we keep every new group of positive limiting size even when a policy tries to exhaust one group first.

Choose a group of size tending after normalization to $`g>0`$, with limiting lower endpoint $`a`$. Split it into two equal halves up to rounding, called low and high. Put all other active players in a middle class, retaining their original group labels. In this stage always have high defeat middle and low, and middle defeat low. Within each of the three classes, keep a fresh counter of wins minus losses in within-class games this stage for each player. Give the win to the smaller counter, breaking ties arbitrarily. At every time the sum of squares of these counters over all players, including those finishing, is at most $`n^2`$, since a match increases it by at most two. Thus at any snapshot all but $`o(n)`$ counters are $`o(n)`$ (discard magnitudes above $`n^{3/4}`$). This is a single adversarial rule valid throughout the stage.

The prospective finished scores are consequently concentrated at

```math
z_L=a+g/4,\qquad z_H=a+m-g/4,\qquad
 z_B=a_B+m/2
```

for the two halves and each unsplit group $`B`$ with old lower endpoint $`a_B`$. Indeed at the start only $`o(n)`$ previous games per typical active player are missing from the complete residual graph. A low player gets half its within-low games and no outside wins. A high player gets half its within-high games and all outside wins. A middle player gets half the within-middle games plus all games against low. More precisely, at **any** snapshot the intervals of typical players who started the stage in a given group or half contain their corresponding $`z`$ up to $`o(1)`$, including those who have finished. To see this, give the player its prescribed cross-class results and half the remaining within-class games as fractional wins. The resulting score lies in its interval and differs from $`z`$ by $`o(1)`$ by the counter estimate. This argument needs no assumption about a later snapshot.

Choose a fixed $`0<m'<m`$ sufficiently small that $`4m'`$ is less than the distance between any two distinct points of the finite set consisting of the old finished-score limits and all new $`z`$'s. Also take $`m'<g/16`$. Stop the stage when the active count first falls to at most $`m'n`$. It decreases by at most two per match, so its normalized limit is $`m'`$.

No new group can have $`o(n)`$ players at this stop, even on a subsequence. If it did, take an earlier snapshot when that group's remaining size is still $`o(n)`$ but dominates the exceptional counts. Such a size exists by taking, for example, the ceiling of the geometric mean of $`n`$ and one plus the stop count plus the uniform bounds on the numbers of exceptions at the start and at a snapshot, allowing an overshoot of two. At that snapshot there is a typical active member with interval length at least $`m'-o(1)`$. For an unsplit group this interval is separated from all typical active players in other groups by the old gaps, by nesting. For low, if low is the vanishing group, every typical active high player has already beaten all but $`o(n)`$ low players, so has score at least $`a+g/2-o(1)`$. The chosen low interval comes within $`o(1)`$ of $`z_L=a+g/4`$. Hence it contains a subsegment of length at least $`m'/3`$ separated from high as well, by taking the longer direction from a point near $`z_L`$. For high the reflected argument uses the fact that every typical active low player has lost to all but $`o(n)`$ high players, so its upper endpoint is at most $`a+m-g/2+o(1)`$. Thus in every case we have a positive-length segment free of typical active intervals from other groups. Remove small neighborhoods of the finite set of old and new finished-score limits. Some subsegment of length bounded below by a positive constant remains, since the set is finite. It meets only $`o(n)`$ intervals. This contradicts 2.

At the stop the surviving intervals in each group have a common limiting lower endpoint after taking subsequences. Indeed the numbers of within-class games played this stage and cross-class games played against each class by a typical survivor equal the corresponding class sizes at the start minus the surviving class sizes, up to $`o(n)`$, by the missing-neighbor estimate at the two boundaries. The counter estimate then gives the assertion. These limiting intervals have length $`m'`$ and contain their respective $`z`$'s. The $`z`$'s for different groups are distinct, and their separation makes the intervals disjoint. The finished scores satisfy the required finite-set property. This completes the stage.

Finally, at such a stop a limiting interval can contain at most one finished-score limit. On its longer side away from that point we can take a segment of length arbitrarily close to $`m'/2`$ in the interior avoiding all finished-score limits. For large $`n`$ this segment is covered by a typical surviving interval, and only members of its group and $`o(n)`$ exceptions can meet it. By 2 the group's limiting size is at least $`m'/6`$. After six stages seven groups would have total size at least $`7m'/6>m'`$, a contradiction. $`\square`$
