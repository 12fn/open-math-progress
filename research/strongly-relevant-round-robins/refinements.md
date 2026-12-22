# Small fields and a gap for fixed orders

> **Status — written by an AI referee and checked by one more AI session.** No human review. The referee gave the three-case proof below and used a floating-point solver for small odd fields. The second session checked the arguments line by line and wrote two independent programs. [odd.py](checks/odd.py) replaces the solver with an exact finite proof. [orders.py](checks/orders.py) tests the constructions on examples. The all-size bounds rely on the arguments here and in [formats.md](formats.md).

Count a match once when at least one participant lacks a stake. Count an appearance for each such participant.

## Where the maximum starts

Over all orders and results, the largest match count is $`n-4`$ for even $`n`$ and $`n-5`$ for odd $`n`$, for every $`n\ge6`$. The largest appearance count is the same except at seven, where it is three. At five the maxima are one match and two appearances. Through four both maxima are zero, since the single-record estimate $`n-1-d>n/2`$ precludes positive remaining degree.

Use the [isolation proof and constructions](extremal.md). For even $`n=2m\ge6`$ the single-record bound gives $`d\le m-2`$. With two records and only one unused score, the last degree is at most one, so $`R\le m-1\le 2m-4`$. With at least two records in all other cases, $`k+q\ge4`$. This proves the upper bound, and the even construction works down to $`m=3`$. The odd construction gives the lower bound on matches down to seven. Odd sizes from 15 up already have the upper bound.

At five, let three players beat one another cyclically. All three beat A and lose to B. Leave AB for last. The three finish on 2, between the disjoint intervals $`[0,1]`$ and $`[3,4]`$. This is the fixed-order obstruction of Faella and Sauro.

At seven, use five players who each win twice among themselves. Pick one, C. B beats the other four and loses to C. A loses to those four. Only AC and AB remain. A is isolated at $`[0,2]`$, C has $`[3,4]`$, B has $`[4,5]`$, and the other four have 3. Let A beat C. Now B too is isolated before AB. This gives three appearances in two matches.

### An exact exclusion for the small odd sizes

Here are the details needed to audit [odd.py](checks/odd.py). The aim is to exclude each of the following possibilities.

* At 5 and 7, respectively, at least 3 and 4 appearances, **or** exactly 2 and 3 appearances with no match counted twice.
* At 9, 11 and 13, at least $`n-4`$ appearances.

As in the isolation proof, label the $`k`$ recorded players in time order, breaking simultaneous ties arbitrarily. A record $`[a,b]`$ contributes $`b-a`$ appearances, one for each game remaining to that player at that time. Since $`R=n-k-q`$ and $`q\ge1`$, at most three records need consideration. The single-record estimate gives $`1\le b-a\le(n-3)/2`$.

1. Enumerate ordered lists of pairwise disjoint integer intervals of those widths. Choose each recorded player's final score in its own interval. Unrecorded players finish in the unused scores and can be labeled in increasing order of score. The score sum is $`\binom n2`$. The lowest $`r`$ scores sum to at least $`\binom r2`$ by internal games. No sufficiency theorem for score sequences is needed.
2. Work backwards through the records. Keep a set of oriented pairs forced to be pending, initially empty. At a record $`[a,b]`$ of player $`i`$ with final score $`f`$, exactly $`f-a`$ wins and $`b-f`$ losses by $`i`$ are still pending. Include all its already forced pairs and try every way to fill the deficits with distinct other opponents. In a case requiring distinct matches, reject any already forced pair touching $`i`$. That game would count both here and at a later record.
3. Undo only the forced pairs from the final scores. Start each interval at the final point, lower the winner's left endpoint and raise the loser's right endpoint for each undone pair. Reject endpoints outside $`[0,n-1]`$. For each record up to and including the current one, reject if its recorded interval meets the reconstructed interval of any other player.

To see why the last test is necessary, follow a genuine history backwards. The forced pairs are a subset of the pairs then pending, since every later pending match was still pending then. Undoing just this subset produces **subintervals** of the actual intervals. At each earlier isolation all other players already avoided the recorded interval and their intervals have only shrunk since. Thus the actual choices survive every test. An empty search proves impossibility even though a surviving candidate might fail to describe a real history.

After the score tests the numbers of candidates, counting the ordered intervals as well, are 4, 26, 56, 114 and 200 in increasing order of field size. None survives. The program also constructs and scores examples attaining the stated values at each of these sizes. All operations use integers.

## Counting matches in a fixed order

**Theorem.** For $`n\ge150`$, every order fixed in advance has some results with at least $`0.52n-5`$ counted matches. The [adaptive rule with a reserved player](formats.md) guarantees at most $`\lfloor n/2\rfloor-2`$. Thus for $`n>150`$ the difference in worst cases is at least $`0.02n-3>0`$.

Because the order is fixed, we may inspect the entire sequence of remaining graphs before assigning any outcomes. Write $`D\ge E`$ for the two largest remaining degrees with multiplicity. Both decrease by at most one per game. Put $`e=\lfloor n/25\rfloor`$. Let $`t_1`$ be the first snapshot with $`2D+E\le n-5`$ and $`t_2`$ the first with $`E\le e`$. To balance a graph of played games, orient it with wins and losses differing by at most one at each vertex, as in [the Euler tour argument](formats.md).

### A. The first threshold comes no later than the second

At $`t_1\le t_2`$ we have $`E\ge e`$ and $`2D+E\ge n-7`$. Make a player of degree $`D`$ lose out and a different player of degree $`E`$ win out, including all earlier games. Balance the prefix among the rest. The fixed-order proof in [formats.md](formats.md) isolates both at this snapshot. Only their mutual match can be counted twice. The distinct count is at least

```math
D+E-1\ge(n-7+E)/2-1>0.52n-5.
```

Otherwise at $`t_2<t_1`$ we have $`E=e`$ and $`2D+E\ge n-4`$. Choose a player A of degree $`D`$.

### B. At the second threshold A has at most 0.58n games left

Make A lose every game and a player B of degree $`e`$ win every game. Balance the played games among the rest. Each of these players has at least $`w=\lfloor(n-3-e)/2\rfloor`$ wins and at least that many losses within this group. Since $`w>e`$ and $`D<n-1-e`$, B is isolated at $`[n-1-e,n-1]`$.

A is isolated with $`w-1`$ games left, since every other score is then at least $`w`$. This snapshot is still ahead or current because $`D\ge(n-4-e)/2\ge w-1`$. Subtracting one for a possible common match gives at least

```math
e+w-2\ge n/2+e/2-4>0.52n-5.
```

### C. At the second threshold A has more than 0.58n games left

Wait until A has $`D'=\lfloor0.58n\rfloor`$ games left. Nobody else has degree above $`e`$. In order of A's forthcoming games, take opponents until the sum $`Z`$ of their degrees at this snapshot reaches $`0.08n`$. Each contributes at least one and at most $`e`$, so this is possible. The chosen set $`S`$ has size $`s<0.08n+1`$ and $`0.08n\le Z<0.12n`$.

A loses every match. Balance the prefix internal to the $`n-1-s`$ other players outside $`S`$ and A, called the core. Each core player already has at least

```math
w=\lfloor(n-2-s-e)/2\rfloor\ge0.44n-2
```

wins and at least the same minimum number of losses. Thus each ceiling is at most $`0.56n+1\le D'`$. Starting at $`D'+1`$, assign consecutive disjoint blocks of $`1+d`$ integers to the players in $`S`$ of degree $`d`$. The last integer is $`D'+s+Z<0.78n+1`$.

These are attainable intervals. No member has played A. Choose the played results within $`S`$ arbitrarily, giving each fewer than $`0.08n`$ wins. Each also has at least $`n-1-s-e>0.88n-2`$ played matches against the core, enough to raise its score to its assigned left endpoint. These choices involve separate pairs and preserve the core bounds.

Every member of $`S`$ is now isolated. Their pending games include $`s`$ against A and at least $`(Z-s)/2`$ others. A is isolated for its last $`L=w-1`$ games. These avoid $`S`$ because the next $`s`$ opponents of A are precisely $`S`$ and $`D'-s>0.5n-2\ge L`$. All other outcomes may be arbitrary. The count is at least

```math
L+s+(Z-s)/2\ge n/2+(Z-e)/2-5/2\ge0.52n-2.5.
```

The independent program counts missing stakes from the actual score intervals in 64 fixed orders at eight sizes between 150 and 251. It locates the thresholds backwards and balances by following trails. Cases A, B and C occur 16, 16 and 32 times. It also checks 72 sample paths of the adaptive rule. These tests illustrate the proof. They do not exhaust orders or outcomes.
