# Proof: the smallest quota without a minimum representation is 12

## 1. Words and statement

A **weighted game** is given by a quota q and weights $`w_1,\dots,w_n`$. We write [q; w]. All numbers are whole, q ≥ 1 and $`w_i\ge0`$. A group S of players **wins** if its total weight w(S) is at least q, and otherwise it **loses**. If [q; w] and [Q; x] have the same winning groups, they are two **representations** of the same game.

A representation [q; w] is **minimum** if $`w_i\le x_i`$ for every player i and every representation [Q; x] of the game. It is a **minimum-sum** representation if the sum of the weights is as small as possible.

A minimum representation is unique (as a list of weights), and it is then the only minimum-sum representation: any other one has every weight at least as large, and one of them larger.

If no group at all can win, then all weights 0 with quota 1 are minimum. We allow such games. They play no role.

**Theorem.**

- **(a)** If a game has a representation with quota at most 11, then it has a minimum representation.
- **(b)** Let [12; w] represent a game. Write 12 for every weight above 12, and leave out players of weight 0. The game has no minimum representation if and only if w consists of
  one 2, one 3, at least three 4s, at least two 6s, at least one 7, any number of 8s, 10s, 11s and 12s, and nothing else.
- **(c)** The smallest number of players in (b) is 8, and only [12; 7, 6, 6, 4, 4, 4, 3, 2] has 8 players.
- **(d)** Each game in (b) has exactly two minimum-sum representations. They differ by an exchange of the weights 2 and 3.

Part (c) is read off from (b): 1 + 1 + 3 + 2 + 1 = 8.

**By hand:** that the games in (b) have no minimum representation (section 2), part (d) (section 3), and part (a) for quotas up to 5 (section 5). **With the computer:** part (a) for the quotas 6 to 11, and that the list in (b) is complete (section 6).

## 2. The games in (b) have no minimum representation

Let [12; w] be a game from the list in (b), possibly with players of weight 0 in addition. Let [Q; x] be any representation of it. The players of weight 3 and 2 have some weights a and b in x. Put s = a + b.

**Step 1: s ≥ 5.** Let c be the weight in x of any player who has weight 4 in w.

- 7 + 3 + 2 = 12 wins and 7 + 4 = 11 loses. So c < a + b, that is, c ≤ s − 1.
- 4 + 4 + 4 = 12 wins. So Q ≤ 3(s − 1).

Let e be the weight in x of any player who has weight 6 in w.

- Take this player and another player of weight 6. The two together have 6 + 6 = 12 and win. The other one with the players of weight 3 and 2 has 6 + 3 + 2 = 11 and loses. So e > a + b, that is, e ≥ s + 1.
- 6 + 3 + 2 = 11 loses. So Q ≥ e + s + 1 ≥ 2(s + 1).

Together 2(s + 1) ≤ 3(s − 1), and this says s ≥ 5.

**Step 2: the players of weight 3 and 2 can change places.** Suppose not. Then there is a group R of other players that wins with the player of weight 3 and loses with the player of weight 2. So w(R) + 3 ≥ 12 and w(R) + 2 < 12, that is, w(R) = 9. But 9 is not a sum of numbers from 4, 6, 7, 8, 10, 11, 12: one number is not 9, two numbers give 8 or at least 10, and three numbers give at least 12.

**Step 3.** So w with the weights 3 and 2 exchanged is a representation too. If there were a minimum representation u, then the player of weight 3 would have at most 2 in u, and the player of weight 2 also at most 2. So s ≤ 4 in u. This contradicts Step 1. ∎

## 3. The two minimum-sum representations

We keep a, b, s, c, e from section 2. Let f, g, h, k, m be the weights in x of any player of weight 7, 8, 10, 11, 12 in w. Then

| in w | wins | loses | so |
|---|---|---|---|
| 4 | 4 + 4 + 4 | 4 + 4 + 3 and 4 + 4 + 2 | c ≥ 1 + max(a, b) |
| 3 and 2 | 7 + 3 + 2 | 7 + 4 | s ≥ 1 + c ≥ 2 + max(a, b), so a, b ≥ 2 |
| 6 | 6 + 6 | 6 + 3 + 2 | e ≥ 1 + s |
| 7 | 7 + 3 + 2 | 6 + 3 + 2 | f ≥ 1 + e |
| 8 | 8 + 4 | 7 + 4 | g ≥ 1 + f |
| 10 | 10 + 3 and 10 + 2 | 6 + 3 + 2 | h ≥ 1 + e + max(a, b) |
| 11 | 11 + 3 and 11 + 2 | 6 + 3 + 2 | k ≥ 1 + e + max(a, b) |
| 12 | 12 alone | 6 + 3 + 2 | m ≥ 1 + e + s |

By section 2, s ≥ 5. So max(a, b) ≥ 3, and then c ≥ 4, e ≥ 6, f ≥ 7, g ≥ 8, h ≥ 10, k ≥ 10 and m ≥ 12.

So the sum of the weights is smallest if s = 5 and all other weights are equal to their bounds, provided that this is possible. It is possible, in exactly two ways: s = 5 with a, b ≥ 2 means {a, b} = {2, 3}, and the other weights are then 4, 6, 7, 8, 10, 10, 12 with quota 12. This is w itself, or w with 3 and 2 exchanged, if every 11 is written as 10. An 11 may be written as 10: alone both lose, and together with any other player of positive weight (who has at least 2) both win. Players of weight 0 keep 0. So these are exactly the two minimum-sum representations. ∎

**What this says about single players.** In the example each player's own smallest weight is 7, 6, 6, 4, 4, 4, 2, 2. No representation has all of them at once.

## 4. Two lemmas

**Lemma 1 (players of weight 0, and players who win alone).** Let [q; w] be a game with a player p of weight 0 or of weight at least q. If the game without p has a minimum representation, then so has the whole game.

*Proof.* Let u be the minimum weights for the game without p.

If p has weight 0, then p never matters. Give p the weight 0. This is a representation, and it is minimum.

If p has weight at least q, then p wins alone. Let m be the largest u-total of a losing group of the other players (the empty group loses, so m ≥ 0). Then [m + 1; u] represents the game without p. Give p the weight m + 1. Now [m + 1; u and m + 1] represents the whole game. Let [Q; x] be any other representation. Without p it represents the game without p, so $`x_i\ge u_i`$ for all others. A losing group T with u(T) = m gives Q > x(T) ≥ u(T) = m. So Q ≥ m + 1, and $`x_p\ge Q\ge m+1`$, because p wins alone. ∎

So for (a) and (b) only weights from 1 to q − 1 matter. For (b), note the direction: if a game has no minimum representation, then it still has none after its players of weight 0 and of weight at least 12 are left out. The converse is not needed, because section 2 treats the games with all these players directly.

**Lemma 2 (exchange).** Let [q; w] be a game with weights from 1 to q − 1. Suppose that for each player i there are two groups U and R, without i and without a common player, such that w(U) = $`w_i-1`$ and w(R) = $`q-w_i`$. Then [q; w] is minimum.

*Proof.* R with i has weight q and wins. R with U has weight q − 1 and loses. So $`x_i\ge1+x(U)`$ in every representation x. We use induction on $`w_i`$. All players in U have smaller weight than i, so x(U) ≥ w(U), and $`x_i\ge1+w(U)=w_i`$. ∎

## 5. Quotas up to 5 by hand

For q = 1 every player has weight 0 or wins alone, so Lemma 1 is enough. For q = 2 to 5 let the weights be from 1 to q − 1, and let the total be at least q. The tables below cover all cases. Each row has one of two reasons:

- **same as**: the arrows give new weights, with a smaller quota, for the same game. Smaller quotas are done already.
- **exchange**: Lemma 2 applies. The entry "3: 2 / 1+1" says that for a player of weight 3 one can take U = {2} and R = {1, 1}. A dash is the empty group. The entry is needed only if there is a player of this weight.

A row may overlap with another row. "any" includes 0.

**Quota 2**

| 1s | reason |
|---|---|
| ≥2 | exchange 1: – / 1 |

**Quota 3**

| 1s | 2s | reason |
|---|---|---|
| ≤1 | any | same as quota 2, 1→1, 2→1 |
| ≥2 | any | exchange 1: – / 2 or 1+1; 2: 1 / 1 |

**Quota 4**

| 1s | 2s | 3s | reason |
|---|---|---|---|
| 0 | any | any | same as quota 2, 2→1, 3→1 |
| ≤2 | ≤1 | any | same as quota 3, 1→1, 2→1, 3→2 |
| ≤1 | any | 0 | same as quota 2, 1→0, 2→1 |
| ≥1 | ≥2 | ≥1 | exchange 1: – / 3; 2: 1 / 2; 3: 2 / 1 |
| ≥2 | ≥2 | any | exchange 1: – / 1+2; 2: 1 / 2; 3: 2 / 1 |
| ≥3 | any | any | exchange 1: – / 3 or 1+2 or 1+1+1; 2: 1 / 1+1; 3: 1+1 / 1 |

**Quota 5**

| 1s | 2s | 3s | 4s | reason |
|---|---|---|---|---|
| 0 | any | any | any | same as quota 3, 2→1, 3→2, 4→2 |
| ≤1 | ≤1 | any | any | same as quota 4, 1→1, 2→2, 3→2, 4→3 |
| ≤3 | 0 | any | any | same as quota 4, 1→1, 3→2, 4→3 |
| ≤1 | any | 0 | any | same as quota 3, 1→1, 2→1, 4→2 |
| ≤3 | ≤1 | 0 | any | same as quota 4, 1→1, 2→1, 4→3 |
| ≥1 | ≥2 | ≥1 | any | exchange 1: – / 2+2; 2: 1 / 3; 3: 2 / 2; 4: 3 / 1 |
| ≥2 | ≥1 | ≥1 | any | exchange 1: – / 1+3; 2: 1 / 3; 3: 2 / 1+1; 4: 3 / 1 |
| ≥2 | ≥2 | any | any | exchange 1: – / 2+2; 2: 1 / 1+2; 3: 2 / 2; 4: 1+2 / 1 |
| ≥4 | any | any | any | exchange 1: – / 4 or 1+3 or 1+1+2 or 1+1+1+1; 2: 1 / 1+1+1; 3: 1+1 / 1+1; 4: 1+1+1 / 1 |

*No case is missing for quota 5.* No 1s: row 1. One 1: with at most one 2 row 2, with two or more 2s and no 3 row 4, with a 3 row 6. Two or three 1s: with no 2 row 3, with one 2 and no 3 row 5, with one 2 and a 3 row 7, with more 2s row 8. Four or more 1s: row 9. For quota 4: no 1s row 1, one or two 1s with at most one 2 row 2, one 1 and more 2s row 3 or row 4, two 1s and more 2s row 5, three or more 1s row 6. ∎

[check_examples.py](check_examples.py) reads these tables from this file and tests every row and that no case is missing.

For the quotas 6 to 11 we know no short proof.

## 6. Quotas up to 12 with certificates

By Lemma 1 only weights from 1 to q − 1 matter. A game is then given by the numbers $`n_v\ge0`$ of players of weight v = 1, …, q − 1. There are infinitely many games, because the $`n_v`$ have no upper limit. We cut the set of all $`(n_1,\dots,n_{q-1})`$ into finitely many **boxes**. A box is given by limits $`l_v\le n_v\le h_v`$, where $`h_v`$ may be infinite.

**Certificates.** Let M be a list of players that contains a player p of weight v. Take winning groups $`S_j`$ and losing groups $`T_k`$ from M, with positive whole multipliers $`y_j`$ and $`z_k`$, and a whole number D ≥ 1. Let r be a whole number. Suppose:

1. for p: the sum of the $`y_j`$ with p in $`S_j`$, minus the sum of the $`z_k`$ with p in $`T_k`$, is at most D;
2. for every weight u in M, also for u = v: $`\sum_jy_jN_u(S_j)\le\sum_kz_kN_u(T_k)`$, where $`N_u`$ counts the players of weight u other than p;
3. $`Y\ge Z`$ and $`Z>D(r-1)`$, where $`Y=\sum_jy_j`$ and $`Z=\sum_kz_k`$.

**Lemma 3.** Then every player of weight v has weight at least r in every representation [Q; x] of every game that contains players with the weights in M.

*Proof.* Any player of weight v can play the part of p. Choose other players with the weights in M. We may permute the players of equal weight other than p. Winning groups stay winning, and losing groups stay losing, because this depends only on w. Take the average over all these permutations. Then the average of x(S) for a group S is $`x_p`$ (if p is in S) plus the sum of $`N_u(S)\,\bar x_u`$, where $`\bar x_u\ge0`$ is the average weight in x of the chosen players of weight u other than p. All winning groups have x at least Q and all losing ones at most Q − 1. So

```math
D\,x_p\ \ge\ \sum_jy_j\,\overline{x(S_j)}-\sum_kz_k\,\overline{x(T_k)}\ \ge\ YQ-Z(Q-1)\ \ge\ Z\ >\ D(r-1).
```

The first step uses 1 and 2 and $`x_p,\bar x_u\ge0`$. The third uses Y ≥ Z and Q ≥ 1. So $`x_p>r-1`$, and $`x_p\ge r`$, because $`x_p`$ is a whole number. ∎

The bound holds as soon as the players of M are there. More players do no harm. This is why one certificate serves infinitely many games.

**Lemma 4.** Let a box be given, and for each v with $`h_v>0`$ a number $`L_v\ge0`$. Suppose:

1. each $`L_v>0`$ has a certificate for (v, $`L_v`$) or for a larger bound, and its list M has at most $`l_u`$ players of each weight u ≠ v and at most max($`l_v`$, 1) players of weight v;
2. every group with weight at least q has a larger L-total than every group with weight less than q, for all groups with at most $`h_v`$ players of each weight v.

Then every game in the box has a minimum representation, with the weights $`L_v`$.

*Proof.* Let Q be 1 plus the largest L-total of a losing group. Losing groups have less than q players, so this is a finite number. By 2, [Q; L] represents every game in the box. If a game in the box has a player of weight v, then it contains the players of M. By Lemma 3 the player has weight at least $`L_v`$ in every representation. ∎

Condition 2 is about finitely many totals. A winning group with the smallest L-total can be taken without superfluous players, and then it has at most q players. So it is a small knapsack problem.

**What the files contain.** For each q from 2 to 12 the folder [certificates](certificates) has a file with a tree. The tree starts with the box of all numbers. In each step it cuts a box in two, by $`n_v\le k`$ or $`n_v\ge k+1`$. Here k is always the lower limit $`l_v`$ of the box. So the file names only v, and the piece with more players comes first. The last boxes cover everything. Each last box has one of three marks:

- *settled*: with numbers $`L_v`$ and certificates as in Lemma 4;
- *never wins*: all players together have weight less than q;
- *left open*.

[check_certificates.py](check_certificates.py) checks the cuts, every certificate and every box, with whole numbers only. The result:

| q | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| certificates | 1 | 7 | 27 | 79 | 225 | 526 | 1,250 | 2,655 | 5,721 | 10,774 | 22,447 |
| boxes settled | 1 | 4 | 13 | 32 | 82 | 166 | 357 | 680 | 1,341 | 2,320 | 4,482 |
| boxes that never win | 2 | 4 | 7 | 12 | 19 | 30 | 45 | 67 | 97 | 139 | 195 |
| boxes left open | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 54 |

**This proves (a).** For q = 1 see section 5.

**It also proves that the list in (b) is complete.** The 54 open boxes for q = 12 are exactly: one 2, one 3, three or more 4s, two or more 6s, 7s (one, or two and more), 8s, 10s and 11s (each none, one, or two and more), and nothing else. These are 2 · 3 · 3 · 3 = 54 boxes. If a game with quota 12 has no minimum representation, then by Lemma 1 this is still so when the players of weight 0 and of weight at least 12 are left out. So it lies in one of the 54 boxes. Section 2 gives the other direction. ∎

The certificates were found with a linear-programming program in floating-point numbers ([find_certificates.py](other-programs/find_certificates.py)). The proof does not depend on how they were found.

## 7. The two other methods

The result was found first in two other ways. These programs are in [other-programs](other-programs). They are supporting evidence. The proof above does not use them.

Both list single games, not boxes. They need a limit for the number of players:

**Lemma 5 (copies).** Let m · v ≥ q and m ≥ 1. Consider a game with m players of weight v and some other players. If it has a minimum representation, then so has the game with one more player of weight v.

*Proof.* Let u be minimum for the smaller game, with quota Q. The m players of weight v can change places, and the minimum is unique. So all of them have the same weight c in u. Give c to the new player. This represents the larger game: a group with at most m of the m + 1 players can be moved into the smaller game by a permutation. A group with all m + 1 of them wins in w, and in u the first m of them win already. Now let x be any representation of the larger game. If one of the m + 1 players is left out, a representation of the smaller game remains. So all other values are at least those in u. Doing this for two different players gives the bound for everybody. ∎

Only this direction is proved and used. We do not claim that the smaller game has a minimum representation whenever the larger one has.

So it is enough to look at the games with at most ⌈q/v⌉ players of weight v. These are 1,632,960 lists of weights for q = 11 and 5,307,120 for q = 12 (some of them have a total below q).

**Lemma 6 (lowering).** Let i be a player with $`w_i\ge1`$. If no group of weight exactly q contains i, then lowering $`w_i`$ by 1 does not change the game. If no group of weight exactly q − 1 is without i, then lowering $`w_i`$ and q by 1 does not change the game.

*Proof.* In the first case the winning groups with i have weight at least q + 1. In the second case a group with i wins as before, and a group without i has weight at least q or at most q − 2. ∎

**Method 2** ([linear_programs.cpp](other-programs/linear_programs.cpp)) skips the lists to which Lemma 6 applies. For all others it solves one exact linear program for each weight. *Why skipping is allowed for q ≤ 11:* suppose that some game has no minimum representation. Among all representations of such games with quota at most 11, take one with the smallest sum of weights and, among these, the fewest players. By Lemmas 1 and 5 it has no player of weight 0, no player who wins alone, and no more than ⌈q/v⌉ players of weight v, since removing one lowers the sum or the number of players and leaves a game without a minimum representation. No weight can be lowered. So the program would have met it. It finds no exception for the quotas 2 to 11. For quota 12 it finds 18 lists. They are the smallest members of the 18 boxes without an 11, as they should be: an 11 can be lowered to 10.

**Method 3** ([exchanges.cpp](other-programs/exchanges.cpp)) skips nothing and uses no linear programming. It adds up exchange inequalities like those in section 2. For q = 10 it leaves 162 lists, for q = 12 it leaves 1,026, and for the other q ≤ 11 none. A second program ([exchanges_certificates.py](other-programs/exchanges_certificates.py)) treats these with linear programming and exact fractions. It settles all 162, and 972 of the 1,026. The other 54 are the smallest members of the 54 boxes above.
