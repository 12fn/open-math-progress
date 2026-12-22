# Small leagues, a cap on single deviations, and other norms

> **Status (22 December 2026):** AI-generated, no human review. The parts have different histories.
>
> * **Eight teams (Section 3), the lookahead bound (Section 2) and the remark on other norms (Section 5)** were found by the AI referee. A second AI agent, also Anthropic Claude, proved the lookahead bound again and confirmed the value for eight teams with a separately written program.
> * **Ten teams (Section 3).** The referee had a schedule with total deviation 36 and excluded 26 and less. The second agent excluded 28 to 34 with one program. Another AI referee confirmed this with a separately written program, which also ran the search with budget 36 to the end and found the minimum 36.
> * **No cap of one slot, and the schedules for 12, 14 and 16 teams (Section 4)** are by the second agent. One more AI session read the proof of the first statement and found no error. A constraint solver agrees for 8, 10, 12 and 14 teams.

Notation is that of [proof.md](proof.md): $`n=2q`$ teams, $`m=n-1`$ slots per half, $`a`$ and $`b`$ for the local slots of the two games of a pair, $`D`$ for the sum of all $`|a-b|`$, and $`x_t,y_t`$ for the normalized signs of Section 2 there.

## 1. Results

| Teams | Lower bound of proof.md, Section 2 | Best schedule here | Exact minimum | Hoshino's schedule |
|---|---|---|---|---|
| 8 | 16 | 20 | **20** | 32 |
| 10 | 24 | 36 | **36** | 164 |
| 12 | 36 | 70 | not known | 248 |
| 14 | 48 | 120 | not known | 140 |
| 16 | 64 | 152 | not known | 192 |

The minima for 8 and 10 teams rest on exhaustive computer search. The schedules that reach them are [S8_D20.txt](checks/certificates/S8_D20.txt) and [S10_D36.txt](checks/certificates/S10_D36.txt). Both were found by the referee. The entries 70, 120 and 152 come from the schedules of Section 4, which the solver returned without being asked for a small total, so they can probably be improved. The last column for 14 and 16 teams is computed from Hoshino's recursion with [recursion.py](audit-opus/recursion.py). For 14 teams it deletes team 8 from the 8-team schedule. Deleting another team gives totals from 136 to 144.

## 2. Counting by cuts

Let $`A_t`$ be the set of pairs that have met by local slot $`t`$ of the first half, and $`B_t`$ the same for the second half. A pair with local slots $`a`$ and $`b`$ is in exactly one of the two sets for $`|a-b|`$ values of $`t`$. Hence

```math
D=\sum_{t=1}^{m-1}|A_t\,\triangle\,B_t| .
```

Every term is even, because $`|A_t|=|B_t|`$.

**Lemma 1.** For odd $`t`$, every team with $`x_t=-1`$ is in at least two pairs of $`A_t\triangle B_t`$. For even $`t`$, the same holds for every team with $`y_t=-1`$. Hence $`|A_t\triangle B_t|`$ is at least the number of these teams.

*Proof.* Give each pair $`\{i,j\}`$ at team $`i`$ the sign $`s_{ij}`$ of the first game. Signs over a complete weekend cancel. For odd $`t`$ the signs of team $`i`$ over its pairs in $`A_t`$ add up to its sign in slot $`t`$, which is $`B_ix_t`$. In the second half the venues are reversed, so the same signs $`s_{ij}`$ are the negated venue signs. Over the pairs of team $`i`$ in $`B_t`$ they add up to the sign for slot 1, which is $`B_i`$. For even $`t`$ the sum over $`A_t`$ is 0 and the sum over $`B_t`$ is $`B_i-B_iy_t`$. In both cases a normalized sign $`-1`$ makes the two sums differ by 2. A pair that lies in both sets contributes the same to both sums, and any other pair changes the difference by one. So at least two pairs of team $`i`$ lie in just one set. The last claim follows because each pair has two teams. ∎

**Lemma 2 (lookahead bound).** Suppose that at the end of a weekend of the first half, $`r`$ pairs with $`B_i=B_j`$ have still to meet in the first half. Then the later odd $`t`$ contribute at least $`r/2`$ to $`D`$. The same holds for the second half and the later even $`t`$.

*Proof.* In a game of the first half between teams with $`B_i=B_j`$ the two venues are opposite, so exactly one of the teams has $`x_t=-1`$. The sign $`x`$ is the same in both slots of a weekend $`(t,t+1)`$ with $`t`$ odd. So if $`u`$ teams have $`x_t=-1`$, the weekend has at most $`2u`$ such games, and by Lemma 1 the cut at $`t`$ costs at least $`u`$. In slot $`m`$ all $`x`$ are $`+1`$, so there are no such games. Add up over the remaining weekends. In the second half the weekends are $`(t,t+1)`$ with $`t`$ even, and slot 1 has no such games. ∎

At the start $`r=q(q-1)`$ in each half. Lemma 2 then gives $`D\ge q(q-1)`$, a second proof of the bound in Section 1 of proof.md. No step uses the rule against immediate rematches.

## 3. Exact minima for 8 and 10 teams

[checks/layers.cpp](checks/layers.cpp) goes through the two halves together, slot by slot. It keeps one copy of all beginnings that differ only by the names of the teams, and drops a beginning when its cost so far plus the bound of Lemma 2 exceeds the budget. It ignores the rule against immediate rematches. So if it finds nothing, there is nothing with the rule either.

It also uses a symmetry. Playing the season backwards exchanges the halves and turns the cut at $`t`$ into the cut at $`m-t`$. So if there is a schedule within the budget, there is one that has spent at most half of its total in the first $`(m-1)/2`$ cuts.

| Teams | Budget | Lemma 2 used | Reversal used | Outcome |
|---|---|---|---|---|
| 4 | 20 | with and without | with and without | minimum 8, with immediate rematches |
| 6 | 40 | with and without | with and without | minimum 24, with immediate rematches |
| 8 | 18 | with and without | with and without | nothing |
| 8 | 20 | with and without | with and without | minimum 20 |
| 10 | 30 | yes | with and without | nothing |
| 10 | 34 | yes | yes | nothing, about 6 minutes on two threads |

No schedule for 4 or 6 teams obeys all the rules. The minima 8, 24 and 20 agree with the referee's program [exhaust.cpp](audit-opus/exhaust.cpp), which was written separately and enumerates in a different way. That program also finds nothing for ten teams up to 26.

Since $`D`$ is even and the two schedules named above are valid,

```math
M(8)=20,\qquad M(10)=36 .
```

**Self-test.** The option `follow` takes a known schedule, sets the budget to exactly its total, and checks at every slot that the search would generate the next beginning and keep it. It does so for all 8-team and 10-team schedules in [checks/certificates/](checks/certificates/) and [checks/random/](checks/random/), 16 in all, with totals from 20 to 164. This also tests Lemma 2 and the merging of equal beginnings. We did not run this program for ten teams with budget 36 to the end, because it needed more than the 4 GB of memory that we allowed. The referee's separate program did so, and found the minimum 36.

## 4. Some pair always deviates by two slots or more

**Proposition.** In every schedule on at least four teams that satisfies the weekend rule, with each pair meeting once per half at opposite venues, some pair has $`|a-b|\ge2`$.

*Proof.* Suppose that every $`|a-b|\le1`$. Then a pair that lies in just one of $`A_t`$ and $`B_t`$ met in slot $`t`$ of one half and meets in slot $`t+1`$ of the other. So each team is in at most two pairs of $`A_t\triangle B_t`$, at most one in each half. If it is in one, it is in two, because it has played $`t`$ games in both halves. Call such a team *open* at $`t`$. Both its games in slot $`t+1`$, one in each half, are then with those two opponents. So it is not open at $`t+1`$. The opponents in question are also open at $`t`$.

Let $`t<m`$ be odd. We claim that every team open at $`t`$ has $`x_t=-1`$. Its opponents in slots $`t`$ and $`t+1`$ of the first half are those of slots $`t+1`$ and $`t`$ of the second half. Hence $`y_t=-x_{t+1}=-x_t`$, since the alternating pattern changes sign from one slot to the next. If $`x_t=+1`$, then $`y_t=-1`$. For $`t=1`$ this is impossible, because $`y_1=1`$. For $`t\ge3`$ we have $`y_{t-1}=y_t=-1`$, so by Lemma 1 the team is open at $`t-1`$. Then it is not open at $`t`$, a contradiction.

Now take two teams with $`B_i=B_j`$, which exist since $`q\ge2`$, and their game in the first half. It is not in slot $`m`$, so it lies in a weekend $`(t,t+1)`$ with $`t`$ odd. One of the two teams has $`x_t=-1`$. By Lemma 1 it is open at $`t`$, so its opponents in slots $`t`$ and $`t+1`$ are open at $`t`$ too. By the claim both teams of the game have $`x_t=-1`$. But then their venues in that game are equal, which is impossible. ∎

The cap 2 can be met for 8, 10, 12, 14 and 16 teams. The schedules are in [checks/certificates/](checks/certificates/), with names ending in `_cap2`. They come from the solver program [checks/solver.py](checks/solver.py). For 8, 10, 12 and 14 teams the solver also reports that a cap of 1 is infeasible, in agreement with the proposition.

## 5. Other norms

For $`p\ge1`$ Hoshino also considers the norm that adds the $`p`$-th powers of the deviations and takes the $`p`$-th root. Deviations are integers, so the $`p`$-th power of each is at least the deviation itself. Section 2 of proof.md therefore gives, for every valid schedule $`S_n`$,

```math
\|S_n\|_p\ \ge\ \Big(\frac{n^2}{4}-1\Big)^{1/p} .
```

Hoshino's upper bound for $`p\ge2`$ is $`n^{1+1/p}`$. The orders of growth differ, for $`p=2`$ they are $`n`$ and $`n^{3/2}`$. Which one is right is open here.
