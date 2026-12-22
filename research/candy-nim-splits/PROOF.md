# Splitting the smallest pile in Candy Nim

**Status.** The answer for genuine splits uses an exact finite computation, with a paper argument extending it to infinitely many further counterexamples. The answer when empty piles are allowed is on paper. Nothing is Lean-checked. The quotation transcribes the published PDF with the mathematics reset.

## Statement and conventions · citation

Nitya Mani, Rajiv Nelakanti, Simon Rubinstein-Salzedo and Alexa Tholen, [*P play in Candy Nim*](https://library.slmath.org/books/Book71/files/GONC6-17.pdf#page=26), *Games of No Chance 6*, MSRI Publications 71 (2025), **Question 10.2, p. 430**.

> Suppose $G=[a,b,c]$ with $`a<b<c`$. Then for some $j>1$, do there exist $a_1,\ldots,a_j$ with
> ```math
> a=a_1+\cdots+a_j=a_1\oplus\cdots\oplus a_j
> ```
> such that the game
> ```math
> H=[a_1,a_2,\ldots,a_j,b,c]
> ```
> satisfies $V(H)\ge V(G)$?

A move reduces exactly one pile by a positive integer. The last mover wins. Winning has priority over collecting candies (Definition 1.2 and Remark 1.3, p. 406). Under optimal play the value is the loser's haul minus the winner's (Definitions 2.1–2.2, p. 408). Remark 1.4, p. 407, emphasizes second-player wins, called P positions. The displayed question does not explicitly impose this restriction. We give a counterexample in P and separate the nonzero-XOR results throughout. For starts with nonzero XOR, called N positions, we keep the same payoff, loser's haul minus winner's. The paper's description of play in turns that begin with the loser, and its Lemma 2.8 ($V\ge0$), do not carry over unchanged to N positions. For instance $V([0,1,3])=-2$.

## Which splits count? · hand proof

Definition 2.7, p. 408, allows $a_i\ge0$. **With that convention the answer is yes**. Take $j=2$ and $(a_1,a_2)=(a,0)$. The zero has no moves and changes neither score. This includes $a=0$.

Call a split genuine if at least two parts are positive. Delete any zeros. For each bit $i$ let $r_i$ count the parts using it. The ordinary sum minus XOR is
```math
\sum_i 2^i\big(r_i-(r_i\bmod 2)\big).
```
Every summand is nonnegative and vanishes exactly when $r_i\le1$. Thus the possible positive parts, up to order, are precisely the partitions of the set bits of $a$ into at least two nonempty blocks, each block read as an integer. A power of two has no such split. Even restricting to splittable $a$, **the answer is no**.

## Exact evaluation · hand proof of the algorithm

Write $X(S)$ for the XOR of all piles and $N(S)$ for their sum. A one-pile change from $x$ to $`y<x`$ changes the XOR to $X(S)\oplus x\oplus y$. From zero no move keeps it zero. From nonzero, choosing a pile containing the highest set bit of $X(S)$ and replacing it by $x\oplus X(S)$ reduces that pile and reaches zero. Induction on the sum, starting at the empty game, proves the P criterion and identifies all winning moves (also Bouton's theorem, Theorem 1.1, p. 406).

Let $W(S)$ be the future candies collected by the eventual winner. Put $W(S)=0$ whenever $N(S)=0$, that is, for the empty game and for any number of empty piles. For $N(S)>0$, over legal one-move successors $T$, use
```math
W(S)=
\begin{cases}
\min_T W(T) & X(S)=0,\ N(S)>0,\\
\max_{T:\ X(T)=0}\big(N(S)-N(T)+W(T)\big)& X(S)\ne0.
\end{cases}
```
At a nonempty P position the loser moves. The loser maximizes their own share of a fixed total by minimizing the winner's future share. Otherwise the winner must leave XOR zero and maximizes their current plus future take. Totals strictly decrease. Hence $V(S)=N(S)-2W(S)$, including on first-player wins with the same payoff convention.

## The decisive games · exact computation

| Original P game | Only positive split | Total | $W(G)$ | $W(H)$ | $V(G)$ | $V(H)$ |
|---|---|---:|---:|---:|---:|---:|
| $[12,20,24]$ | $4+8$ | 56 | 9 | 10 | 38 | 36 |
| $[24,40,48]$ | $8+16$ | 112 | 11 | 16 | 90 | 80 |
| $[24,41,49]$ | $8+16$ | 114 | 12 | 13 | 90 | 88 |

Already $12=1100_2$ has only the two indicated bits, and $12\oplus20=24$. The first line therefore refutes the existential claim even with a legal split and a P start. In contrast, the example in Remark 10.3, pp. 430–431, has 51 genuine splits. For $[31,42,53]$ the original value is 96 and the all-bits split gives 94 as printed. There are 18 losses, 17 ties and 16 improvements. Splitting into $15+16$ attains the best value, 102.

For a short independent reproduction, the following Python uses the raw game rules. A pair records whether the player to move wins and how many candies that player gets. Complement both the opponent's outcome and their share of the current total. Python's lexicographic maximum implements the two priorities. Induction from the empty position proves the recurrence without any XOR shortcut. The function expects empty piles to have been deleted from its argument.

```python
from functools import cache

@cache
def play(s):
    if not s:
        return (False, 0)
    return max((not won, sum(s) - take)
               for i, x in enumerate(s) for y in range(x)
               for won, take in [play(tuple(sorted(
                   s[:i] + s[i+1:] + ((y,) if y else ()))))])
assert play((12,20,24)) == (False,47)
assert play((4,8,20,24)) == (False,46)
```

## Exhaustive range and pattern · exact computation

We tested every $`0\le a<b<c\le63`$, a complete six-bit range, and every genuine split up to permutation. This includes all games of total at most 63 satisfying the question's inequalities. The 1,953 starts with $a=0$ have no genuine split. Among positive starts, the remaining exclusions have $a$ a power of two. A failure in the next table means **every** genuine split gives a strictly lower value. Ties and gains refer to the best split.

| Positive starts | All | Splittable | Splits evaluated | Failures | Ties | Gains |
|---|---:|---:|---:|---:|---:|---:|
| P, XOR zero | 651 | 522 | 3,054 | 3 | 60 | 459 |
| N, XOR nonzero | 39,060 | 30,726 | 155,139 | 264 | 2,809 | 27,653 |

* The three P rows above are the complete P failure list in range. Two are scalings of $[3,5,6]$ by 4 and 8. The third adds 1 to each larger pile of the latter. All have just one genuine split. This observation makes no prediction about the next scale.
* Among N failures, 261 have two set bits in $a$. The other three are $[25,39,48]$, $[26,39,48]$, $[28,52,57]$. Each has four splits, all losing, with a best drop of 2. No failure here has four or more bits. The largest N drop is 12, attained for example at $[33,34,36]$, from 13 to 1.
* The least total for a splittable failure is 55 at $[17,18,20]$ (value 5 to 1), or 56 if P is required. These are global least totals since a pile above 63 alone exceeds them. The least largest piles are respectively 20 and 24.
* [summary.txt](summary.txt) lists all failures as ranges of $c$ by $(a,b)$ and gives the size and drop distributions. [failures.csv](failures.csv) gives individual values. In `games.csv`, which `candy.cpp` writes, `bestSplit` is one maximizer, with empty fields when no split exists. The last three columns count the individual outcomes.

## Why some ranges continue forever · hand proof using the computed base cases

Fix $`a<b`$ and write $`d=a\oplus b`$. If $`c`$ is at least the smallest power of two strictly above $`b`$, its leading bit occurs in no other pile, before or after any genuine split. The only winning move is $`c\mapsto d`$. The winner collects $c-d$ in both games. Thus the difference between split and original values is exactly the same as for the two positions with last pile $`d`$, even if $`d`$ is no longer the largest. In particular **every $[12,20,c]$ with $`c\ge32`$ fails by 2**, by the first P row. The same reasoning gives failures for all $[24,40,c]$ and $[24,41,c]$ with $`c\ge64`$, by 10 and 2 respectively. These extensions are N positions. We have no infinite P classification.

## Certificate and checks · exact computation

* [candy.cpp](candy.cpp) generates increasing positive submasks of the remaining bits, removing each chosen block. Thus it enumerates each unordered genuine split once. It implements the recurrence, memoizing only P positions. A sorted tuple padded with zeros is packed in ten six-bit slots. No reduction increases a pile or the number of piles. There are at most six parts and two untouched piles, so 60 bits suffice and the score bounds of 1,000 exceed every possible haul.
* `positions.txt`, also written by `candy.cpp` and too large to store here, gives 356,357 rows in increasing total (ties allowed). Each line is the total, winner's haul and positive pile sizes in decreasing order. [verify.cpp](verify.cpp) checks the empty base, sums, order, zero XOR, uniqueness and every recurrence using $V$ directly. It adds the loser's move size and subtracts the winner's. To find the winner's legal targets it takes the XOR of the untouched piles for each possible selected pile. All P lookups require previously verified rows. It independently partitions bits by inserting the next bit in an existing or new block, checks for duplicates, verifies every field of the 41,664 CSV rows including the chosen maximizers, and tests the published all-bits example.
* [raw.py](raw.py) plays every legal move with lexicographic payoffs for the three P pairs, the least-total N pair and the $[3,4,7]$ example of Proposition 10.1. It matches all values. [summary.py](summary.py) checks the ordered triple list and split counts against Bell numbers and produces the summary. [check.sh](check.sh) runs everything.
