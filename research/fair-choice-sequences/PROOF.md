# Two conjectures on fair choice sequences: the proofs

This page belongs to [README.md](README.md). Section 1 has the rules and the recursion. Section 2 has the counterexample to Conjecture 10 with 72 items, and one for every larger even number, by hand. Section 3 has a simpler move that fails from 76 items on, and shows where the proof of Theorem 11 needs its assumption. Section 4 explains why the computation up to 70 items is complete. Section 5 is Conjecture 16. Sections 2 and 5 are also in [Lean 4](lean/README.md), and so is the recursion.

## 1. The game and the recursion

There are p items. Luis gives them the values 1 to p, and so does Rita. The ranking of Rita is a permutation of the one of Luis, and all p! permutations are equally likely. A policy is a word in L and R. At each letter this player takes the item that is worth most to this player among those left. Let u_L(S) and u_R(S) be the expected totals, and L_adv(S) = u_L(S) − u_R(S).

(The paper defines L_adv with the totals over all permutations. This is (2n)! times our number. For words of the same length nothing changes.)

**Lemma 4 of the paper** (Kalinowski, Narodytska and Walsh). Let S have p letters, and let S′ be S without the first letter. The player who has the first turn gets u(S) = p + u(S′). The other player gets u(S) = (p + 1)/p · u(S′).

*Proof.* The first player takes an item of value p. The ranking of the others stays uniform, and this player gives them the values 1 to p − 1. For the other player the item that is gone has a value j that is uniform in 1, …, p and independent of the order of the rest. An item with the value y among the p − 1 others has the value y + 1 in the full list if j ≤ y, and y if not. The mean is y + y/p = (p + 1)/p · y. The choices depend only on the order. So the expected total is multiplied by (p + 1)/p. ∎

So one reads a word from its end. With p items left, the player who chooses goes from u to p + u, and the other one from u to (p + 1)/p · u.

**A common first part.** Let S₁ = aT₁ and S₂ = aT₂ with |T₁| = |T₂| = q. Let A be the product of (p + 1)/p over all turns of Rita in a, and C the same product over the turns of Luis in a. Here p is the number of items left at that turn. By Lemma 4

L_adv(S₁) − L_adv(S₂) = A·(u_L(T₁) − u_L(T₂)) − C·(u_R(T₁) − u_R(T₂)). (1)

**Partitions.** The word belongs to a partition in the n × n box: start in the upper right corner, go one step to the left for L and one step down for R. So there is one row for each R, and its length is the number of letters L after this R. The rank is the number of squares. S₁ dominates S₂ if for every k the first k rows of S₁ have together at least as many squares as those of S₂.

## 2. Conjecture 10 is false for 72 items and for every larger even number

Let n ≥ 36 and

S₁ = L^{n−3} R^{n−8} · RLLLR · R⁶, S₂ = L^{n−3} R^{n−8} · LRLRL · R⁶.

Both words have n letters L and n letters R. The rows are

- S₁: n − 8 rows of length 3, then **3, 0**, then 0, 0, 0, 0, 0, 0,
- S₂: n − 8 rows of length 3, then **2, 1**, then 0, 0, 0, 0, 0, 0.

So the ranks are equal, and S₁ dominates S₂.

**The last eleven turns.** After R⁶ (read from the end) Luis has 0 and Rita has 1 + 2 + … + 6 = 21. Then:

| items left | turn in S₁ | Luis | Rita | turn in S₂ | Luis | Rita |
|---|---|---|---|---|---|---|
| 7 | R | 0 | 28 | L | 7 | 24 |
| 8 | L | 8 | 63/2 | R | 63/8 | 32 |
| 9 | L | 17 | 35 | L | 135/8 | 320/9 |
| 10 | L | 27 | 77/2 | R | 297/16 | 410/9 |
| 11 | R | 324/11 | 99/2 | L | 473/16 | 1640/33 |

The change from S₂ to S₁ is 324/11 − 473/16 = −19/176 for Luis and 99/2 − 1640/33 = −13/66 for Rita. **Both players lose.** What counts is who loses more after the first part.

**The first part.** The n − 8 turns of Rita are made with 12, …, n + 3 items left, and the n − 3 turns of Luis with n + 4, …, 2n items left. The products telescope: A = (n + 4)/12 and C = (2n + 1)/(n + 4). By (1)

**L_adv(S₁) − L_adv(S₂) = (13/66)·(2n + 1)/(n + 4) − (19/176)·(n + 4)/12.** (2)

For n = 36 this is (13/66)(73/40) − (19/176)(10/3) = 949/2640 − 950/2640 = **−1/2640**.

In general (2) is negative exactly if (n + 4)²/(2n + 1) > 416/19 = 21.89…. For n = 36 the left side is 1600/73 = 21.91…. It increases with n: from n to n + 1 the numerator (n + 5)²(2n + 1) − (n + 4)²(2n + 3) = 2n² + 4n − 23 is positive for n ≥ 3. So (2) is negative for all n ≥ 36. ∎

## 3. A simpler move: 76 items

The smallest step in the dominance order replaces LRRL by RLLR. In Conjecture 10 the word with RLLR should be better for Luis. Let m letters follow, and let B_L and B_R be the values of the players in this last part. Lemma 4, applied four times, gives

u_L(RLLR…) − u_L(LRRL…) = [4B_L/(m + 1) − (m − 2)] / ((m + 2)(m + 4)),

u_R(RLLR…) − u_R(LRRL…) = [(m − 2) − 4B_R/(m + 1)] / ((m + 2)(m + 4)).

Together with (1), Luis's advantage increases exactly if

**(A·B_L + C·B_R)/(A + C) > (m − 2)(m + 1)/4.** (3)

This is the condition in the proof of Theorem 11 of the paper. In the Boolean set m is even, and both players have one turn in every pair. So B_L and B_R are at least 1 + 3 + … + (m − 1) = m²/4, which is more than the right side. This proves Theorem 11.

Outside the Boolean set one player may have no turn left. If only R^m follows, then B_L = 0 and B_R = m(m + 1)/2. The changes are −(m − 2)/((m + 2)(m + 4)) for Luis and −(m + 2)/((m + 2)(m + 4)) for Rita. So for m > 2 both lose, and

L_adv(aRLLRR^m) − L_adv(aLRRLR^m) = [C(m + 2) − A(m − 2)] / ((m + 2)(m + 4)).

This is negative if A/C > (m + 2)/(m − 2). To make A/C large, put the turns of Rita as late as possible: a = L^{n−2} R^{n−m−2}. Then A = (n + 3)/(m + 5) and C = (2n + 1)/(n + 3), and the condition is

(n + 3)²/(2n + 1) > (m + 2)(m + 5)/(m − 2).

The left side grows without bound. So for every m ≥ 3 the move fails for all large n. For m = 7 the right side is 108/5 = 21.6. With n = 38 the left side is 1681/77 = 21.83…. So

S₁ = L³⁶ R²⁹ RLLR R⁷, S₂ = L³⁶ R²⁹ LRRL R⁷

is a counterexample with 76 items. The difference is −89/48708. The rows that differ are (2, 0) and (1, 1).

## 4. Conjecture 10 is true up to 70 items (by computer)

This section reduces the question to a small exact computation, which is part 5 of [check.py](check.py). It is not in Lean.

**Step 1: single moves.** Let λ and μ be different partitions of the same number in the n × n box, and let λ dominate μ. Then there is a chain from λ down to μ in which each step moves one square from a row i to a row j > i, where j = i + 1 or the new rows i, …, j all have the same length. All partitions in between lie in the box: the first row is at most that of λ, and the number of rows is at most that of μ.

This is known. T. Brylawski (*The lattice of integer partitions*, Discrete Math. 6 (1973), 201–219) shows that these are the covering relations of the dominance order. Here is a short proof that a first step exists. Let e be the first row in which λ and μ differ, so λ_e > μ_e. Let f be the first row after e such that the first f rows of λ and of μ have the same sum. Then λ_f < μ_f ≤ μ_e < λ_e, so λ_f ≤ λ_e − 2. Let s be the last row of λ with length λ_e, and t the first row with length at most λ_e − 2. Then e ≤ s < t ≤ f, and the rows between s and t have length λ_e − 1. If t = s + 1 or λ_t = λ_e − 2, move a square from row s to row t. If not, move one from row t − 1 to row t; these lengths differ by at least 2. In both cases the result is a partition, and the step is of the kind above. Only sums of the first r rows with e ≤ r < f become smaller, each by at most 1, and there the sum of λ is larger than the one of μ. So the result is μ or still dominates μ. Repeat this; it ends, since these sums decrease. ∎

In words:

- j = i + 1: S₁ = a R L^{k+2} R g and S₂ = a LR L^k RL g with k ≥ 0;
- otherwise: S₁ = a RL R^k LR g and S₂ = a L R^{k+2} L g with k ≥ 1.

**Step 2: only the first kind.** Exchange the letters L and R in the second kind. The advantage changes its sign, and the exchanged S₂ is now the word that has the form of S₁ in the first kind. So it is enough to show L_adv(S₁) > L_adv(S₂) for the first kind, for all n, k, a and g that fit.

**Step 3: the last part g.** Let g have l letters L and r letters R, and let B_L, B_R be its values. By (1) and Lemma 4 the difference is

A·(X₀ + X₁B_L) + C·(Y₀ + Y₁B_R),

where X₀, X₁, Y₀, Y₁ depend only on m = l + r and k, and X₁, Y₁ > 0. So for given l, r, k, A, C we need the smallest value of a sum of B_L and B_R with positive weights. One more letter at the front changes B_L and B_R by increasing linear functions. So the points (B_L, B_R) that are smallest for some positive weights come from such points for (l − 1, r) or (l, r − 1). The program keeps only the corners of the convex hull that can be smallest. There are never more than two for each pair (l, r) with l, r ≤ 36. They belong to the words L…LR…R and R…RL…L.

**Step 4: the first part a.** The product A·C is the product of (p + 1)/p over all turns in a, and does not depend on their order. So the difference is A·X + (K/A)·Y with K > 0 fixed. If X and Y have the same sign, the sign does not depend on A. If not, the expression is monotone in A. So it is enough to test the largest and the smallest A, that is, a = L…LR…R and a = R…RL…L.

The program does this for all n ≤ 36 in exact integers. It also counts its tests: for each n there are n(n − 1)²/2 choices of (l, r, k), and two values of A. All differences are positive for n ≤ 35. For n = 36 the only type that fails is k = 1 and g = R⁶, up to exchange of the players. This is the example of Section 2. So with Section 2:

**Conjecture 10 is true for 2n ≤ 70 items and false for every 2n ≥ 72.** The first half depends on the program. A referee session (also an AI) wrote a second program, which tests only the two words L…LR…R and R…RL…L as last parts, and got the same result.

## 5. Conjecture 16 is false

The Boolean set has the 2^n words that consist of n pairs LR or RL. A policy is fairest if |L_adv| is smallest. It is min-max optimal if the smaller one of the two expected totals is as large as possible. An exchange of L and R changes neither number, so policies come in pairs.

**18 items.** By the recursion (all 512 words):

| policy | Luis | Rita | \|L_adv\| | smaller total |
|---|---|---|---|---|
| F = LRLRRLRLRLRLLRRLLR | 529917/4760 | 41262281/370656 | 1057249/220540320 = 0.00479… | 111.32230… |
| W = LRLRLRLRLRRLLRRLRL | 270750/2431 | 32318411/290304 | 33750859/705729024 = 0.04782… | **111.32609…** |

F and its exchange are the only fairest policies of the Boolean set. Both players get more with W than the worse one gets with F. So F is not min-max optimal. W is in the Boolean set too, so it does not matter whether "min-max optimal" is meant among all policies or only in the Boolean set. ∎

**26 items.** Here the min-max optimal policy is not in the Boolean set at all. The policy LRLLRRRLLRLRLRLRLRRLRLRLRL has the totals 10757393/46750 and 9483975/41216 = 230.10420…. The best smaller total in the Boolean set (8192 words) is 15079905/65536 = 230.10108…. ∎

Lean checks both statements over all words of the Boolean set. That W and the policy with 26 letters are best among **all** policies is computed in part 6 of [check.py](check.py). Since both recursion steps are increasing in both totals, one may drop a word if another one with the same numbers of L and R is at least as good for both players. So the search over all words is short and exact.
