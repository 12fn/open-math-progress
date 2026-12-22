# Proof

The [README](README.md) explains the game and has the credits and the checking status.

## 1. Setting

**The game.** A position is a collection of heaps of tokens. Making a *c-cut* means splitting one heap into c + 1 nonempty heaps. Left may make c-cuts for the numbers c in a set A, and Right for the numbers c in a set B. They move in turn, and a player who cannot move loses. This is the partizan pure breaking game PB(A | B) of the thesis (Definition 4.49, p. 115). We always have A = {1} and 1 ∈ B. The set B may be infinite, but on a heap of n tokens only the cuts with c < n are possible.

**Values.** We use the standard theory of short games. Positions side by side are added. −G is G with the players exchanged. We have G = H exactly when the player who moves second wins G − H, and equal games can replace each other in every sum. Equal games have the same canonical form, so it is enough to find the value. The names are

```math
0=\{\,|\,\},\qquad \ast=\{0\mid0\},\qquad {\downarrow}=\{\ast\mid0\},\qquad {\uparrow}=-{\downarrow}=\{0\mid\ast\}.
```

So in ∗ both players can move to 0. In ↓ Left can only move to ∗, and Right can only move to 0. In ↑ Left can move to 0, and Right to ∗. We write m·↓ for the sum of m copies of ↓. Note that ∗ + ∗ = 0.

**Lemma 1.** Let m ≥ 0.

1. Left wins m·↑ when Right starts.
2. Left wins m·↑ + ∗ when Left starts.
3. Left wins m·↑ when Left starts, if m ≥ 1.
4. Right wins ∗ and ↑ + ∗ when Right starts.

*Proof.* (1) Induction on m. For m = 0 Right has no move. For m ≥ 1 Right's only move is ↑ to ∗. Left answers ∗ to 0. This leaves (m − 1)·↑, and it is again Right's turn. (2) Left moves ∗ to 0, and (1) applies. (3) Left moves one ↑ to 0, and (1) applies to m − 1. (4) In ∗ Right moves to 0. In ↑ + ∗ Right moves ↑ to ∗. This leaves ∗ + ∗ = 0 with Left to move. ∎

## 2. The theorem

**Theorem.** Let 1 ∈ B, and let d be the least even number in B. In PB(1 | B) the heap of n tokens has the value

```math
V(n)=\Bigl\lfloor\frac{n-1}{d}\Bigr\rfloor\cdot{\downarrow}\;+\;(\ast\text{ if }n\text{ is even}).
```

If B has no even number, then V(n) is 0 for odd n and ∗ for even n. (Read this as d = ∞, with the quotient 0.)

For B = {1, 2k, a₁, a₂, …} with all aᵢ ≥ 2k we have d = 2k. The values for n = 1, 2, 3, … are then 0, ∗, 0, ∗, …, 0, ∗ (2k terms), and after every 2k steps one ↓ is added. **This is Conjecture 12 of the thesis.**

## 3. What the cuts give

Induction on n: suppose that the theorem holds for all smaller heaps. Write

```math
n-1=qd+r,\qquad q\ge0,\quad 0\le r<d .
```

(For d = ∞ put q = 0 and r = n − 1.) So we have to show that the heap n has the value q·↓, plus ∗ if n is even.

A c-cut of the heap n gives heaps $`n_0,\dots,n_c`$ with sum n. By induction its value is j·↓, perhaps with a star, where

```math
j=\sum_{i=0}^{c}\Bigl\lfloor\frac{n_i-1}{d}\Bigr\rfloor\le\Bigl\lfloor\frac{n-c-1}{d}\Bigr\rfloor ,\qquad\text{(1)}
```

because the numbers $`n_i-1`$ add up to $`n-c-1`$. There is a star exactly when the number of even heaps among the $`n_i`$ is odd. The number of odd heaps has the parity of n. So the number of even heaps has the parity of $`c+1-n`$. Therefore:

**(Odd cuts)** If c is odd, there is a star exactly when **n is odd**. By (1), $`j\le\lfloor(n-2)/d\rfloor\le q`$.

**(Even cuts)** If c is even, then c ≥ d, and there is a star exactly when **n is even**. By (1), $`j\le\lfloor(n-1-d)/d\rfloor=q-1`$. An even cut is possible only if n ≥ d + 1, that is q ≥ 1.

For the answers we need that certain values do occur.

**(a)** If r ≥ 1, the 1-cut into 1 and n − 1 has j = q. Indeed $`n-2=qd+(r-1)`$.

**(b)** If q ≥ 1, the 1-cut into d and n − d has j = q − 1. The heap d gives 0, and $`n-d-1=(q-1)d+r`$ gives q − 1.

**(c)** If q ≥ 1, the d-cut into n − d and d heaps of one token has j = q − 1.

**(d)** Every 1-cut has j = q or j = q − 1. Let the two remainders of $`n_0-1`$ and $`n_1-1`$ modulo d be $`r_0`$ and $`r_1`$. Then $`n-2=jd+r_0+r_1\le jd+2d-2`$. So $`(j+2)d\ge n=qd+r+1>qd`$, which gives j > q − 2.

If r = 0, then j = q is impossible for all cuts, since $`\lfloor(n-2)/d\rfloor=q-1`$. This does not matter in the proof below: j = q is needed as an answer only when n is even. Then n − 1 is odd and d is even, so **r is odd, and in particular r ≥ 1.**

## 4. The case q = 0

Here n ≤ d, or there is no even cut at all. Only odd cuts are possible, and j = 0 for all of them.

- n = 1: no move, value 0.
- n ≥ 2 even: every move of either player gives 0, and the 1-cut exists for both. The value is {0 | 0} = ∗.
- n ≥ 3 odd: every move of either player gives ∗, and the 1-cut exists for both. The value is {∗ | ∗}, which is 0, because whoever starts leaves ∗ to the other player.

## 5. The case q ≥ 1

Here d is finite. Let X be the heap n. We show that the player who moves **second** wins

```math
X+q\cdot{\uparrow}\;+\;(\ast\text{ if }n\text{ is even}).
```

This says X = V(n). After a cut of X we may replace the new heaps by their value from Section 3, and then m·↓ cancels against m·↑. The word "leaves" gives what remains after that.

### n odd: the sum is X + q·↑

By Section 3 odd cuts give j·↓ + ∗, and even cuts give j·↓ with j ≤ q − 1.

**Left starts.**

| Left's move | leaves | Right wins, because |
|---|---|---|
| 1-cut of X, j = q or q − 1 by (d) | ∗ or ↑ + ∗ | Lemma 1 (4) |
| one ↑ to 0 | X + (q − 1)·↑ | Right makes the d-cut (c). This leaves 0, and Left has to move |

**Right starts.**

| Right's move | leaves | Left wins, because |
|---|---|---|
| odd cut of X, j ≤ q | (q − j)·↑ + ∗ | Lemma 1 (2) |
| even cut of X, j ≤ q − 1 | (q − j)·↑ with q − j ≥ 1 | Lemma 1 (3) |
| one ↑ to ∗ | X + (q − 1)·↑ + ∗ | Left makes the 1-cut (b), with the value (q − 1)·↓ + ∗. This leaves 0, and Right has to move |

### n even: the sum is X + q·↑ + ∗

By Section 3 odd cuts give j·↓, and even cuts give j·↓ + ∗ with j ≤ q − 1. Here r ≥ 1.

**Left starts.**

| Left's move | leaves | Right wins, because |
|---|---|---|
| 1-cut of X, j = q or q − 1 by (d) | ∗ or ↑ + ∗ | Lemma 1 (4) |
| one ↑ to 0 | X + (q − 1)·↑ + ∗ | Right makes the d-cut (c), with the value (q − 1)·↓ + ∗. This leaves 0 |
| ∗ to 0 | X + q·↑ | Right makes the 1-cut (a), with the value q·↓. This leaves 0 |

**Right starts.**

| Right's move | leaves | Left wins, because |
|---|---|---|
| odd cut of X, j ≤ q | (q − j)·↑ + ∗ | Lemma 1 (2) |
| even cut of X, j ≤ q − 1 | (q − j)·↑ with q − j ≥ 1 | Lemma 1 (3) |
| one ↑ to ∗ | X + (q − 1)·↑, since ∗ + ∗ = 0 | Left makes the 1-cut (b), with the value (q − 1)·↓. This leaves 0 |
| ∗ to 0 | X + q·↑ | Left makes the 1-cut (a), with the value q·↓. This leaves 0 |

These are all first moves. So the second player always wins, and X = V(n). This completes the induction. ∎

**Where the hypotheses are used.** Left's only cut is 1, so by (d) Left cannot leave ↑ + ↑ + ∗ or more. Right has the cut 1 for the answer (a), and the cut d for the answer (c). All other cuts of Right only have to be harmless, and they are: an odd cut behaves like the 1-cut, and an even cut c ≥ d behaves like the d-cut.

## 6. Who wins

**Corollary.** For heaps of the sizes $`n_1,n_2,\dots`$ let m be the sum of the numbers $`\lfloor(n_i-1)/d\rfloor`$, and let e be the number of even heaps.

| m | e even | e odd |
|---|---|---|
| 0 | the second player wins | the first player wins |
| 1 | Right wins | the first player wins |
| 2 or more | Right wins | Right wins |

*Proof.* The value is m·↓, plus ∗ if e is odd. For m = 0 this is 0 or ∗. For the rest we exchange the players and ask for Left in m·↑ and m·↑ + ∗. For m ≥ 1 Left wins m·↑ no matter who starts, by Lemma 1 (1) and (3). In ↑ + ∗ the player who starts wins, by Lemma 1 (2) and (4). Let m ≥ 2. If Left starts in m·↑ + ∗, Left wins by (2). If Right starts, the move ∗ to 0 leaves m·↑, and the move ↑ to ∗ leaves (m − 1)·↑ + ∗ + ∗ = (m − 1)·↑. Left wins both by (3). ∎

## 7. How much was in the thesis

- **d = 2** (least even cut 2, that is k = 1) is Theorem 4.55, pp. 119–120.
- **No even cut** is a special case of Theorem 4.51, pp. 115–116, where Left may have further odd cuts too.
- The proof there for d = 2 is also an induction in which the options are found first. It then compares the options with each other and simplifies them. We compare the heap with the claimed value instead. The difference is small.
- The thesis also has a test for *integer* arithmetic periodicity (Theorem 4.57, p. 123). It does not apply directly, because here the increment is ↓ and not an integer.
