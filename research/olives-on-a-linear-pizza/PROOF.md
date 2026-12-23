# Proof of Conjecture 10 on olives on a linear pizza

## 1. The game and the notation

A row of n slices, numbered 1 to n. On k of them lies one olive. The set of these k slices is chosen at random, all sets being equally likely. Alice and Bob take turns, Alice first. The player to move takes the slice at the left end or at the right end of what is left. Both see all olives, and both want as many olives as possible.

- w(i) = 1 if slice i carries an olive, and w(i) = 0 otherwise.
- V is the number of Alice's olives minus the number of Bob's under best play. So Alice gets (k + V)/2.
- col(n, k) is the mean number of Alice's olives, and win(n, k) is the probability that Alice gets at least k/2. In the source these are $`\mathrm{col}^A_1(P_n,k)`$ and $`\mathrm{win}^A_1(P_n,k)`$.
- $`C_k`$ is the limit of col(n, k) for even n → ∞, and $`D_k`$ is the limit of win(n, k) for odd n → ∞. The source states that these limits exist and leaves the details to its full version: for large n, with probability tending to 1, no two olives are neighbours and both ends are empty, and then the result depends only on which olives lie on odd and which on even slices. We do not depend on this, because the bounds below hold for each n or for every limit point.
- $`m_j=E|W_j|`$, where $`W_j`$ is the sum of j independent fair signs ±1 (the simple random walk after j steps).

**Known facts on the random walk.**

```math
m_j=\frac{j}{2^{\,j-1}}\binom{j-1}{\lfloor (j-1)/2\rfloor},\qquad m_j\le\sqrt j,\qquad m_j\le m_{j+1},\qquad m_j\sim\sqrt{2j/\pi}.
```

(The second one is $`(E|W|)^2\le E(W^2)=j`$. The third one holds because the next step does not change the mean of |W| if W ≠ 0, and raises it if W = 0.)

## 2. Even n: the average

**Theorem 1.** For every k ≥ 1

```math
\frac k2+\frac{m_k}2\ \le\ C_k\ \le\ \frac k2+m_k .
```

The upper bound holds for every even n: col(n, k) ≤ k/2 + $`m_k`$. In particular $`C_k/k\to\tfrac12`$, and $`C_k-k/2`$ grows like $`\sqrt k`$: it lies between $`0.398\sqrt k`$ and $`0.798\sqrt k`$ for all large k.

*Proof.* Let n = 2N. Divide the row into the pairs {1, 2}, {3, 4}, …, {2N − 1, 2N}, and put

```math
S_a=\sum_{i=1}^{a}\bigl(w(2i)-w(2i-1)\bigr),\qquad S_0=0 .
```

**(a) What Alice can do.** Alice can take all even slices, or all odd slices. *(To get the even ones she starts with slice n. Then both ends of the rest are odd whenever Bob is to move, and after his move one end is even.)* This is the even-odd strategy from P. Winkler's book. The two choices give the leads $`S_N`$ and $`-S_N`$. So

```math
V\ \ge\ |S_N| .
```

**(b) What Bob can do.** Bob always takes the neighbour of the slice that Alice has just taken, that is, the other slice of the same pair. This is possible: before each move of Alice whole pairs are left, so if she takes the left end 2a + 1, then 2a + 2 is the new left end, and if she takes the right end 2b, then 2b − 1 is the new right end. Let c be the number of pairs in which Alice takes the left slice from the left end, until nothing is left. These are the pairs 1, …, c, and there Bob gets the even slices. In the pairs c + 1, …, N Alice takes the right slice, and Bob gets the odd ones. (In the last pair Alice may take either slice, and both cases are of this form.) So Bob's lead is $`S_c-(S_N-S_c)`$, and Alice's lead is

```math
S_N-2S_c=(-S_c)+(S_N-S_c).
```

Whatever Alice does,

```math
V\ \le\ \max_{0\le c\le N}(-S_c)\ +\ \max_{0\le c\le N}(S_N-S_c).
```

**(c) The mean.** Call a pair *mixed* if it carries exactly one olive. Pairs with no olive or with two contribute 0 to S. Given which pairs are empty, mixed and double, every way to place the olives in the mixed pairs is equally likely. So the contributions of the J mixed pairs are independent fair signs, and J ≤ k. Without the zeros, −S is a simple random walk of J steps from the left. The numbers $`S_N-S_c`$ are the sums of the last N − c contributions, so they form a simple random walk of J steps read from the right.

Let M be the maximum of 0, W₁, …, W_J for a simple random walk. The reflection principle says P(M ≥ a) = P($`W_J`$ ≥ a) + P($`W_J`$ ≥ a + 1) for every integer a ≥ 1. Add over a. With x⁺ = max(x, 0) we get

```math
E(M)=E(W_J^+)+E\bigl((W_J-1)^+\bigr)\le2E(W_J^+)=E|W_J|=m_J .
```

So by (b) the mean of V, given J, is at most $`2m_J\le2m_k`$. Alice's mean number of olives is k/2 + E(V)/2 ≤ k/2 + $`m_k`$. This is the upper bound, for every even n.

By (a) and (c) the mean of V is at least the mean of $`m_J`$. For fixed k and n → ∞ the probability that two olives lie in the same pair goes to 0. So J = k with probability tending to 1, and the mean of $`m_J`$ tends to $`m_k`$. This is the lower bound. ∎

**Remark (odd n, the average).** For odd n and large n both ends are empty with probability tending to 1. Then Alice's first move takes an empty slice, and Bob is the first player on a row of even length. So Alice's average is in the limit at least k − $`C_k`$, and by (a), used by Bob, at most k/2 − $`m_k/2`$. So its ratio to k also tends to ½. (It is equal to k − $`C_k`$ if it makes no difference which end she takes. A referee's program found this for all parity patterns with k ≤ 10, and Table 1 of the source has these values for k ≤ 6. It is not proved here.)

## 3. Odd n: the chance to get at least half

**Theorem 2.** For p ≥ 1

```math
D_{2p}\ \le\ \binom{2p}{p}\frac1{4^p}\ <\ \frac1{\sqrt{\pi p}} .
```

In particular $`D_{2p}\to0`$. For odd k, $`D_k=0`$.

*Proof.* Let n be odd. After Alice's first move an even number of slices is left, and Bob is to move. By (a), with Bob in the place of Alice, he can take all remaining even slices or all remaining odd slices. Suppose that neither end of the row carries an olive. This has probability at least 1 − 2k/n. Then Alice's first slice is empty, and Bob gets at least max(e, o), where e and o are the numbers of olives on even and on odd slices, with e + o = k.

If Alice gets at least k/2 olives, then Bob gets at most k/2, so e = o = k/2. For odd k this is impossible. For k = 2p, choose the olives from (n − 1)/2 even and (n + 1)/2 odd slices:

```math
\mathrm{win}(n,2p)\ \le\ \frac{4p}n+\binom{(n-1)/2}{p}\binom{(n+1)/2}{p}\Big/\binom{n}{2p} .
```

For n → ∞ the last term tends to $`\frac{(1/2)^{2p}}{p!\,p!}(2p)!=\binom{2p}p4^{-p}`$. That this is smaller than $`1/\sqrt{\pi p}`$ is a well-known estimate for the middle binomial coefficient. ∎
