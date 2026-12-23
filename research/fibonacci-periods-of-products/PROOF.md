# Proofs

The [README](README.md) has the question, the credits and the checking status. Nothing here is checked in Lean and no human expert has reviewed it.

k(n) is the period of the Fibonacci numbers modulo n, Q(n) = k(n)/n, and U is the set of all n with Q(n) < 1.

## 1. Known facts

Facts 1, 3 and 4 are in Lemma 2.2 of Guo and Koch, or follow from it at once. Fact 2 is in their Theorem 3.2 (3). Most of them go back to Wall (1960).

1. If m and n have no common factor, then k(mn) = lcm(k(m), k(n)).
2. $`k(2^a)=3\cdot2^{a-1}`$ and $`k(5^b)=4\cdot5^b`$ for a, b ≥ 1.
3. Let p be a prime different from 2 and 5. If p ends in 1 or 9, then k(p) divides p − 1. If p ends in 3 or 7, then k(p) divides 2(p + 1).
4. $`k(p^e)`$ divides $`p^{e-1}k(p)`$. More exactly, if t is the largest number with $`k(p^t)=k(p)`$, then $`k(p^e)=p^{e-t}k(p)`$ for e ≥ t.

## 2. Theorem 1: a product that leaves U

**Theorem 1.** Let b ≥ 1. The numbers 58 and 29 · 5ᵇ are in U, and their product is not.

*Proof.* k(29) = 14, because $`F_{14}=377=13\cdot29`$, $`F_{15}=610\equiv1\pmod{29}`$, while $`F_7=13`$ is not divisible by 29, and neither are $`F_1=F_2=1`$. As 377 is not divisible by 841, k(841) is not 14, and so k(841) = 29 · 14 = 406 by fact 4. Hence

```math
\begin{aligned}
k(58)&=\mathrm{lcm}(3,14)=42<58,\\
k(29\cdot5^b)&=\mathrm{lcm}(14,\,4\cdot5^b)=28\cdot5^b<29\cdot5^b,\\
k(2\cdot5^b\cdot29^2)&=\mathrm{lcm}(3,\,4\cdot5^b,\,406)=2436\cdot5^b>1682\cdot5^b=58\cdot(29\cdot5^b).
\end{aligned}
```

∎

For b = 1 this is 58 · 145 = 8410 and k(8410) = 12,180.

## 3. Theorem 2: the large values of Q

**Theorem 2.** (a) Q(n) = 6 exactly for n = 2 · 5ᵇ with b ≥ 1. (b) Q(n) = 4 exactly for n = 5ᵇ with b ≥ 1 and for n = 6 · 5ᵇ with b ≥ 0. (c) For every other n, Q(n) ≤ 24/7. (d) Q(14) = 24/7.

Part (a) is Brown's theorem of 1992. It comes out again here.

*Proof.* (d) k(14) = lcm(3, 16) = 48, since k(7) = 16.

For the rest, call an odd prime p ≠ 5 *split* if it ends in 1 or 9 and *inert* if it ends in 3 or 7. For a prime power $`q=p^e`$ put

```math
K(p^e)=p^{e-1}(p-1)\ \text{(split)},\qquad K(p^e)=2p^{e-1}(p+1)\ \text{(inert)},\qquad K(5^e)=4\cdot5^e,\qquad K(2^e)=3\cdot2^{e-1}.
```

By the facts 1 to 4, k(n) divides the least common multiple of the numbers K(q), where q runs through the prime powers that exactly divide n.

K(q) is a multiple of 4 if p is inert or p = 5, and it is even if p is split. Let I be the set of prime factors of n that are inert or equal to 5, and let u be the number of split prime factors. For p in I put $`w_p=K(q)/(4q)`$. Then $`w_5=1`$ and $`w_p=\frac12(1+\frac1p)`$ for inert p. So

- $`w_3=2/3`$,
- $`w_p\le4/7`$ for every inert p ≥ 7.

For split p we have K(q)/(2q) < 1/2.

**First case: I is not empty.** Let $`2^a`$ be the power of 2 in n, and let L be the least common multiple of the numbers K(q) for the odd q. All numbers K(q) with p in I are multiples of 4 and the others are even. So L is at most 4 times the product of the numbers K(q)/4 (p in I) and K(q)/2 (p split). For the odd part m of n this gives

```math
\frac{L}{m}\le\frac{4\prod_{p\in I}w_p}{2^{u}}.
```

The factor $`2^a`$ with a ≥ 1 changes this as follows. For a = 1 we have lcm(3, L)/2 ≤ (3/2)·L. For a ≥ 2 both $`3\cdot2^{a-1}`$ and L are even, so their least common multiple is at most $`3\cdot2^{a-1}L/2`$, and after division by $`2^a`$ the factor is at most 3/4.

*a ≠ 1.* If I = {5} and u = 0, then $`n=2^a5^b`$. For a = 0 we have Q(n) = 4. For a ≥ 2 we have Q(n) ≤ 3. In all other cases I contains an inert prime or u ≥ 1. Then Q(n) ≤ 4 · 2/3 = 8/3 or Q(n) ≤ 4/2 = 2.

*a = 1.* Here Q(n) is at most $`6\prod_{p\in I}w_p/2^u`$.

- If u ≥ 1, then Q(n) ≤ 3.
- If u = 0 and I = {5}, then n = 2 · 5ᵇ and Q(n) = lcm(3, 4 · 5ᵇ)/n = 6.
- If u = 0 and 3 is the only inert prime factor, then n = 2 · 3ᵉ · 5ᵇ with b ≥ 0. For e = 1 we have k(3) = 8, so k(n) = 24 · 5ᵇ and Q(n) = 4. For e ≥ 2 the number 3 = K(2) divides K(3ᵉ) = 8 · 3ᵉ⁻¹. So k(n) ≤ 8 · 3ᵉ⁻¹ · 5ᵇ and Q(n) ≤ 4/3.
- If u = 0 and there is exactly one inert prime factor and it is at least 7, then Q(n) ≤ 6 · 4/7 = 24/7.
- If u = 0 and there are at least two inert prime factors, then Q(n) ≤ 6 · (2/3) · (4/7) = 16/7.

**Second case: I is empty.** Then n = $`2^a`$ · m, where all prime factors of m are split. Q(m) ≤ 1, and the factor for $`2^a`$ is at most 3/2. So Q(n) ≤ 3/2.

In all cases Q(n) is 6, or it is 4, or it is at most 24/7, and the values 6 and 4 occur only for the numbers in (a) and (b). ∎

**Corollary.** In the set of values of Q, the numbers 4 and 6 are isolated points. The set is not dense in the rational numbers between 0 and 6: it has no element between 24/7 and 4 and none between 4 and 6. ∎
