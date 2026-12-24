# Alternating power towers: the proof

This page belongs to [README.md](README.md), which has the question, the references and the status. No human expert has checked it. The whole theorem is also proved in Lean 4, see [lean/](lean/). Section 1 has the statement, Section 2 the theorem of the source, Section 3 the limits, Sections 4 and 5 the two cases, and Section 6 the threshold. The program [check.py](check.py) tests the numbers; the proof does not need it.

## 1. The statement

Let 1 < a < b. Put a₁ = a, b₁ = b, a_{n+1} = a^(b_n), b_{n+1} = b^(a_n). It is convenient to add a₀ = b₀ = 1; this fits the rule. Write (log is the natural logarithm)

α = log a, β = log b, c = β/α > 1, r_n = b_n/a_n.

For 0 < u < 1 let a(u) = exp(u e^(−1/u)) and B(u) = exp(e^(−u)/u). The function u e^(−1/u) is continuous and strictly increasing, it tends to 0 for u → 0, and it is 1/e for u = 1. So every a with 1 < a < e^(1/e) is a(u) for exactly one u in (0, 1). Then **β(a)** means B(u).

**Theorem.**

1. If 1 < a < e^(1/e), then β(a) > a. For a < b ≤ β(a) we have a_n < b_n for **every** n.
2. If 1 < a < e^(1/e) and b > β(a), then a_n > b_n for all large even n.
3. If a ≥ e^(1/e) and b > a, then a_n > b_n for all large even n.

For odd n always a_n < b_n (Corollary 2.3 of the source, and (1) below).

*β(a) > a.* This says e^(−u)/u > u e^(−1/u). As 0 < u < 1, we have e^(−u) > e^(−1/u) and 1/u > u. ∎

Both sequences increase strictly: a₁ = a > 1 = a₀ and b₁ = b > 1 = b₀, and b_n > b_{n−1} gives a_{n+1} > a_n, and in the same way for b.

## 2. The theorem of the source

**Lemma 1** (Theorem 2.1 of Manyama). For m ≥ 1

r_{2m} < r_{2m−1} < r_{2m+1}. (1)

*Proof.* This is the proof of the source, with the start of the induction included in the general step. Start one place earlier: a₋₁ = b₋₁ = 0 also fits the rule, because a⁰ = b⁰ = 1. Two facts are used. The function f(x) = log x/(x − 1) decreases for x > 1, because the logarithm is concave. The function g(x) = x log x/(x − 1) increases for x > 1, because x log x is convex.

*Even step.* Let k be even, k ≥ 0. Suppose that b_k a_{k−1} ≤ b_{k−1} a_k (this is r_k ≤ r_{k−1}, and 0 ≤ 0 for k = 0), and that r_k < r_{k+1}. Then r_{k+2} < r_{k+1}.
The claim says b^(a_{k+1} − a_k) < a^(b_{k+1} − b_k), that is, (a_{k+1} − a_k) β < (b_{k+1} − b_k) α. Put s = a_{k+1}/a_k and t = b_{k+1}/b_k. Then log s = α(b_k − b_{k−1}) and log t = β(a_k − a_{k−1}), and 1 < s < t. So f(t) < f(s) says

β(a_k − a_{k−1})(s − 1) < α(b_k − b_{k−1})(t − 1).

Multiply by a_k b_k. With a_k(s − 1) = a_{k+1} − a_k and b_k(t − 1) = b_{k+1} − b_k this is

β · b_k(a_k − a_{k−1}) · (a_{k+1} − a_k) < α · a_k(b_k − b_{k−1}) · (b_{k+1} − b_k).

By the assumption, a_k(b_k − b_{k−1}) ≤ b_k(a_k − a_{k−1}). So the right side is at most α · b_k(a_k − a_{k−1}) · (b_{k+1} − b_k), and the positive factor b_k(a_k − a_{k−1}) can be cancelled.

*Odd step.* Let k be even, k ≥ 0. Suppose that b_{k−1} a_{k+1} ≤ b_{k+1} a_{k−1} (this is r_{k−1} ≤ r_{k+1}), that r_{k+2} < r_{k+1}, and that r_{k+1} > 1. Then r_{k+3} > r_{k+1}.
The claim says (b_{k+2} − b_k) α < (a_{k+2} − a_k) β. Put s = a_{k+2}/a_k and t = b_{k+2}/b_k, both larger than 1.
If t ≤ s, then use b_k α = log a_{k+1} < log b_{k+1} = a_k β. So (t − 1) b_k α < (s − 1) a_k β, which is the claim.
If s < t, then g(s) < g(t). Here log s = α(b_{k+1} − b_{k−1}) and log t = β(a_{k+1} − a_{k−1}). As before, multiplication by a_k b_k gives

α · a_{k+2}(b_{k+1} − b_{k−1}) · (b_{k+2} − b_k) < β · b_{k+2}(a_{k+1} − a_{k−1}) · (a_{k+2} − a_k).

Now b_{k+1} − b_{k−1} ≥ r_{k+1}(a_{k+1} − a_{k−1}) ≥ r_{k+2}(a_{k+1} − a_{k−1}). So b_{k+2}(a_{k+1} − a_{k−1}) ≤ a_{k+2}(b_{k+1} − b_{k−1}), and this positive factor can be cancelled.

*Induction.* We have r₀ = 1 < r₁ = b/a. The even step with k = 0 gives r₂ < r₁, and then the odd step with k = 0 gives r₃ > r₁. If (1) holds for m, then the even step with k = 2m gives r_{2m+2} < r_{2m+1}, and the odd step with k = 2m gives r_{2m+3} > r_{2m+1}. ∎

By (1), r_n > 1 for odd n.

For n ≥ 0 we have log a_{n+1} = α b_n and log b_{n+1} = β a_n. So

a_{n+1} < b_{n+1} exactly if r_n < c, and the same with = and >. (2)

**Lemma 2** (from Section 3 of the source). If a_{2m+2} ≤ b_{2m+2} for some m ≥ 1, then a_{2m} < b_{2m}.

*Proof.* By (2), r_{2m+1} ≤ c. By (1), r_{2m−1} < r_{2m+1} ≤ c. Use (2) again. ∎

So once the order is reversed at an even n, it stays reversed at all larger even n.

## 3. Limits

**Lemma 3.** Either both sequences tend to infinity, or they have finite limits x and y. In the second case x = a^y, y = b^x and 1 < x < y.

*Proof.* The sequences increase, and if one is bounded, then so is the other. Limits satisfy the two equations, and x > a₁ > 1. If x ≥ y, then log x = yα < yβ ≤ xβ = log y. This is a contradiction. ∎

**Lemma 4.** (i) If a = a(u) with 0 < u < 1, then the sequences are bounded exactly if b ≤ β(a). (ii) If a ≥ e^(1/e), then they are unbounded.

For two bases this is classical. The region of all pairs (a, b) for which such towers converge was found by I. N. Baker and P. J. Rippon (1985), and β(a) is a part of its boundary. Here is a short proof of what is needed.

*Proof.* (i) Let b ≤ β(a), that is, β ≤ e^(−u)/u. Then a_n ≤ e^u and b_n ≤ e^(1/u) for all n. This is true for n = 0. If it is true for n, then

α b_n ≤ u e^(−1/u) e^(1/u) = u and β a_n ≤ (e^(−u)/u) e^u = 1/u,

so it is true for n + 1.

Now let the sequences be bounded, with limits x, y. Put s = log x > 0. Then s = yα gives y = s/(u e^(−1/u)), so log y = log(s/u) + 1/u. By e^z ≥ 1 + z, used twice,

xβ = log y ≤ s/u − 1 + 1/u = (1 + s − u)/u ≤ e^(s−u)/u = x e^(−u)/u.

So β ≤ e^(−u)/u, that is, b ≤ β(a).

(ii) Suppose there are limits x < y. As α ≥ 1/e, we get log x = yα > x/e. But log x ≤ x/e for all x > 0. This is a contradiction. ∎

## 4. Bounded sequences: the order is never reversed

Let the sequences be bounded, with limits x < y (Lemma 3). If a_{2m} ≥ b_{2m} for some m, then this holds for all larger m by Lemma 2, and so x ≥ y. This is a contradiction. So a_n < b_n for all even n, and for all odd n by (1). With Lemma 4 (i) this proves part 1 of the theorem.

## 5. Unbounded sequences: the order is reversed at last

Let both sequences tend to infinity. Suppose that a_{2m} ≤ b_{2m} for infinitely many m. By Lemma 2 this holds for all m. We look for a contradiction.

By (2), r_n ≤ c for all odd n. By (1), r_n < c also for all even n ≥ 2. Put d_n = c − r_n ≥ 0. Then

log r_{n+1} = β a_n − α b_n = α a_n d_n. (3)

Let n be odd.

* *Upper bound.* By (3) for n + 1 and by r_{n+2} ≤ c: α a_{n+1} d_{n+1} ≤ log c. (4)
* *Lower bound.* By (4), d_{n+1} → 0, so r_{n+1} → c. As c > 1, there is κ > 0 with log r_{n+1} ≥ κ for all large n. By (3) this is α a_n d_n ≥ κ. (5)
* By (1), r_{n+1} < r_n, so d_{n+1} > d_n.

Together: log c ≥ α a_{n+1} d_{n+1} ≥ α a_{n+1} d_n ≥ κ a_{n+1}/a_n for all large odd n. So a_{n+1}/a_n is bounded. But n is odd, so b_n > a_n and

a_{n+1}/a_n = e^(α b_n)/a_n > e^(α a_n)/a_n,

and this tends to infinity with a_n. This is a contradiction. So a_{2m} > b_{2m} for all large m. With Lemma 4 this proves parts 2 and 3. ∎

## 6. The threshold

Let t = β(a) for 1 < a < e^(1/e), and t = a for a ≥ e^(1/e). The theorem says: up to t no b > a gives a reversal, and each b > t does for all large even n.

**Corollary 1** (no form of Conjecture 3.1 is used). Let T_n be the infimum of all b > a with a_n ≥ b_n. (There are such b for every even n: if b/a ≥ c, then c ≤ r₁ ≤ r_{n−1}, and (2) applies.) Then T_{2m} → t.

*Proof.* By part 1, T_{2m} ≥ t for all m. (For t = a this is clear.) Let δ > 0. For b = t + δ and all large m we have a_{2m} > b_{2m}, so T_{2m} ≤ t + δ. ∎

**Corollary 2.** Suppose that there are numbers ε_{a,2m} ≥ 0 as in Conjecture 3.1 of the source: for b > a, the number b is smaller than, equal to or larger than a + ε_{a,2m} exactly if a_{2m} is smaller than, equal to or larger than b_{2m}. Then ε_{a,2m} → t − a. The limit is 0 for a ≥ e^(1/e), as in Conjecture 3.2, and it is β(a) − a > 0 for 1 < a < e^(1/e).

*Proof.* If ε_{a,2m} has this property, then a + ε_{a,2m} = T_{2m}. ∎

The restriction to b > a is the one of Definition 1.1 of the source. For b = a the two towers are equal.

**At the boundary.** For b = β(a) the limits are x = e^u and y = e^(1/u), and a_n < b_n for all n.
