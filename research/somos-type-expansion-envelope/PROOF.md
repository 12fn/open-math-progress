# The expansion lies around its value: the proof

This page belongs to [README.md](README.md). Section 1 has the theorem, Section 2 a complete elementary proof, which is also in [Lean 4](lean/README.md). Section 3 gives the two conjectures. Section 4 has a second proof with an integral. It explains the signs and gives a closed form for the coefficients.

## 1. The theorem

Let 0 < z < 1, let M ≥ 2 be an integer, and let x > 0 be real. For y > 0 put

φ(y) = 1/y − ln(1 + 1/y) − Σ_{j=2}^{M−1} (−1)^j/(j y^j), and R(x) = Σ_{i≥0} z^i φ(x + i).

(For M = 2 the finite sum is empty.) Let a_M, a_{M+1}, … be the numbers with

a_j − z Σ_{k=M}^{j} (−1)^{j−k} C(j−1, j−k) a_k = (−1)^j/j for all j ≥ M. (1)

The term k = j in the sum is a_j. So (1) reads (1 − z)a_j = (−1)^j/j + z Σ_{k=M}^{j−1} …, and since z < 1 it gives the a_j one after the other. Let S_J(x) = Σ_{j=M}^{J} a_j/x^j, with S_{M−1} = 0.

**Theorem.** For every integer J ≥ M − 1 and every x > 0:

- (−1)^{J+1} (R(x) − S_J(x)) > 0. So S_J(x) > R(x) for even J, and S_J(x) < R(x) for odd J.
- |R(x) − S_J(x)| < |a_{J+1}|/x^{J+1}.

Moreover (−1)^j a_j > 0 for all j ≥ M.

In words: the error has the sign of the first term that is left out, and it is smaller than this term. Such a series is said to *envelop* its value. The series itself need not converge.

## 2. Proof

**Step 1: the signs of the a_j.** By induction, let (−1)^k a_k > 0 for M ≤ k < j. Multiply (1) by (−1)^j. Since (−1)^j (−1)^{j−k} = (−1)^k,

(1 − z)(−1)^j a_j = 1/j + z Σ_{k=M}^{j−1} C(j−1, j−k) (−1)^k a_k > 0.

**Step 2: two remainders.** Let n ≥ 0 and t > 0.

(a) (−1)^n [ln(1 + t) − Σ_{r=0}^{n−1} (−1)^r t^{r+1}/(r + 1)] > 0. For t = 0 the left side is 0, and its derivative is (−1)^n (1/(1 + t) − (1 − (−t)^n)/(1 + t)) = t^n/(1 + t) > 0.

(b) (−1)^n [(1 + t)^{−k} − T_{k,n}(t)] ≥ 0 for k ≥ 1, where T_{k,n}(t) = Σ_{r=0}^{n−1} (−1)^r C(k+r−1, r) t^r. For k = 1 the left side is t^n/(1 + t). By Pascal's rule C(k+r, r) = C(k+r−1, r) + C(k+r−1, r−1),

(1 + t) T_{k+1,n}(t) = T_{k,n}(t) − (−1)^n c t^n, with c = C(k+n, n) − C(k+n−1, n) ≥ 0.

Hence (1 + t)(−1)^n [(1 + t)^{−k−1} − T_{k+1,n}] = (−1)^n [(1 + t)^{−k} − T_{k,n}] + c t^n ≥ 0. This is the step from k to k + 1.

Now let y > 0, t = 1/y, and 1 ≤ k ≤ J. Take n = J + 1 − k in (b), divide by y^k and put j = k + r:

(y + 1)^{−k} = Σ_{j=k}^{J} (−1)^{j−k} C(j−1, j−k) y^{−j} + ρ_k(y), with (−1)^{J+1−k} ρ_k(y) ≥ 0. (2)

**Step 3: one step in x.** Put ψ(y) = φ(y) − (S_J(y) − z S_J(y + 1)). We show (−1)^{J+1} ψ(y) > 0 for all y > 0. By (2) and (1),

S_J(y) − z S_J(y + 1) = Σ_{j=M}^{J} y^{−j} [a_j − z Σ_{k=M}^{j} (−1)^{j−k} C(j−1, j−k) a_k] − z Σ_{k=M}^{J} a_k ρ_k(y) = Σ_{j=M}^{J} (−1)^j/(j y^j) − z Σ_{k=M}^{J} a_k ρ_k(y).

Therefore

ψ(y) = [1/y − ln(1 + 1/y) − Σ_{j=2}^{J} (−1)^j/(j y^j)] + z Σ_{k=M}^{J} a_k ρ_k(y).

The bracket is −[ln(1 + t) − Σ_{r=0}^{J−1} (−1)^r t^{r+1}/(r + 1)] with t = 1/y. By (a) with n = J it has strictly the sign (−1)^{J+1}. By Step 1 and (2), a_k ρ_k(y) is 0 or has the sign (−1)^k (−1)^{J+1−k} = (−1)^{J+1}. So ψ(y) has the sign (−1)^{J+1}.

**Step 4: adding up.** Step 3 with J = M − 1 and with J = M (where the bracket alone is used) gives 0 < (−1)^M φ(y) < 1/(M y^M). So the series for R(x) converges. The numbers |S_J(x + i)| are bounded by Σ |a_j|/x^j. So the series Σ z^i S_J(x + i) converges as well, and

Σ_{i≥0} z^i [S_J(x + i) − z S_J(x + i + 1)] = Σ_{i≥0} z^i S_J(x + i) − Σ_{i≥1} z^i S_J(x + i) = S_J(x).

Hence R(x) − S_J(x) = Σ_{i≥0} z^i ψ(x + i), and every term has the sign (−1)^{J+1}. This is the first claim.

**Step 5: the size.** Use the first claim for J and for J + 1. The numbers (−1)^{J+1}(R − S_J) and (−1)^{J+1}(S_J + a_{J+1}/x^{J+1} − R) are both positive. Their sum is (−1)^{J+1} a_{J+1}/x^{J+1} = |a_{J+1}|/x^{J+1}. So the first one is smaller than this. ∎

*Remark.* Ma and Chen prove their inequality (3.8), the case m = 4 with two and three terms, in the same way: an inequality for one step (their Lemma 2.2), and then a sum over k. For one step they compute polynomials. H.-Q. Tang and A.-M. Xu (J. Math. Inequal. 14 (2020), 601–609) do the same for M = 2, J = 6 and J = 7, for all z in (0, 1). Step 3 replaces the polynomials by an argument for all orders.

## 3. The two conjectures

γ(z) = Σ_{k≥1} z^{k−1}(1/k − ln((k+1)/k)), and γ_n(z) is the sum of the terms with k ≤ n.

**Ma and Chen.** Let m ≥ 2. Their recursion (2.3) is

a_j = (−1)^j/(m−1) · { m/j + Σ_{k=m}^{j−1} (−1)^k a_k C(j−1, j−k) }, j ≥ m.

This is (1) with z = 1/m and M = m, solved for a_j. With k = n + 1 + i, the expression in braces in their conjecture is

B = γ(1/m) − γ_n(1/m) − Σ_{k≥n+1} Σ_{j=2}^{m−1} (−1)^j/(j m^{k−1} k^j) = m^{−n} R(n + 1).

By the theorem with x = n + 1, for all n ≥ 0 and all N with 2N ≥ m − 1,

**m^{−n} S_{2N+1}(n + 1) < B < m^{−n} S_{2N}(n + 1).** (3)

The conjecture (3.12) says (−1)^m m^{−n} S_{2N} < (−1)^m B < (−1)^m m^{−n} S_{2N+1}.

- If m is odd, multiply (3) by −1. This gives (3.12) as printed.
- If m is even, (3) is (3.12) with the two outer sides exchanged. As printed, (3.12) is then false for every n and every N ≥ m/2. One sees this without (3): the printed left side minus the printed right side is −m^{−n} a_{2N+1}/(n+1)^{2N+1}, and this is positive by Step 1.

If 2N < m − 1, both sums in (3.12) are empty, and it would say 0 < … < 0. This is not meant.

**Xu.** The recursion (3.22), (3.23) for the numbers c_k(z) is (1) with M = 2, since C(k−1, j−1) = C(k−1, k−j). And γ(z) − γ_{N−1}(z) = z^{N−1} R(N) with M = 2. So for all 0 < z < 1 and all positive integers p, q, N

z^{N−1} Σ_{k=2}^{2p+1} c_k(z)/N^k < γ(z) − γ_{N−1}(z) < z^{N−1} Σ_{k=2}^{2q} c_k(z)/N^k.

These are both inequalities of Theorem 3.1 of Xu, without the conditions on N. For p = q = 3 and N ≥ 2 this is Theorem 2.1 of Tang and Xu. The conjecture in Remark 3.2 asks for this for some fixed z.

## 4. A second proof with an integral

Write [s] and {s} for the integer part and the fractional part of s.

**Formula.** (−1)^M R(x) = ∫₀^∞ w(s) (x + s)^{−M} ds, with w(s) = z^{[s]} (1 − {s})^{M−1}. (4)

*Proof.* Taylor's formula with integral remainder for u ↦ ln(y + u), from u = 0 to u = 1, is

ln(1 + 1/y) = Σ_{j=1}^{M−1} (−1)^{j−1}/(j y^j) + (−1)^{M−1} ∫₀¹ (1 − u)^{M−1} (y + u)^{−M} du,

because the M-th derivative is (−1)^{M−1}(M−1)!(y + u)^{−M}. So φ(y) = (−1)^M ∫₀¹ (1 − u)^{M−1}(y + u)^{−M} du. Put y = x + i, multiply by z^i, add up, and write s = i + u. ∎

**The envelope again.** w is positive, and its moments μ_l = ∫₀^∞ w(s) s^l ds are finite, because z < 1. The derivatives of g(s) = (x + s)^{−M} alternate in sign, and their absolute values decrease strictly. By Taylor's formula with Lagrange's remainder, for s > 0 the difference between g(s) and its Taylor polynomial at 0 of degree L − 1 has the sign (−1)^L, and it is smaller than |g^{(L)}(0)| s^L/L!. Multiply by w and integrate. With

b_{M+l} = (−1)^{M+l} C(M+l−1, l) μ_l

this gives the claims of the theorem with b_j in place of a_j. This is the classical argument for integrals of this kind.

**b_j = a_j.** It follows that R(x) = Σ_{j=M}^{J} b_j/x^j + O(x^{−J−1}) for x → ∞ and every J. By definition R(x) − z R(x + 1) = φ(x), and φ(x) = Σ_{j≥M} (−1)^j/(j x^j) for x > 1. Insert the expansion of R and (x + 1)^{−k} = Σ_{j≥k} (−1)^{j−k} C(j−1, j−k) x^{−j}, and compare the coefficients of x^{−j}. The b_j satisfy (1), and (1) has only one solution. ∎

So there is a closed form for the coefficients:

|a_j| = C(j−1, M−1) ∫₀^∞ z^{[s]} (1 − {s})^{M−1} s^{j−M} ds = C(j−1, M−1) Σ_{i≥0} z^i ∫₀¹ (1 − u)^{M−1} (i + u)^{j−M} du.

For M = 2 Xu has another closed form, with Eulerian fractions.
