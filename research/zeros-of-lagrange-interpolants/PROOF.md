# Zeros of Taylor sections and of Lagrange interpolants: the proofs

This page belongs to [README.md](README.md), which has the question, the references and the status. No human expert has read it. Section 1 has the notation and the two theorems. Sections 2 and 3 prove Theorem 1: the conjecture is false. Section 4 proves Theorem 2: the statement about the zeros that the authors wanted to derive from it is true. Section 5 has remarks. The program [check.py](check.py) tests the formulas.

## 1. Notation and statements

Let ρ > 0. A_ρ is the set of functions f that are analytic in the disc D_ρ = {|z| < ρ} but not on the whole closed disc. So the Taylor series f(z) = Σ a_m zᵐ has the radius of convergence ρ. Let 0 < σ < ρ. Write

- S_n(z, f) = a_0 + a_1 z + … + a_n zⁿ, the *Taylor section*;
- L_n(z, f), the polynomial of degree at most n that agrees with f at the n + 1 roots of zⁿ⁺¹ = σⁿ⁺¹, the *nodes*;
- P_n = L_n − S_n.

At a node, t^(j + k(n+1)) = tʲ σ^(k(n+1)). So the Taylor series gives

L_n(z, f) = Σ_{j=0}^{n} zʲ Σ_{k≥0} a_{j+k(n+1)} σ^{k(n+1)}, and P_n is the same sum with k ≥ 1. (1)

In the conjecture, z_{1,n}, …, z_{l,n} are the distinct zeros of S_n in D_ρ, except those that belong to the zeros of f. If f has no zeros, nothing is left out. (In the theorem of the paper the zeros lie on the circle |z| = ρ itself. If one counts the zeros of S_n on this circle, or in the whole plane, the numbers (2) can only become smaller, and Theorem 1 contradicts the conjecture in the same way.) For each of them

ε_{k,n} = ½ min { min_{j≠k} |z_{j,n} − z_{k,n}|, ρ − 1, ρ²/σ − ρ }, (2)

and C_{k,n} is the circle round z_{k,n} with radius ε_{k,n}. The conjecture says, for ρ > max{1, σ} and every f in A_ρ, that |P_n/S_n| < 1 on all these circles if n is large enough.

**Theorem 1.** Let 0 < σ < ρ. There are a function f in A_ρ without zeros in D_ρ, with real Taylor coefficients, and numbers n_1 < n_2 < … with the following property. For every i the section S_{n_i} has two different zeros w_i and w_i′ in D_ρ, and

|P_{n_i}(z, f)| > i · |S_{n_i}(z, f)| for |z − w_i| ≤ ½|w_i′ − w_i| and for |z − w_i′| ≤ ½|w_i′ − w_i|.

If ρ > 1, the circles C_{k,n} round w_i and w_i′ lie in these discs, by (2). So the conjecture is false for every ρ > max{1, σ}, and for infinitely many n not only (4.5) fails: |P_n/S_n| is larger than i on the two whole circles. In the two discs L_n = S_n + P_n has no zero at all. So the conclusion that the authors draw from the conjecture, one zero of L_n in or on each circle, fails too.

**Theorem 2.** Let 0 < σ < ρ and f ∈ A_ρ. Let Λ be a sequence of integers n with |a_n|^{1/n} → 1/ρ. (There is one, because the radius of convergence is ρ.) Then for n ∈ Λ, n → ∞, the zeros of L_n(z, f) are uniformly distributed on the circle |z| = ρ: L_n has the exact degree n for large n, and for every continuous bounded function h on the plane the mean value of h over the n zeros tends to (1/2π) ∫₀^{2π} h(ρe^{iθ}) dθ.

So the theorems of Jentzsch and Szegő hold for L_n in place of S_n, without the conjecture. Theorem 2 follows also from known theorems, see Section 4.

## 2. One block

Let G be a real polynomial that is divisible by z⁴ (G = 0 is allowed), and F = e^G = Σ c_m zᵐ. So c_0 = 1 and c_1 = c_2 = c_3 = 0. Let w > σ be real and E = F(w). Let n > max(4, deg G) and T_n = S_n(z, F). For d ≥ 0 we look for real p, q such that

S(z) = T_n(z) + p zⁿ⁻¹ + q zⁿ

has the zeros w and w + d, and a double zero at w if d = 0. Let φ(z) = −T_n(z) z^{1−n}. The condition is that the linear function p + qz agrees with φ at w and w + d (for d = 0: in value and derivative at w). So

q = ∫₀¹ φ′(w + sd) ds, p = φ(w) − qw. (3)

There is exactly one solution, and it depends continuously on d ≥ 0. Write g(z) = p zⁿ⁻¹ + q zⁿ and f = e^{G+g} = F e^g.

**(a) The section.** S_n(z, f) = T_n(z) + g(z). In fact Fg − g has only terms of degree at least n + 3, and g², g³, … begin with degree 2n − 2 > n.

**(b) The size for d = 0.** Let v = p wⁿ⁻¹ and u = q wⁿ. The two conditions are u + v = −T_n(w) and (n − 1)v + nu = −w T_n′(w). So

u = (n − 1) T_n(w) − w T_n′(w), v = −n T_n(w) + w T_n′(w). (4)

As n → ∞ we have T_n(w) → E and T_n′(w) → F′(w), because F is entire. So u + v → −E, u/n → E, v/n → −E. For 0 < r < w and |z| ≤ r we get |g(z)| ≤ |v|(r/w)ⁿ⁻¹ + |u|(r/w)ⁿ, and this tends to 0.

For large n the zero of S_n at w for d = 0 is exactly double. In fact, by (4), w² S_n″(w) = w² T_n″(w) + (n − 1)((n − 2)v + nu) = w² T_n″(w) − (n − 1)(w T_n′(w) + v), and this divided by n² tends to E > 0. So for large n and small d > 0 the zeros w and w + d are simple.

**(c) The value of L_n for d = 0.** *For fixed G and w, and n → ∞,*

(w/σ)ⁿ⁺¹ P_n(w, f) → E(2 − E)/2. (5)

*Proof.* Write N = n + 1. We use (1) and treat k = 1 and k ≥ 2 separately.

*The terms with k ≥ 2.* Choose r with σ < r < w and σw² < r³. By (b), |f| ≤ M := 2 max_{|z|=r} |F| on |z| = r for large n, so |a_m| ≤ M r^{−m}. The terms with k ≥ 2 are together at most

M Σ_{k≥2} (σ/r)^{kN} Σ_{j=0}^{n} (w/r)ʲ ≤ M N (w/r)ⁿ (σ/r)^{2N} / (1 − (σ/r)^N).

Times (w/σ)^N this is at most a constant times N (σw²/r³)^N, which tends to 0.

*The terms with k = 1.* Times (w/σ)^N they are Σ_{m=n+1}^{2n+1} a_m wᵐ. This is S_{2n+1}(w, f), because S_n(w, f) = 0. Now f = F + Fg + Fg²/2 + …, and the terms from g³ on begin with degree 3n − 3 > 2n + 1, as n > 4. So S_{2n+1}(w, f) is the sum of three parts.

- From F: S_{2n+1}(w, F) → E.
- From Fg: v S_{n+2}(w, F) + u S_{n+1}(w, F) = (u + v) S_{n+1}(w, F) + v c_{n+2} wⁿ⁺². The first term tends to −E². The second tends to 0, because v grows like n and F is entire.
- From Fg²/2: the powers z^{2n−2}, z^{2n−1}, z^{2n} in g² leave room for the terms of F up to degree 3, 2, 1. So this part is ½[v² S_3(w, F) + 2uv S_2(w, F) + u² S_1(w, F)] = ½(u + v)² → E²/2, because S_1 = S_2 = S_3 = 1 for F.

The sum tends to E − E² + E²/2 = E(2 − E)/2. ∎

For G = 0 we have E = 1 and the limit is ½. As E > 0, the limit is 0 only if E = 2.

**(d) The size of the ratio.** Suppose that P_n(w, f) ≠ 0 for d = 0. Let i be given. Then for all small d > 0

|P_n(z, f)| > i |S_n(z, f)| for |z − w| ≤ d/2 and for |z − w − d| ≤ d/2. (6)

In fact p and q are continuous in d. So the coefficients of S_n, and the values of f at the nodes, and with them the coefficients of L_n, are continuous in d. The two discs shrink to the point w for d → 0. On them S_n tends uniformly to 0, and P_n tends uniformly to its value at w for d = 0, which is not 0.

## 3. Proof of Theorem 1

We choose w_i, n_i, d_i for i = 1, 2, …, one after the other, and take f = e^g with g = g_1 + g_2 + … . Here g_i = p_i z^{n_i − 1} + q_i z^{n_i} is the block of Section 2 for G = G_{i−1} := g_1 + … + g_{i−1}, w = w_i, n = n_i and d = d_i. Write f_i = e^{G_i} and w_0 = σ.

**The choice.** Suppose that the numbers with an index smaller than i are chosen.

1. Choose w_i with max(w_{i−1}, ρ − 1/i) < w_i < ρ and exp(G_{i−1}(w_i)) ≠ 2. This excludes only finitely many numbers, because G_{i−1} is a polynomial with G_{i−1}(0) = 0.
2. Choose n_i ≥ 5 with n_i − 1 > n_{i−1}, so large that three things are true for d = 0:
   (A) P_{n_i}(w_i, f_i) ≠ 0. This is possible by (5).
   (B) |g_i(z)| < δ_i for |z| ≤ w_{i−1}, where δ_i > 0 is defined below. This is possible by (b).
   (C) q_i > i ρ^{−n_i}. This is possible because q_i w_i^{n_i}/n_i is close to exp(G_{i−1}(w_i)) > 0 and w_i < ρ.
3. Choose d_i > 0 so small that w_i + d_i < ρ, that (B) and (C) still hold, and that (6) holds for f_i with n = n_i. This is possible by continuity and by (d).

Let K_i be the union of the two closed discs in (6). The polynomial L_{n_i}(z, f_i e^h) depends only on the values of f_i e^h at the nodes, which have modulus σ. So by compactness there is η_i > 0 with this property:

if h is analytic in D_ρ and |h| ≤ η_i on |z| = σ, then |L_{n_i}(z, f_i e^h) − S_{n_i}(z, f_i)| > i |S_{n_i}(z, f_i)| on K_i. (7)

The number δ_i in step 2 is δ_i = 2^{−i} min(1, η_1, …, η_{i−1}). It depends only on earlier choices.

As n_1 ≥ 5 and n_i − 1 > n_{i−1}, all blocks are divisible by z⁴ and have no power in common.

**f is analytic in D_ρ and has no zeros there.** For |z| ≤ w_j we have |g_i(z)| < 2^{−i} for all i > j, by (B). As w_j → ρ, the series g converges uniformly on compact subsets of D_ρ. So f = e^g is analytic there and has no zeros.

**The ratio.** Fix j and let h = Σ_{i>j} g_i. So f = f_j e^h. On |z| = σ we have |h| ≤ Σ_{i>j} 2^{−i} η_j ≤ η_j. All powers in h are at least n_{j+1} − 1 > n_j. So S_{n_j}(z, f) = S_{n_j}(z, f_j), and (7) gives |P_{n_j}(z, f)| > j |S_{n_j}(z, f)| on K_j. The zeros of S_{n_j} in question are w_j and w_j′ = w_j + d_j, both in D_ρ.

**f is not analytic on the whole circle |z| = ρ.** Suppose that f is analytic in a larger disc. Then f has only finitely many zeros with |z| ≤ ρ, and all of them have |z| = ρ. So g′ = f′/f is analytic in a larger disc except for finitely many simple poles on |z| = ρ. The coefficient of zᵐ⁻¹ in g′ is therefore at most C ρ^{−m} for some constant C. So the coefficient of zᵐ in g is at most C ρ^{−m}/m. But for m = n_i this coefficient is q_i > i ρ^{−n_i}. This is a contradiction for large i. So f ∈ A_ρ. ∎

**One block in numbers.** For G = 0, σ = 1, w = 1.7, n = 12, d = 0.001 the program shows with exact fractions that |P_12/S_12| > 28 on both discs. For d → 0 one has S_n(z) = 1 − n xⁿ⁻¹ + (n − 1) xⁿ with x = z/w. A single block is an entire function. Only the infinite series of blocks gives a function in A_ρ, and infinitely many n.

## 4. Proof of Theorem 2

**This is a use of known theorems.** Ivanov and Saff (1990) quote the following special case of a theorem of R. Grothmann. Let ρ = 1. If polynomials of exact degree n satisfy (i) limsup (1/n) log max_{|z|≤1} |L_n| ≤ 0, (ii) the part of the zeros in every compact subset of the open disc tends to 0, and (iii) liminf max_K [(1/n) log |L_n(z)| − log|z|] ≥ 0 for some compact set K outside of the closed disc, then the zeros are uniformly distributed on the circle in the limit. The steps 1 and 2 below give (i) and (ii), and (iii) follows from (H1) and the maximum principle for log|L_n(z)/zⁿ| outside of a circle, whose value at infinity is log|b_n|. We add a direct proof, so that this page is complete.

**Step 1: three estimates.** Let b_n be the coefficient of zⁿ in L_n. We show:

(H1) |b_n|^{1/n} → 1/ρ for n ∈ Λ; (H2) for every R ≥ ρ, limsup (1/n) log max_{|z|≤R} |L_n(z)| ≤ log(R/ρ), and this is uniform for R in bounded intervals; (H3) L_n → f uniformly on compact subsets of D_ρ.

Let σ < r < ρ. There is M with |a_m| ≤ M r^{−m} for all m. By (1), the coefficient of zʲ in P_n is at most

M r^{−j} Σ_{k≥1} (σ/r)^{k(n+1)} ≤ M′ r^{−j} (σ/r)ⁿ, for some constant M′. (8)

(H1): for j = n this is at most M′(σ/r²)ⁿ. Choose r so close to ρ that σ/r² < 1/ρ. Then |b_n − a_n| is exponentially smaller than |a_n| for n ∈ Λ.
(H2): all coefficients of L_n are at most (M + M′) r^{−j}, so |L_n(z)| ≤ (M + M′)(n + 1)(R/r)ⁿ for |z| ≤ R, R ≥ ρ. Now let r → ρ.
(H3): by (8), P_n → 0 uniformly on |z| ≤ s for each s < r, and S_n → f there.

**Step 2: the modulus of the zeros.** Let n ∈ Λ be so large that b_n ≠ 0, and let z_1, …, z_n be the zeros of L_n. The function f is not identically 0. So by (H3) and the theorem of Hurwitz the number of zeros in a disc |z| ≤ s, s < ρ, stays bounded.

For the zeros outside we use that the mean value of log|ρe^{iθ} − t| over θ is log max(ρ, |t|) (Jensen's formula for a linear factor). So

log|b_n| + Σ_j log max(ρ, |z_j|) = (1/2π) ∫₀^{2π} log|L_n(ρe^{iθ})| dθ ≤ log max_{|z|=ρ} |L_n|.

Divide by n and use (H1) and (H2) with R = ρ. The result is

(1/n) Σ_j log⁺(|z_j|/ρ) → 0. (9)

So for each s > ρ the part of the zeros with |z_j| > s tends to 0.

**Step 3: the angles.** Let ν_n be the measure with mass 1/n at each z_j. By Step 2 every subsequence of Λ has a further subsequence for which ν_n tends weakly to a probability measure ν, and ν lives on the circle |t| = ρ. We show that ν is always the uniform measure. This proves the theorem.

Let χ ≥ 0 be a continuous function with compact support in {|z| > ρ}. The function V(t) = ∫ χ(z) log|z − t| dA(z), where dA is the area, is continuous in t, and |V(t)| ≤ C(1 + log⁺(|t|/ρ)). By (9) the zeros with large |t| do not contribute in the limit. So ∫V dν_n → ∫V dν. On the other side

∫V dν_n = ∫ χ(z) (1/n) log|L_n(z)/b_n| dA(z) ≤ ∫ χ(z) log|z| dA(z) + o(1),

by (H1) and (H2). Let U(z) = ∫ log|z − t| dν(t). It is continuous for |z| > ρ. The inequality holds for all χ, so U(z) ≤ log|z| for |z| > ρ. The function

U(z) − log|z| = ∫ log|1 − t/z| dν(t)

is harmonic for |z| > ρ, also at infinity, where it is 0. It is never positive. So by the maximum principle it is 0 everywhere. Its expansion is −Re Σ_{k≥1} m_k z^{−k}/k with m_k = ∫ tᵏ dν(t). So all m_k are 0 for k ≥ 1. A probability measure on a circle with these moments is the uniform one. ∎

**The two classical statements.** *Jentzsch:* every disc round a point of |z| = ρ contains zeros of L_n for infinitely many n. In fact, for n ∈ Λ, the number of zeros in it grows in proportion to n. *Szegő:* the arguments of the zeros of L_n, n ∈ Λ, are uniformly distributed in the limit. (Bounded many zeros may be at or near 0; they do not matter.) The same Λ works for S_n: (H1) to (H3) are true for S_n with b_n = a_n.

## 5. Remarks

**No contradiction to the theorem of the paper.** For f_m(z) = zᵐ/(ρ − z) the authors prove |P_n/S_n| < 1 on their circles (Lemma 2.1). There the zeros of S_n, apart from 0, are equally spaced on the circle |z| = ρ. Their distance is about 2πρ/n, and |S_n| on the small circles is not small enough to cause trouble. In Theorem 1 the distance of two zeros is chosen extremely small.

**Where the problem comes from.** P_n is about (σ/ρ)ⁿ near |z| = ρ, up to factors that are not exponential. If two zeros of S_n are much closer than the square root of that, S_n is smaller than P_n on the small circles round them. The estimates (4.2) and (4.3) of the paper bound both P_n and S_n from above. A lower bound for S_n on the circles would be needed.

**What is not answered.** We do not know whether a rational function f can violate the conjecture, or whether the conjecture is true for each f if the zeros of S_n are not exponentially close to each other. Theorem 1 says nothing about the numbers n that are not in the sequence n_i. So we do not know whether for every f the inequality is true for infinitely many n.

**The last sentence of the conjecture.** The statement ε_{k,n} → 0 is not true for all f in A_ρ. Let

F(y) = 1 + y − y²/25 + (1/25) Σ_{k≥2} 2^{1−k} y^{2k²}, and f(z) = F(z²/ρ²).

The radius of convergence of F is 1, so f ∈ A_ρ. For m ≥ 2 let F_m be the Taylor section of F of degree m.

- *At most one zero.* We have Σ_{j≥2} j·|coefficient of yʲ| = (2 + Σ_{k≥2} 2k² · 2^{1−k})/25 = (2 + 22)/25 < 1, because Σ_{k≥1} k²/2ᵏ = 6. So Re F_m′ > 0 and Re F′ > 0 for |y| ≤ 1. Therefore F_m and F take no value twice in |y| ≤ 1.
- *One zero.* All exponents from 2 on are even, and Σ_{k≥2} 2^{1−k} = 1. So F(−1) = 0, and F_m(−1) < 0 < 1 = F_m(0) for every m ≥ 2. So F_m has exactly one zero y_m in |y| ≤ 1, and −1 < y_m < 0. The only zero of F in |y| ≤ 1 is −1. As F_m → F uniformly there, y_m → −1.

So f has no zeros in D_ρ, and for n ≥ 4 the section S_n(z, f) = F_m(z²/ρ²), with m the integer part of n/2, has exactly the two zeros ± iρ|y_m|^{1/2} in |z| ≤ ρ. Their distance tends to 2ρ. For ρ > max{1, σ} the numbers (2) for these two zeros therefore tend to ½ min{ρ − 1, ρ²/σ − ρ} > 0, and not to 0. (If one counts the zeros of S_n in the whole plane, this example decides nothing, because other zeros lie close outside the disc.) The example says nothing about the inequality. ∎
