# Removing the phase of a positive definite function: the proofs

This page belongs to [README.md](README.md), which has the question, the references and the status. An AI session that did not write the proofs has refereed them. No human expert has read them. Section 1 has the statements, Section 2 the characterisation, Section 3 the proof for digit series, Section 4 its corollaries, Section 5 Kronecker sets, Section 6 other groups, and Section 7 the consequence for the source. The program [check.py](check.py) tests the formulas with numbers. It proves nothing.

**Notation.** e(t) = exp(2πit), and ‖t‖ is the distance from t to the nearest integer. So |e(t) − 1| = 2 sin(π‖t‖) ≥ 4‖t‖. μ is a probability measure on the circle T, and φ(n) = ∫ zⁿ dμ. L⁰(μ, T) is the group of measurable functions from T to T, up to equality μ-almost everywhere, with convergence in μ-measure.

## 1. The statements

We say that z₀ ∈ T *works* for μ if |φ(n)| → 1 implies z₀ⁿ φ(n) → 1. With ε and δ: for every ε > 0 there is a δ > 0 such that |φ(n)| > 1 − δ implies |z₀ⁿ φ(n) − 1| < ε, for all integers n. The two forms are the same. (If the second one fails for some ε, take n_i with |φ(n_i)| > 1 − 1/i and |z₀^{n_i} φ(n_i) − 1| ≥ ε.)

Let ε_2, ε_3, … be independent random variables with values in {0, 1, …, h − 1}. We call them *digits*. Let μ be the law of e(X), where X = Σ_{k≥2} ε_k/k!.

**Theorem 1.** Let E_k be the mean of ε_k, V_k its variance and D_k = ‖E_k‖. If V_k ≤ C·D_k for all k with a constant C, and Σ D_k = ∞, then no z₀ works for μ.

**Corollary 1 (fair coins).** Let ε_k be 0 or 1, each with probability 1/2. Then no z₀ works. More is true: for every z₀ ∈ T there are n_i with |φ(n_i)| → 1 and z₀^{n_i} φ(n_i) → −1. The same holds for the real function f(n) = ∏_{k≥2} cos(πn/k!).

**Corollary 2 (equally likely digits).** Let ε_k be uniform on {0, …, h − 1}, h ≥ 2. If h is even, no z₀ works. If h is odd, z₀ = e(−((h − 1)/2) Σ_{k≥2} 1/k!) works. For every h, μ has no atoms and no absolutely continuous part, and φ(k!) → 1.

**Corollary 3 (biased coins).** Let ε_k be 1 with probability p_k and 0 otherwise. Some z₀ works if and only if Σ min(p_k, 1 − p_k) < ∞, and if and only if μ has an atom.

**Theorem 2 (characterisation).** Let G_μ be the closure of {t·zⁿ : t ∈ T, n ∈ ℤ} in L⁰(μ, T). For every μ these are equivalent:

- (a) some z₀ works for μ;
- (b) there is a point a ∈ T such that an additional atom at a changes nothing: with ν = (μ + δ_a)/2, |φ(n)| → 1 implies |∫ zⁿ dν| → 1;
- (c) there is a continuous homomorphism X: G_μ → T with X(t) = t for all constants t ∈ T;
- (d) the constants split off: G_μ is, as a topological group, the direct product of T and a closed subgroup.

In (b) and (c), z₀ = 1/a and z₀ = 1/X(z).

**Corollary 4.** (i) If ν is a probability measure, absolutely continuous with respect to μ, and z₀ works for ν, then z₀ works for μ. So if one part of a mixture has a z₀, the mixture has one. (ii) If μ has an atom at a, then 1/a works. (iii) If limsup |φ(n)| < 1 for |n| → ∞, then every z₀ works. (iv) If μ has an absolutely continuous part, then every z₀ works. (v) If G_μ is locally compact, some z₀ works.

Parts (ii) and (iv) are in the source, without proof.

**Theorem 3 (Kronecker sets).** Let P ⊂ T be a compact set such that every continuous function P → T is a uniform limit on P of functions zⁿ. If μ is a probability measure on P without atoms, no z₀ works for μ.

**Theorem 4 (all abelian groups).** Let G be an abelian group without topology. If G is finite, then for every positive definite φ on G with φ(0) = 1 there is a homomorphism χ: G → T such that χφ is continuous in the topology τ of |φ|². If G is infinite, there is such a φ without such a χ.

## 2. Proof of Theorem 2 and Corollary 4

One identity is used all the time: ∫ |zⁿ − φ(n)|² dμ = 1 − |φ(n)|². So |φ(n_i)| → 1 if and only if there are constants c_i ∈ T with c_i z^{n_i} → 1 in measure, and then c_i φ(n_i) → 1.

**(a) ⇒ (c).** Put X(t zⁿ) = t z₀⁻ⁿ. This is well defined: if t zⁿ = t′ z^{n′} μ-almost everywhere, then z^{n−n′} is the constant φ(n − n′), of modulus 1. As z₀ works, z₀^{n−n′} φ(n − n′) = 1 (use the ε–δ form). So t′/t = z₀^{n′−n}, that is, t z₀⁻ⁿ = t′ z₀^{−n′}. X is continuous at 1: if t_i z^{n_i} → 1 in measure, then |φ(n_i)| → 1 and t_i φ(n_i) → 1. As z₀^{n_i} φ(n_i) → 1, we get t_i z₀^{−n_i} → 1. A continuous homomorphism on a dense subgroup extends to the closure.

**(c) ⇒ (a).** Let X(z) = 1/z₀. If |φ(n_i)| → 1, put c_i = |φ(n_i)|/φ(n_i). Then c_i z^{n_i} → 1 in measure, so c_i z₀^{−n_i} = X(c_i z^{n_i}) → 1. So z₀^{n_i} φ(n_i) → 1.

**(a) ⇔ (b).** With a = 1/z₀, ∫ zⁿ dν = (φ(n) + aⁿ)/2. If |φ(n_i)| → 1, then the modulus of this mean tends to 1 if and only if φ(n_i) − a^{n_i} → 0, that is, z₀^{n_i} φ(n_i) → 1.

**(c) ⇔ (d).** Given X, the map g ↦ (X(g), g/X(g)) is an isomorphism of topological groups from G_μ to T × ker X. Given a splitting, take the projection to T. (The topology matters here. As a group without topology, T always splits off, because T is divisible.) ∎

**Corollary 4.** (i) Let |φ(n_i)| → 1 and c_i z^{n_i} → 1 in μ-measure. Then the same holds in ν-measure. So c_i z₀^{−n_i} → 1, because z₀ works for ν (as in (a) ⇒ (c)). Hence z₀^{n_i} φ(n_i) → 1. (ii) This is (i) for ν = δ_a. (iii) If |φ(n)| = 1 for some n ≠ 0, then zⁿ is constant μ-almost everywhere, and |φ(jn)| = 1 for all j. So here |φ(n)| < 1 for n ≠ 0, and the supremum over n ≠ 0 is below 1. So |φ(n)| → 1 only if n is 0 from some point on. (iv) By the Riemann–Lebesgue lemma, (iii) holds for the normalised absolutely continuous part. Use (i). (v) A character of the compact subgroup T of a locally compact abelian group extends to the whole group. Use (c). ∎

## 3. Proof of Theorem 1

We prove a little more, for later use. Let m ≥ 1 be an integer. **Claim.** Suppose that V_k ≤ C‖mE_k‖ for all k, and Σ ‖mE_k‖ = ∞. Then for no z₀ ∈ T does |φ(n)| → 1 imply (z₀ⁿ φ(n))ᵐ → 1. Theorem 1 is the case m = 1.

Suppose that some z₀ = e(−w) has this property. We look for a contradiction.

**Step 0. The phase.** For n ≥ 0 let r_j(n) ∈ [0, 1) be the fractional part of n/j!. As the digits are integers, e(nX) = e(Σ_j r_j ε_j). Let R(n) = Σ_j r_j(n) E_j be the mean of the last sum. Its variance is Σ_j r_j(n)² V_j. So, by |e(s) − e(t)| ≤ 2π|s − t| and the Cauchy–Schwarz inequality,

|φ(n) − e(R(n))| ≤ 2π (Σ_j r_j(n)² V_j)^{1/2}. (1)

If the variance is small, then |φ(n)| is close to 1, so (z₀ⁿ φ(n))ᵐ is close to 1, and so e(m(R(n) − nw)) is close to 1. This gives: for every η > 0 there is a ρ > 0 such that

Σ_j r_j(n)² V_j ≤ ρ² implies ‖m(nw − R(n))‖ ≤ η. (2)

**Step 1. The numbers u_k.** For k ≥ 1 let y_k ∈ (−1/2, 1/2] with y_k ≡ m w k! mod 1. For n = k! we have r_j = 0 for j ≤ k and r_j = k!/j! for j > k. So Σ_j r_j(k!) ≤ 2/k → 0, and with it the variance and R(k!) tend to 0. By (2), y_k → 0.

As k·y_{k−1} ≡ y_k mod 1, there is an integer b_k with k y_{k−1} = b_k + y_k, for k ≥ 2. Put

g_k = Σ_{j≥k} E_j k!/j!, u_k = k y_{k−1} − m g_k, v_k = b_k − mE_k.

As g_k = E_k + g_{k+1}/(k + 1), we get

u_k = v_k + u_{k+1}/(k + 1), and |v_k| ≥ ‖mE_k‖. (3)

Now let S be a finite set of integers k ≥ 3, let c_k be integers with 0 ≤ λ_k := c_k/k ≤ 1/4 for k ∈ S, and n = Σ_{k∈S} c_k (k − 1)! = Σ_{k∈S} λ_k k!. For k > j the number c_k (k − 1)! is a multiple of j!. So

r_j(n) = λ_j·[j ∈ S] + t_j, t_j = Σ_{k∈S, k<j} λ_k k!/j!. (4)

The right side is in [0, 1), because 1! + 2! + … + (j − 1)! ≤ 2 (j − 1)! gives t_j ≤ (2/j) max λ_k ≤ 1/6 for j ≥ 3. (For j = 2 it is 0.) Summing (4) with the weights E_j, we get R(n) = Σ_{k∈S} λ_k g_k. Also m n w ≡ Σ c_k y_{k−1} = Σ λ_k·k y_{k−1} mod 1. So

m(nw − R(n)) ≡ Σ_{k∈S} λ_k u_k mod 1. (5)

**Step 2. One block.** Take η = 1/10 and the ρ from (2). Let δ ∈ (0, 1/4] with hδ ≤ ρ. Take S = {k} and λ = c/k ≤ δ. Then Σ_j r_j(n) = λ Σ_{j≥k} k!/j! ≤ 2λ. As V_j ≤ h²/4, the variance is at most (h²/4)(2λ)² ≤ h²δ² ≤ ρ². So by (2) and (5), ‖λu_k‖ ≤ 1/10 for all λ = 0, 1/k, 2/k, …, ⌊δk⌋/k. From one λ to the next, λu_k changes by |u_k|/k ≤ |y_{k−1}| + m g_k/k. This tends to 0, since g_k ≤ 2h. So for large k the number λu_k cannot jump from [−1/10, 1/10] to another interval of numbers with ‖·‖ ≤ 1/10. It begins at 0. So there is a K₀ with

|λu_k| ≤ 1/10 for all k ≥ K₀ and all λ = c/k ≤ δ. (6)

Let λ_k = ⌊δk⌋/k. For k ≥ 2/δ it is in [δ/2, δ]. So |u_k| ≤ 1/(5δ) for large k.

**Step 3. Many blocks.** By (3), Σ |v_k| = ∞ and |v_k| ≤ |u_k| + |u_{k+1}|/(k + 1). So Σ |u_k| = ∞. Take K ≥ 4 so large that (6) and δ/2 ≤ λ_k ≤ δ hold for all k ≥ K. Let L be the smallest number with Σ_{K≤k≤L} |u_k| ≥ 2/δ. The last term is at most 1/(5δ), so this sum is less than 3/δ.

The u_k with one of the two signs have a sum of absolute values of at least 1/δ. For these k the sum of λ_k|u_k| is at least 1/2. Take these k one after the other. Each one adds at most 1/10, by (6). So at some moment the set S of the k taken so far has

2/5 ≤ |Σ_{k∈S} λ_k u_k| ≤ 1/2.

For the n of this set S, (5) gives ‖m(nw − R(n))‖ ≥ 2/5. This contradicts (2) if the variance is at most ρ². By (4) it is

Σ_j r_j² V_j ≤ 2 Σ_{j∈S} λ_j² V_j + 2 Σ_j t_j² V_j.

First sum: V_j ≤ C‖mE_j‖ ≤ C|v_j|, and Σ_{K≤j≤L} |v_j| ≤ Σ_{K≤j≤L} |u_j| + (1/K) Σ_{K<j≤L+1} |u_j| ≤ 4/δ for K ≥ 4. So the first part is at most 2δ²·C·4/δ = 8Cδ. Second sum: t_j = 0 for j ≤ K, and t_j ≤ 2δ/j for j > K. So the second part is at most 2·(h²/4)·4δ²·Σ_{j>K} 1/j² ≤ 2h²δ²/K ≤ h²δ². The total is at most 8Cδ + h²δ². We choose δ at the beginning so small that this is at most ρ². This is the contradiction. ∎

**Remark.** Nothing changes in the idea if k! is replaced by a₂a₃⋯a_k with integers a_k → ∞. We have written it only for k!.

## 4. Proof of Corollaries 1, 2 and 3

**Corollary 1.** Here E_k = 1/2, V_k = 1/4 and D_k = 1/2. So Theorem 1 applies with C = 1/2, and no z₀ works.

For the stronger statement fix z₀. Let Λ be the set of all limits c of sequences z₀^{n_i} φ(n_i) with |φ(n_i)| → 1. By Section 2, c ∈ Λ if and only if (z₀z)^{n_i} → c in μ-measure for some sequence n_i. So Λ is a closed subgroup of T. Suppose that −1 is not in Λ. Then Λ ≠ T, so Λ is finite, and its order m is odd. By compactness, |φ(n)| → 1 implies (z₀ⁿ φ(n))ᵐ → 1. But ‖mE_k‖ = ‖m/2‖ = 1/2 for all k. This contradicts the claim of Section 3.

For the function f: (1 + e(t))/2 = e(t/2) cos(πt). So φ(n) = ∏_{k≥2} (1 + e(n/k!))/2 = e(ns) f(n) with s = ½ Σ_{k≥2} 1/k! = (e − 2)/2, where e = 2.718…. So f(n) = E e(nY), where Y = X − s = Σ_{k≥2} ±1/(2·k!) with independent fair signs. A number z₀ works for f if and only if z₀e(−s) works for φ, and in the stronger statement z₀ is replaced in the same way. ∎

**Corollary 2.** Now E_k = (h − 1)/2 and V_k = (h² − 1)/12. If h is even, D_k = 1/2, and Theorem 1 applies.

Let h be odd, and Q(t) = (1/h) Σ_{|i|≤(h−1)/2} e(it). This is a real continuous function with period 1. We have Q(t) = 1 for integers t. For all other t, |Q(t)| < 1, because not all e(it) are equal. So Q(t) > −1 for all t, and by compactness Q ≥ −q for some q < 1. For the z₀ in the corollary, z₀ⁿ φ(n) = ∏_{k≥2} Q(n/k!). If |φ(n)| > q, then all factors have modulus above q, so all are positive. So z₀ⁿ φ(n) = |φ(n)|, and z₀ works. (For h = 3, Q(t) = (1 + 2 cos 2πt)/3 and q = 1/3.)

*φ(k!) → 1:* by (1), as in Step 1. *No absolutely continuous part:* z^{k!} → 1 in μ-measure, so the Fourier coefficients of the absolutely continuous part at k! tend to its mass. By the Riemann–Lebesgue lemma they tend to 0. *No atoms:* X is bounded, so it is enough to show that P(X = x) = 0 for every x. Fix the digits ε_k with k ≤ h. Then at most one sequence of the other digits gives X = x. For if two sequences first differ at k > h, the difference is at least 1/k! − (h − 1) Σ_{j>k} 1/j! ≥ (1/k!)(1 − (h − 1)/k) > 0 in absolute value. A single sequence has probability 0. ∎

**Corollary 3.** Let d_k = min(p_k, 1 − p_k). Then D_k = d_k and V_k = p_k(1 − p_k) ≤ d_k. If Σ d_k = ∞, Theorem 1 applies with C = 1, and no z₀ works. Then μ has no atom, by Corollary 4 (ii). If Σ d_k < ∞, let β_k be the more likely value of ε_k. All ε_k equal β_k with probability ∏ (1 − d_k) > 0 (every factor is at least 1/2, and Σ d_k < ∞). So μ has an atom, and some z₀ works. ∎

## 5. Proof of Theorem 3

The restrictions of continuous functions P → T are dense in L⁰(μ, T): a measurable function P → T is e(g) with a measurable real g, and g is a limit in measure of continuous functions. So in Theorem 2, G_μ = L⁰(μ, T). Suppose that X is as in (c). By continuity there is a d > 0 such that |X(f) − 1| < 1 for all f that are 1 outside a set of measure less than d. Let A be a Borel set with μ(A) < d. For t ∈ T let f_{A,t} be t on A and 1 elsewhere. Then t ↦ X(f_{A,t}) is a continuous homomorphism T → T, so it is t ↦ tʲ for some integer j. As |tʲ − 1| < 1 for all t, j = 0. So X(f_{A,t}) = 1 for all t. As μ has no atoms, P is a finite union of disjoint sets A₁, …, A_N of measure less than d. So X(t) = ∏ X(f_{A_i,t}) = 1 for every constant t. This contradicts X(t) = t. ∎

Such sets P without isolated points exist. They are called Kronecker sets, see W. Rudin, *Fourier Analysis on Groups* (1962), Section 5.2. They carry measures without atoms. This proof was found before the one in Section 3. The argument that X must be trivial on functions with small support is a standard one: it shows that L⁰(μ, T) has no continuous characters except the trivial one if μ has no atoms.

## 6. Proof of Theorem 4

By Theorem 4 and Remark 1 of the source, τ comes from a seminorm, and g → 0 in τ means |φ(g)| → 1. The function ψ = χφ is positive definite with ψ(0) = 1, so |ψ(g) − ψ(h)|² ≤ 2(1 − Re ψ(g − h)). So ψ is continuous everywhere if it is continuous at 0. Hence χφ is continuous in the topology τ of |φ|² if and only if |φ(g)| → 1 implies χ(g)φ(g) → 1. If this holds we say that χ *works* for φ.

**Finite groups.** H = {g : |φ(g)| = 1} is a subgroup, and φ is a homomorphism on H. (In the form φ(g) = ∫ g dμ, H is the set of g that are constant μ-almost everywhere.) Extend 1/φ from H to a homomorphism χ on G. As G is finite, |φ(g)| → 1 means that g is in H from some point on. So χ works.

**Subgroups.** Let H be a subgroup of G, and ψ positive definite on H with ψ(0) = 1. Put φ = ψ on H and φ = 0 outside. Then φ is positive definite on G. If χ works for φ, its restriction to H works for ψ. So it is enough to find one subgroup with a counterexample.

**Which subgroups.** An infinite abelian group G contains one of these:

1. ℤ, if G has an element of infinite order;
2. a direct sum of countably many groups ℤ/p with one prime p;
3. a direct sum of groups ℤ/p_k with infinitely many primes p₂ < p₃ < …;
4. the group ℤ[1/p]/ℤ of all fractions with a power of p in the denominator, modulo 1.

For if all orders are finite and neither 2 nor 3 occurs, then G has only finitely many elements of prime order. So some p-component is infinite, with finitely many elements of order p. Such a group contains a copy of ℤ[1/p]/ℤ. This is standard (L. Fuchs, *Infinite Abelian Groups*). Here is the reason. Each equation px = a has only finitely many solutions, so for each n there are only finitely many elements with pⁿx = 0. As the component is infinite, there are elements of every order pⁿ. Join x to px. This gives an infinite tree with finite branching, so it has an infinite path x₁, x₂, … with x₁ ≠ 0, px₁ = 0 and px_{i+1} = x_i. These elements generate the copy.

**Case 1** is Corollary 1.

**Case 2.** The infinite direct sum of countably many ℤ/p is isomorphic to the group H of all locally constant functions f from the Cantor set to the p-th roots of unity. Let μ be a probability measure without atoms on the Cantor set, and φ(f) = ∫ f dμ. Suppose that χ works. The values of χ are p-th roots of unity. So there is a d > 0 with χ(f) = 1 for all f that are 1 outside a set of measure less than d. Cut the Cantor set into finitely many open and closed sets of measure less than d. So every f ∈ H is a product of such functions, and χ = 1. But for the constant f = ζ ≠ 1 we have |φ(f)| = 1, so χ(f)φ(f) must be 1. It is ζ. Contradiction.

**Cases 3 and 4** follow from a lemma. Let ε_j be independent fair coins with values 0 and 1.

**Lemma.** Let H be an abelian group and r_j: H → ℝ/ℤ homomorphisms (j ≥ 2) such that for each g only finitely many r_j(g) are not 0. Let φ(g) = E e(Σ_j r_j(g) ε_j). Suppose that there are g_k ∈ H, integers a_k → ∞ and real numbers q_{kj} ≥ 0 (j ≠ k) with r_k(g_k) = 1/a_k, r_j(g_k) = q_{kj}/a_k for j ≠ k, θ_k := Σ_j q_{kj} → 0, and φ(a_k g_k) → 1. Then no χ works for φ.

*Proof.* φ is positive definite, since each g ↦ e(Σ r_j(g) ε_j) is a homomorphism. Suppose that χ works. We have φ(g_k) → 1, because Σ_j r_j(g_k) → 0. So χ(g_k) = e(−y_k) with y_k → 0. Also χ(a_k g_k) → 1, so a_k y_k = b_k + s_k with integers b_k and s_k → 0.

Let S be a finite set, λ_k = c_k/a_k with integers 0 ≤ c_k ≤ a_k/8 for k ∈ S, and g = Σ_{k∈S} c_k g_k. Then r_j(g) is, modulo 1, the number ρ_j = λ_j·[j ∈ S] + Σ_{k∈S} λ_k q_{kj}. By (1 + e(t))/2 = e(t/2) cos(πt),

χ(g)φ(g) = e(−Σ_{k∈S} λ_k u_k) ∏_j cos(πρ_j), with u_k = a_k y_k − (1 + θ_k)/2 = b_k − 1/2 + o(1). (7)

If all ρ_j ≤ 1/2, the product is at least 1 − 5 Σ_j ρ_j². As χ works, there is a ρ with 0 < ρ ≤ 1/2 such that Σ_j ρ_j² ≤ ρ² implies ‖Σ_{k∈S} λ_k u_k‖ ≤ 1/10. Further, Σ_j ρ_j² ≤ 2 Σ_{k∈S} λ_k² + 2 (Σ_{k∈S} λ_k θ_k)².

Take 0 < δ ≤ 1/8 with 9δ ≤ ρ². For S = {k} with k large and λ ≤ δ this sum is at most 3δ² ≤ ρ². So ‖λu_k‖ ≤ 1/10 for all λ = c/a_k ≤ δ. The steps |u_k|/a_k tend to 0, since y_k → 0 and a_k → ∞. As in Step 2 of Section 3, |λu_k| ≤ 1/10. Further, |u_k| ≥ 1/4 for large k. Infinitely many u_k have the same sign. Take large k of this kind, one after the other, with λ_k = ⌊δa_k⌋/a_k ∈ [δ/2, δ]. Each one adds between δ/8 and 1/10 to |Σ λ_k u_k|. So after at most 4/δ steps this sum is in [2/5, 1/2]. But Σ_j ρ_j² ≤ 2·(4/δ)·δ² + 2·(4 max θ_k)² = 8δ + 32 max θ_k², where the maximum is over k ∈ S. This is at most 9δ if all k ∈ S are large. Contradiction. (The ρ_j are below 1/2, since λ_j ≤ 1/8 and Σ λ_k θ_k is small.) ∎

*Case 3.* H = ⊕ ℤ/p_k, r_j(c) = c_j/p_j, g_k is the element with 1 at the place k and 0 elsewhere, a_k = p_k. Then θ_k = 0 and a_k g_k = 0.

*Case 4.* H = ℤ[1/p]/ℤ. Take integers 0 = n₁ < n₂ < … with n_k − n_{k−1} → ∞. Let r_j(g) = p^{n_{j−1}} g for j ≥ 2. For each g this is 0 for large j. Let g_k = p^{−n_k} and a_k = p^{n_k − n_{k−1}}. Then r_k(g_k) = 1/a_k, and r_j(g_k) = 0 for j > k. For j < k it is p^{n_{j−1} − n_k} = q_{kj}/a_k with q_{kj} = p^{n_{j−1} − n_{k−1}}. As n₁ < n₂ < …, θ_k ≤ 2p^{−(n_{k−1} − n_{k−2})} → 0 (for k = 2 there is no such j). At last, a_k g_k = g_{k−1}, and φ(g_{k−1}) → 1, because Σ_j r_j(g_{k−1}) = (1 + θ_{k−1})/a_{k−1} → 0. ∎

## 7. The consequence for the source

Theorem 3 of the source: if φ is positive definite on a locally compact abelian group with φ(0) = 1, and |φ| is continuous, then there is a character χ, perhaps not continuous, such that χφ is continuous. This is not touched here. The authors note that a positive answer to their question would extend this theorem. The reason: if |φ| is continuous on an abelian topological group, then by their Theorem 4 the topology τ of |φ|² is contained in the given one. So a function that is continuous in τ is continuous.

Such an extension to all abelian topological groups is false. Take G = ℤ with the topology τ of |f|², where f(n) = ∏_{k≥2} cos(πn/k!). By Theorem 4 of the source, this is a group topology, and |f|² is continuous in it. It is metrizable, and it is Hausdorff: if |f(n)| = 1, then all n/k! are integers, so n = 0. But χf is not continuous for any homomorphism χ: ℤ → T, by Corollary 1.
