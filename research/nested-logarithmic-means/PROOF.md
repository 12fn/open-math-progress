# The nested logarithmic mean is at least the logarithmic mean: the proof

This page belongs to [README.md](README.md). Section 1 has the theorem, Section 2 a complete proof, Section 3 the sharper chains, Section 4 the size of the gap. Sections 1 to 3 are also in [Lean 4](lean/README.md).

## 1. The theorem

Let a, b > 0 and 0 ≤ v ≤ 1. The definitions are those of Furuichi and Eghbali Amlashi:

L(a,b) = (a − b)/(ln a − ln b), and L(a,a) = a.

L_v(a,b) = [ (1−v)/v · (a − a^{1−v} b^v) + v/(1−v) · (a^{1−v} b^v − b) ] / (ln a − ln b) for a ≠ b and 0 < v < 1, with the limits L_0(a,b) = a, L_1(a,b) = b and L_v(a,a) = a.

**Theorem.** L(a,b) ≤ L(L_v(a,b), L_{1−v}(a,b)). There is equality if a = b or v is 0, 1/2 or 1, and in no other case.

## 2. Proof

**The cases of equality.** For a = b all means are a. For v = 0 and v = 1 the two inner means are a and b. For v = 1/2 both inner means are L(a,b).

**Symmetry.** L is symmetric, and L_v(b,a) = L_{1−v}(a,b). So nothing changes if a and b are exchanged, or v and 1 − v. We may take a > b and 0 < v < 1/2.

**New variables.** All means are homogeneous: a common factor of a and b can be taken out. We divide by √(ab), so that a = e^x and b = e^{−x} with x > 0. Let w = 1 − 2v. Then 0 < w < 1, a^{1−v} b^v = e^{wx} and (1−v)/v = (1+w)/(1−w). Let p = L_v(a,b), q = L_{1−v}(a,b) and

S = (1 + w²) sinh x − 2w sinh wx, D = 2w (cosh x − cosh wx).

Insert this in the definitions. Then

x(1 − w²) p = S + D, x(1 − w²) q = S − D. (1)

Indeed 2(S + D) = (1+w)²(e^x − e^{wx}) + (1−w)²(e^{wx} − e^{−x}), and 2(S − D) = (1−w)²(e^x − e^{−wx}) + (1+w)²(e^{−wx} − e^{−x}). All four differences are positive. So S + D > 0 and S − D > 0. Also D > 0, hence p > q.

**The claim in these variables.** By (1), L(p,q) = (p − q)/ln(p/q) = 2D / (x(1 − w²) ln((S+D)/(S−D))). And L(a,b) = sinh x / x. So L(a,b) < L(p,q) is the same as

Φ(x) := D/((1 − w²) sinh x) − ½ ln((S+D)/(S−D)) > 0.

For x → 0 we have S/x → 1 − w², D/x → 0 and sinh x / x → 1. So Φ(x) → 0. It remains to show Φ′(x) > 0 for x > 0.

**The derivative.** Write P = cosh x cosh wx − 1, R = sinh x sinh wx, H = sinh² x. With cosh² − sinh² = 1 one gets

D′ sinh x − D cosh x = 2w (P − wR), (2)

S D′ − D S′ = 2w [(1 + 3w²)P − w(3 + w²)R], (3)

S² − D² = (1 − w²)² H + 8w² P − 4w(1 + w²) R. (4)

The derivative of ½ ln((S+D)/(S−D)) is (S D′ − D S′)/(S² − D²). So

Φ′ = 2w N / ((1 − w²) H (S² − D²)), with N = (P − wR)(S² − D²) − (1 − w²) H [(1 + 3w²)P − w(3 + w²)R].

**N is a product:**

N = 2w K₁ K₂, K₁ = (1 + w²)R − 2wP, K₂ = (1 − w²)H − 2(P − wR). (5)

To see this, insert (4) in N. The part of (4) without H is −4w K₁. The terms of N with H have the factor (1 − w²)[(1 − w²)(P − wR) − (1 + 3w²)P + w(3 + w²)R] = (1 − w²)(−4w²P + 2w(1 + w²)R) = 2w(1 − w²) K₁. Together this is 2w K₁ [(1 − w²)H − 2(P − wR)].

**Both factors are positive.** At x = 0 the functions K₁, K₂ and k = cosh x sinh wx − w sinh x cosh wx are 0. Their derivatives are

K₁′ = (1 − w²) k, k′ = (1 − w²) sinh x sinh wx, K₂′ = 2(1 − w²) sinh x (cosh x − cosh wx). (6)

For x > 0, k′ > 0. So k > 0, so K₁′ > 0, so K₁ > 0. And K₂′ > 0, so K₂ > 0.

Hence N > 0 and Φ′ > 0. As Φ(x) → 0 for x → 0, Φ(x) > 0 for all x > 0. ∎

## 3. The sharper chains

Let A(p,q) = (p + q)/2, G(p,q) = √(pq) and A_v(a,b) = (1 − v)a + vb. Three known facts are used:

- L(p,q) ≤ A(p,q).
- L_v(a,b) ≤ A_v(a,b). This is in (8) of the paper.
- L(p,q) increases with p and with q, because L(p,q) = ∫₀¹ p^t q^{1−t} dt.

With the theorem they give

L(a,b) ≤ L(L_v, L_{1−v}) ≤ A(L_v, L_{1−v}), L(a,b) ≤ L(L_v, L_{1−v}) ≤ L(A_v, A_{1−v}).

These are the first inequalities of (24) and (25) in the paper, with one more term between the two sides. The paper also has G(L_v, L_{1−v}) ≤ L(a,b), in (29). So L(a,b) always lies between the geometric and the logarithmic mean of L_v and L_{1−v}.

**What L_v means.** For 0 < v < 1

L_v(a,b) = (1−v)/v ∫_{1−v}^1 a^t b^{1−t} dt + v/(1−v) ∫_0^{1−v} a^t b^{1−t} dt.

The first interval has length v, the second 1 − v. So L_v is (1 − v) times the average of the curve a^t b^{1−t} over the part t > 1 − v, plus v times its average over the part t < 1 − v.

## 4. The size of the gap

Fix w and let x → 0. From (6), k ≈ (1−w²) w x³/3, so K₁ ≈ (1−w²)² w x⁴/12, and K₂ ≈ (1−w²)² x⁴/4. With H ≈ x² and S² − D² ≈ (1−w²)² x²,

Φ′ = 4w² K₁K₂/((1−w²) H (S² − D²)) ≈ w³(1−w²) x⁴/12, so Φ ≈ w³(1−w²) x⁵/60.

The relative gap L(p,q)/L(a,b) − 1 is Φ divided by ½ ln((S+D)/(S−D)) ≈ wx. With x = ½ ln(a/b) this gives

L(L_v, L_{1−v})/L(a,b) − 1 ≈ w²(1 − w²) (ln(a/b))⁴/960 for a/b → 1.

The gap is of fourth order. This is why the two sides are so close in numerical tests. This section is not in Lean.
