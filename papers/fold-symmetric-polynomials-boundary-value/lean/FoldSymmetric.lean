import Mathlib

/-!
# The boundary value of the fold symmetric polynomials of Dmitrishin, Gray, Stokolos and Tarasenko

For integers `T, N ≥ 1` put `M = T N + 2` and
`F(z) = z + ∑_{j=2}^N a_j z^(T(j-1)+1)`, where
`a_j = U'_{T(N-j+1)}(cos(π/M)) / U'_{TN}(cos(π/M)) * ∏_{k=1}^{j-1} sin(π(2+T(k-1))/M) / sin(π T k/M)`
and `U_n` are the Chebyshev polynomials of the second kind (arXiv 2208.02054, Section 4, Problem 1).

The file proves, for all `T ≥ 1`:
* the value `F(e^{iπ/T})` as a finite product of sines;
* `|F(e^{iπ/T})| → 4^(-1/T)` as `N → ∞`;
* `|F(e^{iπ/T})| > 4^(-1/T)`, bounds with a relative error `O(1/N²)` uniform in `T`, and the next term.

It does not prove that `F` is univalent or extremal (Conjectures 1 and 2 of arXiv 2208.02054).

First the definitions, then the statements (`namespace Statements`), then the proofs.
The theorems are at the end of the file.
-/

open Finset Real Polynomial Filter Topology

namespace FoldSymmetric

/-! ## Definitions -/

/-- The coefficient `a_j` of `z^(T(j-1)+1)`, `1 ≤ j ≤ N`. -/
noncomputable def tSymmExtCoeff (T N j : ℕ) : ℝ :=
  (derivative (Chebyshev.U ℝ ((T * (N + 1 - j) : ℕ) : ℤ))).eval (Real.cos (π / (T * N + 2)))
    / (derivative (Chebyshev.U ℝ ((T * N : ℕ) : ℤ))).eval (Real.cos (π / (T * N + 2)))
    * ∏ k ∈ Icc 1 (j - 1),
        Real.sin (π * (2 + T * ((k:ℝ) - 1)) / (T * N + 2)) / Real.sin (π * T * k / (T * N + 2))

/-- The polynomial `F(z) = z + ∑_{j=2}^N a_j z^(T(j-1)+1)`. -/
noncomputable def tSymmExtPolynomial (T N : ℕ) : ℝ[X] :=
  X + ∑ j ∈ Icc 2 N, C (tSymmExtCoeff T N j) * X ^ (T * (j - 1) + 1)

/-- `|P(e^{iπ/T})|` -/
noncomputable def tSymmEvalAtRoot (T : ℕ) (P : ℝ[X]) : ℝ :=
  ‖aeval (Complex.exp (π / T * Complex.I)) P‖

/-- The closed product `S_N`.
`N` odd: the product of `4 sin²(π T l / (2M))` over odd `l ≤ N - 2`.
`N` even: `2T/M` times the product of `4 sin²(π T r / M)` over `1 ≤ r ≤ N/2 - 1`. -/
noncomputable def sineProduct (T N : ℕ) : ℝ :=
  if Odd N then ∏ l ∈ (Icc 1 (N - 2)).filter Odd, 4 * Real.sin (π * T * l / (2 * (T * N + 2))) ^ 2
  else 2 * T / (T * N + 2) * ∏ r ∈ Icc 1 (N / 2 - 1), 4 * Real.sin (π * T * r / (T * N + 2)) ^ 2

/-! ## Statements -/

namespace Statements

/-- **Closed form.** `F(e^{iπ/T}) = e^{iπ/T} S_N`. -/
def BoundaryValue : Prop := ∀ T N : ℕ, 1 ≤ T → 1 ≤ N →
  aeval (Complex.exp (π / T * Complex.I)) (tSymmExtPolynomial T N)
    = Complex.exp (π / T * Complex.I) * (sineProduct T N : ℂ)

/-- `|F(e^{iπ/T})| = S_N > 0`. -/
def BoundaryNorm : Prop := ∀ T N : ℕ, 1 ≤ T → 1 ≤ N →
  tSymmEvalAtRoot T (tSymmExtPolynomial T N) = sineProduct T N ∧ 0 < sineProduct T N

/-- **The limit.** `|F(e^{iπ/T})| → 4^(-1/T)` as `N → ∞`, for every `T ≥ 1`. -/
def Limit : Prop := ∀ T : ℕ, 1 ≤ T →
  Tendsto (fun N => tSymmEvalAtRoot T (tSymmExtPolynomial T N)) atTop (𝓝 ((4:ℝ) ^ (-(1:ℝ) / T)))

/-- The limit is approached from above. -/
def AboveLimit : Prop := ∀ T N : ℕ, 1 ≤ T → 1 ≤ N →
  (4:ℝ) ^ (-(1:ℝ) / T) < tSymmEvalAtRoot T (tSymmExtPolynomial T N)

/-- For `T = 1, 2` the value is exactly `4^(-1/T) sec²(π/M)`. -/
def ExactSmallT : Prop := ∀ T N : ℕ, 1 ≤ T → T ≤ 2 → 1 ≤ N →
  tSymmEvalAtRoot T (tSymmExtPolynomial T N)
    = (4:ℝ) ^ (-(1:ℝ) / T) / Real.cos (π / (T * N + 2)) ^ 2

/-- Lower bound `4^(-1/T) sec²(π/M)`, for `N ≥ 3` and all `T`. -/
def LowerBound : Prop := ∀ T N : ℕ, 1 ≤ T → 3 ≤ N →
  (4:ℝ) ^ (-(1:ℝ) / T) / Real.cos (π / (T * N + 2)) ^ 2 ≤ tSymmEvalAtRoot T (tSymmExtPolynomial T N)

/-- Upper bound, uniform in `T`. -/
def UpperBound : Prop := ∀ T N : ℕ, 1 ≤ T → 1 ≤ N →
  tSymmEvalAtRoot T (tSymmExtPolynomial T N)
    ≤ (4:ℝ) ^ (-(1:ℝ) / T) / Real.cos (π / (T * N + 2)) ^ 2 * Real.exp (4 / N ^ 2)

/-- **The next term.** `|F(e^{iπ/T})| = 4^(-1/T) (1 + π²(T+1)(T+2)/(6T M²) + o(M⁻²))`. -/
def NextTerm : Prop := ∀ T : ℕ, 1 ≤ T →
  Tendsto (fun N : ℕ => ((T:ℝ) * N + 2) ^ 2
      * ((4:ℝ) ^ ((1:ℝ) / T) * tSymmEvalAtRoot T (tSymmExtPolynomial T N) - 1)) atTop
    (𝓝 (π ^ 2 * (T + 1) * (T + 2) / (6 * T)))

end Statements

/-! ## Proofs

`θ = π/M`, `α = Tθ`, `Q α N s` is the sine binomial coefficient `P_s` of the paper. -/

/-- sine binomial -/
noncomputable def Q (α : ℝ) (N s : ℕ) : ℝ :=
  ∏ k ∈ range s, Real.sin (((N:ℝ) - k) * α) / Real.sin (((k:ℝ) + 1) * α)

lemma Q_zero (α : ℝ) (N : ℕ) : Q α N 0 = 1 := by simp [Q]

lemma Q_succ (α : ℝ) (N s : ℕ) :
    Q α N (s+1) = Q α N s * (Real.sin (((N:ℝ) - s) * α) / Real.sin (((s:ℝ) + 1) * α)) :=
  prod_range_succ _ _

lemma Q_top (α : ℝ) (N : ℕ) : Q α N (N+1) = 0 := by simp [Q_succ]

/-- `[N+1 choose s+1] sin((s+1)α) = [N choose s] sin((N+1)α)`. -/
lemma Q_succ_succ (α : ℝ) (N s : ℕ) :
    Q α (N+1) (s+1) = Q α N s * (Real.sin (((N:ℝ) + 1) * α) / Real.sin (((s:ℝ) + 1) * α)) := by
  simp only [Q, prod_div_distrib]
  rw [prod_range_succ', prod_range_succ (fun k : ℕ => Real.sin (((k:ℝ) + 1) * α))]
  have : ∏ k ∈ range s, Real.sin ((((N + 1 : ℕ):ℝ) - ((k + 1 : ℕ):ℝ)) * α)
      = ∏ k ∈ range s, Real.sin (((N:ℝ) - k) * α) :=
    prod_congr rfl fun k _ => by push_cast; congr 1; ring
  rw [this]
  push_cast
  rw [sub_zero, mul_div_mul_comm]

lemma sin_add_exp (a b : ℝ) :
    (Real.sin (a + b) : ℂ) = Complex.exp (a * Complex.I) * Real.sin b
      + Complex.exp (-(b * Complex.I)) * Real.sin a := by
  rw [← neg_mul, ← Complex.ofReal_neg, Complex.exp_mul_I, Complex.exp_mul_I, Real.sin_add]
  push_cast
  rw [Complex.cos_neg, Complex.sin_neg]
  ring

lemma Q_rec (α : ℝ) (N s : ℕ) (hs : Real.sin (((s:ℝ) + 1) * α) ≠ 0) :
    (Q α (N+1) (s+1) : ℂ) = Complex.exp (α * Complex.I) ^ (s+1) * Q α N (s+1)
      + Complex.exp (-(((N:ℝ) - s) * α * Complex.I)) * Q α N s := by
  have h := sin_add_exp (((s:ℝ) + 1) * α) (((N:ℝ) - s) * α)
  rw [show ((s:ℝ) + 1) * α + ((N:ℝ) - s) * α = ((N:ℝ) + 1) * α by ring] at h
  have hs' : (Real.sin (((s:ℝ) + 1) * α) : ℂ) ≠ 0 := by exact_mod_cast hs
  rw [Q_succ_succ, Q_succ, ← Complex.exp_nat_mul]
  rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_div, h]
  field_simp
  push_cast
  ring_nf

/-- the finite q-binomial theorem for sines -/
lemma qbinom (α : ℝ) (N : ℕ) (h : ∀ k : ℕ, k < N → Real.sin (((k:ℝ) + 1) * α) ≠ 0) (w : ℂ) :
    ∑ s ∈ range (N+1), (Q α N s : ℂ) * w ^ s
      = ∏ m ∈ range N, (1 + w * Complex.exp (((N:ℝ) - 1 - 2 * m) * α * Complex.I)) := by
  induction N generalizing w with
  | zero => simp [Q_zero]
  | succ N ih =>
    have ih' := ih (fun k hk => h k (by omega)) (w * Complex.exp (α * Complex.I))
    rw [prod_range_succ]
    have e1 : ∀ m : ℕ, 1 + w * Complex.exp ((((N+1:ℕ):ℝ) - 1 - 2 * m) * α * Complex.I)
        = 1 + w * Complex.exp (α * Complex.I) * Complex.exp (((N:ℝ) - 1 - 2 * m) * α * Complex.I) := by
      intro m
      rw [mul_assoc w, ← Complex.exp_add]
      congr 3; push_cast; ring
    rw [prod_congr rfl (fun m _ => e1 m), ← ih']
    rw [sum_range_succ', Q_zero]
    have e2 : ∀ s ∈ range (N+1), (Q α (N+1) (s+1) : ℂ) * w ^ (s+1)
        = (Q α N (s+1) : ℂ) * (w * Complex.exp (α * Complex.I)) ^ (s+1)
          + (Q α N s : ℂ) * (w * Complex.exp (α * Complex.I)) ^ s
            * (w * Complex.exp ((((N+1:ℕ):ℝ) - 1 - 2 * N) * α * Complex.I)) := by
      intro s hs
      rw [Q_rec α N s (h s (by simpa using hs))]
      have : Complex.exp (-(((N:ℝ) - s) * α * Complex.I))
          = Complex.exp (α * Complex.I) ^ s
            * Complex.exp ((((N+1:ℕ):ℝ) - 1 - 2 * N) * α * Complex.I) := by
        rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
      rw [this]; ring
    rw [sum_congr rfl e2, sum_add_distrib, ← sum_mul]
    have e3 := sum_range_succ' (fun s => (Q α N s : ℂ) * (w * Complex.exp (α * Complex.I)) ^ s) (N+1)
    rw [sum_range_succ, Q_top, Q_zero] at e3
    simp only [Complex.ofReal_zero, zero_mul, add_zero, pow_zero, mul_one, Complex.ofReal_one] at e3 ⊢
    rw [e3]; ring

lemma pair_factor (x : ℝ) :
    (1 - Complex.exp ((2 * x : ℝ) * Complex.I)) * (1 - Complex.exp (-(2 * x : ℝ) * Complex.I))
      = ((4 * Real.sin x ^ 2 : ℝ) : ℂ) := by
  have h : Complex.exp ((2 * x : ℝ) * Complex.I) * Complex.exp (-(2 * x : ℝ) * Complex.I) = 1 := by
    rw [← Complex.exp_add]; simp
  have h2 : Complex.exp ((2 * x : ℝ) * Complex.I) + Complex.exp (-(2 * x : ℝ) * Complex.I)
      = ((2 * Real.cos (2 * x) : ℝ) : ℂ) := by
    push_cast; rw [Complex.two_cos]
  rw [show (4 * Real.sin x ^ 2 : ℝ) = 2 - 2 * Real.cos (2 * x) by
    rw [Real.cos_two_mul, Real.cos_sq']; ring, Complex.ofReal_sub, ← h2]
  push_cast at h ⊢
  linear_combination h

lemma prod_odd (α : ℝ) (K : ℕ) :
    ∏ m ∈ range (2*K), (1 - Complex.exp ((2 * (K:ℝ) - 1 - 2 * m) * α * Complex.I))
      = ((∏ j ∈ range K, 4 * Real.sin ((2 * (j:ℝ) + 1) * α / 2) ^ 2 : ℝ) : ℂ) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show 2 * (K+1) = 2 * K + 1 + 1 by ring, prod_range_succ, prod_range_succ', prod_range_succ,
      Complex.ofReal_mul, ← ih, ← pair_factor, mul_assoc]
    congr 1
    · refine prod_congr rfl fun m _ => ?_
      congr 2; push_cast; ring
    · congr 3 <;> · push_cast; ring

/-- the pairs `±2r` and the middle factor -/
lemma prod_even (α : ℝ) (K : ℕ) (w : ℂ) :
    ∏ m ∈ range (2*K+1), (1 + w * Complex.exp ((2 * (K:ℝ) - 2 * m) * α * Complex.I))
      = (1 + w) * ∏ r ∈ range K, ((1 + w * Complex.exp ((2 * (((r:ℝ) + 1) * α) : ℝ) * Complex.I))
          * (1 + w * Complex.exp (-(2 * (((r:ℝ) + 1) * α) : ℝ) * Complex.I))) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show 2 * (K+1) + 1 = 2 * K + 1 + 1 + 1 by ring, prod_range_succ, prod_range_succ',
      prod_range_succ (fun r : ℕ => _ * _), ← mul_assoc, ← ih, mul_assoc]
    congr 1
    · refine prod_congr rfl fun m _ => ?_
      congr 3; push_cast; ring
    · congr 4 <;> · push_cast; ring

/-- explicit form of `U'` -/
lemma U_deriv (k : ℕ) (t : ℝ) :
    Real.sin t ^ 3 * (derivative (Chebyshev.U ℝ (k:ℤ))).eval (Real.cos t)
      = Real.cos t * Real.sin (((k:ℝ) + 1) * t) - ((k:ℝ) + 1) * Real.sin t * Real.cos (((k:ℝ) + 1) * t) := by
  have h1 : HasDerivAt (fun t => (Chebyshev.U ℝ (k:ℤ)).eval (Real.cos t) * Real.sin t)
      ((derivative (Chebyshev.U ℝ (k:ℤ))).eval (Real.cos t) * (-Real.sin t) * Real.sin t
        + (Chebyshev.U ℝ (k:ℤ)).eval (Real.cos t) * Real.cos t) t :=
    (((Chebyshev.U ℝ (k:ℤ)).hasDerivAt (Real.cos t)).comp t (Real.hasDerivAt_cos t)).mul
      (Real.hasDerivAt_sin t)
  have h2 : HasDerivAt (fun t => Real.sin (((k:ℝ) + 1) * t))
      (Real.cos (((k:ℝ) + 1) * t) * (((k:ℝ) + 1) * 1)) t :=
    ((hasDerivAt_id t).const_mul ((k:ℝ) + 1)).sin
  have h3 : (fun t => (Chebyshev.U ℝ (k:ℤ)).eval (Real.cos t) * Real.sin t)
      = fun t => Real.sin (((k:ℝ) + 1) * t) := by
    funext t; simpa only [Int.cast_natCast] using Chebyshev.U_real_cos t (k:ℤ)
  rw [h3] at h1
  have h4 := h1.unique h2
  have h5 : (Chebyshev.U ℝ (k:ℤ)).eval (Real.cos t) * Real.sin t = Real.sin (((k:ℝ) + 1) * t) :=
    congrFun h3 t
  linear_combination (-Real.sin t) * h4 + Real.cos t * h5

/-- `[N choose s] = [N]! / ([s]! [N-s]!)` -/
lemma Q_fact (α : ℝ) (N : ℕ) (h : ∀ k : ℕ, k < N → Real.sin (((k:ℝ) + 1) * α) ≠ 0) (s : ℕ) (hs : s ≤ N) :
    Q α N s * ((∏ k ∈ range s, Real.sin (((k:ℝ) + 1) * α)) * ∏ k ∈ range (N-s), Real.sin (((k:ℝ) + 1) * α))
      = ∏ k ∈ range N, Real.sin (((k:ℝ) + 1) * α) := by
  induction s with
  | zero => simp [Q_zero]
  | succ s ih =>
    have ih := ih (by omega)
    rw [← ih, Q_succ, prod_range_succ, show N - s = (N - (s+1)) + 1 by omega, prod_range_succ]
    have hs' := h s (by omega)
    have : (((N - (s+1) : ℕ):ℝ) + 1) = (N:ℝ) - s := by
      rw [Nat.cast_sub hs]; push_cast; ring
    rw [this]
    generalize Real.sin (((s:ℝ) + 1) * α) = x at *
    field_simp

lemma Q_symm (α : ℝ) (N : ℕ) (h : ∀ k : ℕ, k < N → Real.sin (((k:ℝ) + 1) * α) ≠ 0) (s : ℕ) (hs : s ≤ N) :
    Q α N (N - s) = Q α N s := by
  have h1 := Q_fact α N h s hs
  have h2 := Q_fact α N h (N-s) (by omega)
  rw [show N - (N - s) = s by omega, mul_comm (∏ k ∈ range (N-s), _), ← h1] at h2
  refine mul_right_cancel₀ (mul_ne_zero ?_ ?_) h2
  · exact prod_ne_zero_iff.2 fun k hk => h k (by simp at hk; omega)
  · exact prod_ne_zero_iff.2 fun k hk => h k (by simp at hk; omega)

/-! ### the alternating sum -/

lemma alt_eq (α θ : ℝ) (N : ℕ) (h : ∀ k : ℕ, k < N → Real.sin (((k:ℝ) + 1) * α) ≠ 0) (w : ℂ) :
    ∑ s ∈ range (N+1), (Q α N s : ℂ) * Complex.exp (((θ + s * α : ℝ):ℂ) * Complex.I) * w ^ s
      = Complex.exp (θ * Complex.I)
        * ∏ m ∈ range N, (1 + w * Complex.exp (((N:ℝ) - 2 * m) * α * Complex.I)) := by
  have := qbinom α N h (w * Complex.exp (α * Complex.I))
  have e : ∀ m : ℕ, 1 + w * Complex.exp (((N:ℝ) - 2 * m) * α * Complex.I)
      = 1 + w * Complex.exp (α * Complex.I) * Complex.exp (((N:ℝ) - 1 - 2 * m) * α * Complex.I) := by
    intro m; rw [mul_assoc w, ← Complex.exp_add]; congr 3; ring
  rw [prod_congr rfl fun m _ => e m, ← this, mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [mul_pow, ← Complex.exp_nat_mul, show ((θ + s * α : ℝ):ℂ) * Complex.I
    = θ * Complex.I + s * (α * Complex.I) by push_cast; ring, Complex.exp_add]
  ring

lemma first_factor (α θ : ℝ) (N : ℕ) (hN : N * α = π - 2 * θ) :
    Complex.exp (θ * Complex.I) * (1 - Complex.exp ((N:ℝ) * α * Complex.I))
      = ((2 * Real.cos θ : ℝ) : ℂ) := by
  have h1 : ((N:ℝ):ℂ) * α = π - 2 * θ := by exact_mod_cast hN
  rw [h1, mul_sub, mul_one, ← Complex.exp_add,
    show (θ:ℂ) * Complex.I + (π - 2 * θ) * Complex.I = π * Complex.I + (-θ * Complex.I) by ring,
    Complex.exp_add, Complex.exp_pi_mul_I]
  push_cast; rw [Complex.two_cos]; ring

lemma alt_re_im (α θ : ℝ) (N : ℕ) :
    ∑ s ∈ range (N+1), (Q α N s : ℂ) * Complex.exp (((θ + s * α : ℝ):ℂ) * Complex.I) * (-1) ^ s
      = ((∑ s ∈ range (N+1), (-1)^s * Q α N s * Real.cos (θ + s * α) : ℝ) : ℂ)
        + ((∑ s ∈ range (N+1), (-1)^s * Q α N s * Real.sin (θ + s * α) : ℝ) : ℂ) * Complex.I := by
  rw [Complex.ofReal_sum, Complex.ofReal_sum, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast; ring

/-- `V_s`, the numerator of the quotient of derivatives -/
noncomputable def V (α θ m : ℝ) (T s : ℕ) : ℝ :=
  Real.cos θ * Real.sin (θ + s * α) + (m - 1 - T * s) * Real.sin θ * Real.cos (θ + s * α)

lemma altV (α θ m : ℝ) (T N : ℕ) :
    ∑ s ∈ range (N+1), (-1)^s * Q α N s * V α θ m T s
      = Real.cos θ * ∑ s ∈ range (N+1), (-1)^s * Q α N s * Real.sin (θ + s * α)
        + Real.sin θ * ((m - 1) * ∑ s ∈ range (N+1), (-1)^s * Q α N s * Real.cos (θ + s * α)
          - T * ∑ s ∈ range (N+1), (-1)^s * s * Q α N s * Real.cos (θ + s * α)) := by
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib, V]
  exact sum_congr rfl fun s _ => by ring

lemma main_odd (α θ : ℝ) (T K : ℕ) (hN : ((2*K+1 : ℕ):ℝ) * α = π - 2 * θ)
    (h : ∀ k : ℕ, k < 2*K+1 → Real.sin (((k:ℝ) + 1) * α) ≠ 0) :
    ∑ s ∈ range (2*K+1+1), (-1)^s * Q α (2*K+1) s * V α θ (T * (2*K+1 : ℕ) + 2) T s
      = (T * (2*K+1 : ℕ) + 2) * Real.sin θ * Real.cos θ
        * ∏ j ∈ range K, 4 * Real.sin ((2 * (j:ℝ) + 1) * α / 2) ^ 2 := by
  have h1 := alt_eq α θ (2*K+1) h (-1)
  rw [alt_re_im, prod_range_succ', mul_comm (∏ k ∈ range (2*K), _), ← mul_assoc] at h1
  have e1 : (1 + -1 * Complex.exp ((((2*K+1:ℕ):ℝ) - 2 * ((0:ℕ):ℂ)) * α * Complex.I))
      = 1 - Complex.exp (((2*K+1:ℕ):ℝ) * α * Complex.I) := by push_cast; ring_nf
  have e2 : ∏ m ∈ range (2*K), (1 + -1 * Complex.exp ((((2*K+1:ℕ):ℝ) - 2 * ((m+1:ℕ):ℂ)) * α * Complex.I))
      = ((∏ j ∈ range K, 4 * Real.sin ((2 * (j:ℝ) + 1) * α / 2) ^ 2 : ℝ) : ℂ) := by
    rw [← prod_odd]
    refine prod_congr rfl fun m _ => ?_
    rw [neg_one_mul, ← sub_eq_add_neg]; congr 2; push_cast; ring
  rw [e1, e2, first_factor α θ _ hN, ← Complex.ofReal_mul] at h1
  have hA := congrArg Complex.re h1
  have hB := congrArg Complex.im h1
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, zero_add, add_zero] at hA hB
  have hD : ∑ s ∈ range (2*K+1+1), (-1)^s * (s:ℝ) * Q α (2*K+1) s * Real.cos (θ + s * α)
      = (2*K+1:ℕ) * ∑ s ∈ range (2*K+1+1), (-1)^s * Q α (2*K+1) s * Real.cos (θ + s * α)
        - ∑ s ∈ range (2*K+1+1), (-1)^s * (s:ℝ) * Q α (2*K+1) s * Real.cos (θ + s * α) := by
    conv_lhs => rw [← sum_range_reflect]
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun s hs => ?_
    have hs : s ≤ 2*K+1 := by simp at hs; omega
    rw [show 2*K+1+1-1-s = 2*K+1-s by omega, Q_symm α _ h s hs, Nat.cast_sub hs,
      show θ + (((2*K+1:ℕ):ℝ) - s) * α = π - (θ + s * α) by linear_combination hN,
      Real.cos_pi_sub]
    have : (-1:ℝ)^(2*K+1-s) = -(-1)^s := by
      have h2 : (-1:ℝ)^(2*K+1-s) * (-1)^s = -1 := by
        rw [← pow_add, Nat.sub_add_cancel hs, pow_succ, pow_mul]; norm_num
      have h3 : (-1:ℝ)^s * (-1)^s = 1 := by rw [← mul_pow]; norm_num
      linear_combination (-1:ℝ)^s * h2 - (-1:ℝ)^(2*K+1-s) * h3
    rw [this]; ring
  rw [altV, hB, hA]
  rw [hA] at hD
  linear_combination (-(T:ℝ) / 2 * Real.sin θ) * hD

lemma main_even (α θ : ℝ) (T K : ℕ) (hN : ((2*K+2 : ℕ):ℝ) * α = π - 2 * θ)
    (h : ∀ k : ℕ, k < 2*K+2 → Real.sin (((k:ℝ) + 1) * α) ≠ 0) :
    ∑ s ∈ range (2*K+2+1), (-1)^s * Q α (2*K+2) s * V α θ (T * (2*K+2 : ℕ) + 2) T s
      = 2 * T * Real.sin θ * Real.cos θ
        * ∏ r ∈ range K, 4 * Real.sin (((r:ℝ) + 1) * α) ^ 2 := by
  set B : ℂ → ℂ := fun w => (1 + w * Complex.exp (((2*K+2:ℕ):ℝ) * α * Complex.I)) *
    ∏ r ∈ range K, ((1 + w * Complex.exp ((2 * (((r:ℝ) + 1) * α) : ℝ) * Complex.I))
          * (1 + w * Complex.exp (-(2 * (((r:ℝ) + 1) * α) : ℝ) * Complex.I))) with hBdef
  have h1 : ∀ w : ℂ, ∑ s ∈ range (2*K+2+1),
      (Q α (2*K+2) s : ℂ) * Complex.exp (((θ + s * α : ℝ):ℂ) * Complex.I) * w ^ s
      = (1 + w) * (Complex.exp (θ * Complex.I) * B w) := by
    intro w
    rw [alt_eq α θ (2*K+2) h w, show range (2*K+2) = range (2*K+1+1) from rfl, prod_range_succ']
    have e2 : ∏ m ∈ range (2*K+1), (1 + w * Complex.exp ((((2*K+2:ℕ):ℝ) - 2 * ((m+1:ℕ):ℂ)) * α * Complex.I))
        = ∏ m ∈ range (2*K+1), (1 + w * Complex.exp ((2 * (K:ℝ) - 2 * m) * α * Complex.I)) := by
      refine prod_congr rfl fun m _ => ?_
      congr 3; push_cast; ring
    rw [e2, prod_even]
    simp only [hBdef, Nat.cast_zero, mul_zero, sub_zero]
    ring
  have hB : B (-1) = (1 - Complex.exp (((2*K+2:ℕ):ℝ) * α * Complex.I))
      * ((∏ r ∈ range K, 4 * Real.sin (((r:ℝ) + 1) * α) ^ 2 : ℝ) : ℂ) := by
    rw [hBdef, Complex.ofReal_prod]
    simp only [← pair_factor, neg_one_mul, ← sub_eq_add_neg]
  have hdB : DifferentiableAt ℂ B (-1) := by
    simp only [hBdef]; fun_prop
  have hz := h1 (-1)
  rw [alt_re_im] at hz
  have hA := congrArg Complex.re hz
  have hI := congrArg Complex.im hz
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, zero_add, add_zero, zero_mul,
    add_neg_cancel, Complex.zero_re, Complex.zero_im] at hA hI
  -- the derivative at -1
  have d1 : HasDerivAt (fun w : ℂ => ∑ s ∈ range (2*K+2+1),
      (Q α (2*K+2) s : ℂ) * Complex.exp (((θ + s * α : ℝ):ℂ) * Complex.I) * w ^ s)
      (∑ s ∈ range (2*K+2+1),
      (Q α (2*K+2) s : ℂ) * Complex.exp (((θ + s * α : ℝ):ℂ) * Complex.I) * (s * (-1) ^ (s-1))) (-1) :=
    HasDerivAt.fun_sum fun s _ => (hasDerivAt_pow s (-1:ℂ)).const_mul _
  have d2 : HasDerivAt (fun w : ℂ => (1 + w) * (Complex.exp (θ * Complex.I) * B w))
      (1 * (Complex.exp (θ * Complex.I) * B (-1)) + (1 + -1) * (Complex.exp (θ * Complex.I) * deriv B (-1))) (-1) :=
    ((hasDerivAt_id (-1:ℂ)).const_add 1).mul (hdB.hasDerivAt.const_mul _)
  rw [funext h1] at d1
  have hd := d1.unique d2
  rw [hB, ← mul_assoc (Complex.exp _), first_factor α θ _ hN, add_neg_cancel, zero_mul, add_zero, one_mul,
    ← Complex.ofReal_mul] at hd
  have hD := congrArg Complex.re hd
  rw [Complex.re_sum, Complex.ofReal_re] at hD
  have hD' : ∑ s ∈ range (2*K+2+1), (-1)^s * (s:ℝ) * Q α (2*K+2) s * Real.cos (θ + s * α)
      = -(2 * Real.cos θ * ∏ r ∈ range K, 4 * Real.sin (((r:ℝ) + 1) * α) ^ 2) := by
    rw [← hD, ← sum_neg_distrib]
    refine sum_congr rfl fun s _ => ?_
    rcases s with _ | s
    · simp
    · rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        show (((s+1:ℕ):ℂ) * (-1)^(s+1-1)) = (((s+1:ℕ):ℝ) * (-1)^s : ℝ) by push_cast; simp,
        Complex.re_mul_ofReal, Complex.re_ofReal_mul]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
  rw [altV, hI, hA, hD']
  ring

/-! ### the boundary value -/

section angles
variable (T N : ℕ)

/-- `θ = π / M` -/
noncomputable def th : ℝ := π / (T * N + 2)

lemma M_pos : (0:ℝ) < T * N + 2 := by positivity

lemma M_th : ((T:ℝ) * N + 2) * th T N = π := by
  unfold th; field_simp

lemma th_pos : 0 < th T N := div_pos pi_pos (M_pos T N)

lemma angle_sum : (N:ℝ) * (T * th T N) = π - 2 * th T N := by
  linear_combination M_th T N

lemma th_lt (hT : 1 ≤ T) (hN : 1 ≤ N) : th T N < π / 2 := by
  have h1 : (1:ℝ) ≤ T * N := by exact_mod_cast Nat.mul_pos hT hN
  unfold th
  exact div_lt_div_of_pos_left pi_pos two_pos (by linarith)

lemma sin_ne (hT : 1 ≤ T) (k : ℕ) (hk : k < N) : Real.sin (((k:ℝ) + 1) * (T * th T N)) ≠ 0 := by
  have h0 := th_pos T N
  have hT' : (0:ℝ) < T := by exact_mod_cast hT
  have h1 : ((k:ℝ) + 1) ≤ N := by exact_mod_cast hk
  have h2 : ((k:ℝ) + 1) * (T * th T N) ≤ π - 2 * th T N := by
    rw [← angle_sum]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
  exact (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)).ne'

lemma V_zero : V (T * th T N) (th T N) (T * N + 2) T 0
    = (T * N + 2) * Real.sin (th T N) * Real.cos (th T N) := by
  simp [V]; ring

lemma V_top : V (T * th T N) (th T N) (T * N + 2) T N = 0 := by
  unfold V
  rw [angle_sum, show th T N + (π - 2 * th T N) = π - th T N by ring, Real.sin_pi_sub, Real.cos_pi_sub]
  ring

lemma U_eq_V (s : ℕ) (hs : s ≤ N) :
    Real.sin (th T N) ^ 3 * (derivative (Chebyshev.U ℝ ((T * (N - s) : ℕ) : ℤ))).eval (Real.cos (th T N))
      = V (T * th T N) (th T N) (T * N + 2) T s := by
  rw [U_deriv]
  have h1 : (((T * (N - s) : ℕ):ℝ) + 1) = T * N + 1 - T * s := by
    rw [Nat.cast_mul, Nat.cast_sub hs]; ring
  have h2 : (T * N + 1 - T * s) * th T N = π - (th T N + s * (T * th T N)) := by
    linear_combination M_th T N
  rw [h1, h2, Real.sin_pi_sub, Real.cos_pi_sub, V]
  ring

lemma sin_th_pos (hT : 1 ≤ T) (hN : 1 ≤ N) : 0 < Real.sin (th T N) :=
  Real.sin_pos_of_pos_of_lt_pi (th_pos T N) (by linarith [th_lt T N hT hN, pi_pos])

lemma cos_th_pos (hT : 1 ≤ T) (hN : 1 ≤ N) : 0 < Real.cos (th T N) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [th_pos T N, pi_pos], th_lt T N hT hN⟩

lemma V_zero_pos (hT : 1 ≤ T) (hN : 1 ≤ N) : 0 < V (T * th T N) (th T N) (T * N + 2) T 0 := by
  rw [V_zero]
  exact mul_pos (mul_pos (M_pos T N) (sin_th_pos T N hT hN)) (cos_th_pos T N hT hN)

/-- `a_{s+1} = P_s V_s / V_0` -/
lemma coeff_eq (hT : 1 ≤ T) (hN : 1 ≤ N) (s : ℕ) (hs : s ≤ N) :
    tSymmExtCoeff T N (s+1) = Q (T * th T N) N s * (V (T * th T N) (th T N) (T * N + 2) T s
      / V (T * th T N) (th T N) (T * N + 2) T 0) := by
  have hs3 := pow_ne_zero 3 (sin_th_pos T N hT hN).ne'
  rw [← U_eq_V T N s hs, ← U_eq_V T N 0 (Nat.zero_le _), mul_div_mul_left _ _ hs3, tSymmExtCoeff, mul_comm]
  congr 1
  · rw [Q, Nat.add_sub_cancel, ← Finset.Ico_add_one_right_eq_Icc, Finset.prod_Ico_eq_prod_range]
    refine prod_congr (by simp) fun k _ => ?_
    have h1 : π * (2 + T * (((1 + k : ℕ):ℝ) - 1)) / (T * N + 2) = π - (((N:ℝ) - k) * (T * th T N)) := by
      have := M_th T N
      rw [show π * (2 + T * (((1 + k : ℕ):ℝ) - 1)) / (T * N + 2)
        = (2 + T * (((1 + k : ℕ):ℝ) - 1)) * th T N by unfold th; ring]
      push_cast; linear_combination this
    have h2 : π * T * ((1 + k : ℕ):ℝ) / (T * N + 2) = ((k:ℝ) + 1) * (T * th T N) := by
      unfold th; push_cast; ring
    rw [h1, h2, Real.sin_pi_sub]
  · rw [show N + 1 - (s + 1) = N - s by omega, Nat.sub_zero]; rfl

lemma coeff_one (hT : 1 ≤ T) (hN : 1 ≤ N) : tSymmExtCoeff T N 1 = 1 := by
  rw [show 1 = 0 + 1 from rfl, coeff_eq T N hT hN 0 (Nat.zero_le _), Q_zero, one_mul,
    div_self (V_zero_pos T N hT hN).ne']

lemma F_eq (hT : 1 ≤ T) (hN : 1 ≤ N) :
    tSymmExtPolynomial T N = ∑ s ∈ range N, C (tSymmExtCoeff T N (s+1)) * X ^ (T * s + 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  rw [sum_range_succ', coeff_one T _ hT hN, tSymmExtPolynomial, add_comm, ← Finset.Ico_add_one_right_eq_Icc,
    Finset.sum_Ico_eq_sum_range]
  congr 1
  · refine sum_congr (by simp) fun k _ => ?_
    rw [show 2 + k = k + 1 + 1 by ring, Nat.add_sub_cancel]
  · simp

lemma S_eq (hT : 1 ≤ T) (hN : 1 ≤ N) :
    ∑ s ∈ range (N+1), (-1)^s * Q (T * th T N) N s * V (T * th T N) (th T N) (T * N + 2) T s
      = V (T * th T N) (th T N) (T * N + 2) T 0 * sineProduct T N := by
  have hsin := sin_ne T N hT
  have hang := angle_sum T N
  rw [V_zero, sineProduct]
  rcases Nat.even_or_odd' N with ⟨K, rfl | rfl⟩
  · obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
    rw [if_neg (by simp [Nat.not_odd_iff_even])]
    rw [show 2 * (k+1) = 2 * k + 2 by ring] at hang hsin ⊢
    have := main_even _ _ T k hang hsin
    rw [this, show (2*k+2)/2 - 1 = k by omega,
      ← Finset.Ico_add_one_right_eq_Icc, Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel]
    have e : ∏ r ∈ range k, 4 * Real.sin (((r:ℝ) + 1) * (T * th T (2*k+2))) ^ 2
        = ∏ r ∈ range k, 4 * Real.sin (π * T * ((1 + r : ℕ):ℝ) / (T * ((2*k+2 : ℕ):ℝ) + 2)) ^ 2 := by
      refine prod_congr rfl fun r _ => ?_
      congr 3; unfold th; push_cast; ring
    rw [e]
    have := (M_pos T (2*k+2)).ne'
    field_simp
  · rw [if_pos (by simp)]
    have := main_odd _ _ T K hang hsin
    rw [this]
    congr 1
    symm
    refine prod_nbij' (fun l => l / 2) (fun j => 2 * j + 1) ?_ ?_ ?_ ?_ ?_
    · intro l hl
      simp only [mem_filter, mem_Icc, mem_range] at hl ⊢; omega
    · intro j hj
      simp only [mem_filter, mem_Icc, mem_range] at hj ⊢
      exact ⟨by omega, by simp⟩
    · intro l hl
      simp only [mem_filter, mem_Icc] at hl
      obtain ⟨m, hm⟩ := hl.2; omega
    · intro j _; omega
    · intro l hl
      simp only [mem_filter, mem_Icc] at hl
      obtain ⟨m, rfl⟩ := hl.2
      rw [show (2 * m + 1) / 2 = m by omega]
      congr 3; unfold th; push_cast; field_simp

lemma S_pos (hT : 1 ≤ T) (hN : 1 ≤ N) : 0 < sineProduct T N := by
  have hT' : (0:ℝ) < T := by exact_mod_cast hT
  have hM := M_pos T N
  have key : ∀ x : ℝ, 0 < x → x < N → 0 < Real.sin (π * T * x / (T * N + 2)) := by
    intro x h0 h1
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    rw [div_lt_iff₀ hM]
    have : T * x < T * N + 2 := by nlinarith
    calc π * T * x = π * (T * x) := by ring
      _ < _ := mul_lt_mul_of_pos_left this pi_pos
  unfold sineProduct
  split_ifs
  · refine prod_pos fun l hl => ?_
    simp only [mem_filter, mem_Icc] at hl
    have h1 : (1:ℝ) ≤ l := by exact_mod_cast hl.1.1
    have h2 : (l:ℝ) < N := by exact_mod_cast (by omega : l < N)
    have := key (l/2) (by linarith) (by linarith)
    rw [show π * T * l / (2 * (T * N + 2)) = π * T * (l/2) / (T * N + 2) by field_simp]
    positivity
  · refine mul_pos (by positivity) (prod_pos fun l hl => ?_)
    simp only [mem_Icc] at hl
    have h1 : (1:ℝ) ≤ l := by exact_mod_cast hl.1
    have h2 : (l:ℝ) < N := by exact_mod_cast (by omega : l < N)
    have := key l (by linarith) h2
    positivity

/-- **Theorem 1(a).** -/
theorem boundary_value (hT : 1 ≤ T) (hN : 1 ≤ N) :
    aeval (Complex.exp (π / T * Complex.I)) (tSymmExtPolynomial T N)
      = Complex.exp (π / T * Complex.I) * (sineProduct T N : ℂ) := by
  have hT' : (T:ℂ) ≠ 0 := by exact_mod_cast (by omega : T ≠ 0)
  have hz : Complex.exp (π / T * Complex.I) ^ T = -1 := by
    rw [← Complex.exp_nat_mul, ← mul_assoc, mul_div_cancel₀ _ hT', Complex.exp_pi_mul_I]
  have h0 := V_zero_pos T N hT hN
  have h1 : sineProduct T N = ∑ s ∈ range N, (-1)^s * tSymmExtCoeff T N (s+1) := by
    refine mul_left_cancel₀ h0.ne' ?_
    rw [← S_eq T N hT hN, sum_range_succ, V_top, mul_zero, add_zero, mul_sum]
    refine sum_congr rfl fun s hs => ?_
    rw [coeff_eq T N hT hN s (by simp at hs; omega)]
    field_simp
  rw [F_eq T N hT hN, h1, map_sum, Complex.ofReal_sum, mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [map_mul, aeval_C, map_pow, aeval_X, pow_succ, pow_mul, hz]
  simp only [Complex.coe_algebraMap]
  push_cast; ring

/-- `|tSymmExtPolynomial(e^{iπ/T})|` -/
theorem boundary_norm (hT : 1 ≤ T) (hN : 1 ≤ N) :
    ‖aeval (Complex.exp (π / T * Complex.I)) (tSymmExtPolynomial T N)‖ = sineProduct T N := by
  rw [boundary_value T N hT hN, norm_mul,
    show (π / T * Complex.I : ℂ) = ((π / T : ℝ) : ℂ) * Complex.I by push_cast; rfl,
    Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_of_nonneg (S_pos T N hT hN).le]

end angles


/-! ### the limit -/

lemma U_eval_prod (n : ℕ) (x : ℝ) :
    (Chebyshev.U ℝ (n:ℤ)).eval x = ∏ k ∈ range n, 2 * (x - Real.cos (((k:ℝ) + 1) * π / (n + 1))) := by
  have hr := Chebyshev.roots_U_real n
  have hinj := (Finset.range n).nodup_map_iff_injOn.mp (Chebyshev.roots_U_real_nodup n)
  have hcard : Multiset.card (Chebyshev.U ℝ (n:ℤ)).roots = (Chebyshev.U ℝ (n:ℤ)).natDegree := by
    rw [hr, Chebyshev.natDegree_U_natCast, Finset.card_val, Finset.card_image_of_injOn hinj, card_range]
  have h := C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  rw [← h, hr, Chebyshev.leadingCoeff_U_natCast, eval_mul, eval_C]
  change _ * Polynomial.eval x (Finset.prod _ fun a => X - C a) = _
  rw [eval_prod, prod_image hinj, prod_mul_distrib, prod_const, card_range]
  simp

/-- `∏_{r<n} 4 sin²(π c_r / μ)` -/
noncomputable def R (c : ℕ → ℝ) (n : ℕ) (μ : ℝ) : ℝ := ∏ r ∈ range n, 4 * Real.sin (π * c r / μ) ^ 2

/-- `r = 1, …, n` -/
def cE (r : ℕ) : ℝ := r + 1
/-- `1/2, 3/2, …` -/
noncomputable def cO (r : ℕ) : ℝ := r + 1 / 2

lemma RE_one (n : ℕ) : R cE n (2 * n + 2) = n + 1 := by
  have h := U_eval_prod n 1
  rw [Chebyshev.U_eval_one] at h
  push_cast at h
  rw [h, R]
  refine prod_congr rfl fun r _ => ?_
  rw [show ((r:ℝ) + 1) * π / (n + 1) = 2 * (π * cE r / (2 * n + 2)) by
    unfold cE; field_simp, Real.cos_two_mul, Real.cos_sq']
  ring

lemma RE_inf (n : ℕ) : R cE (n+1) (2 * (n+1:ℕ)) = 4 * (n+1:ℕ) := by
  have h := RE_one n
  rw [R] at h ⊢
  rw [prod_range_succ, show (2 * ((n+1:ℕ):ℝ)) = 2 * n + 2 by push_cast; ring, h,
    show π * cE n / (2 * n + 2) = π / 2 by unfold cE; field_simp, Real.sin_pi_div_two]
  push_cast; ring

lemma RO_one (n : ℕ) : R cO n (2 * n + 1) = 1 := by
  have h := U_eval_prod (2*n) 0
  rw [Chebyshev.U_eval_zero_of_even ℝ (by simp), two_mul n, prod_range_add, ← prod_range_reflect,
    ← prod_mul_distrib] at h
  have e : ∀ r ∈ range n, 2 * (0 - Real.cos ((((n - 1 - r : ℕ):ℝ) + 1) * π / ((n+n:ℕ) + 1)))
      * (2 * (0 - Real.cos ((((n + r : ℕ):ℝ) + 1) * π / ((n+n:ℕ) + 1))))
      = (-1) * (4 * Real.sin (π * cO r / (2 * n + 1)) ^ 2) := by
    intro r hr
    have hr : r + 1 ≤ n := by simpa using hr
    have h1 : (((n - 1 - r : ℕ):ℝ) + 1) * π / ((n+n:ℕ) + 1) = π / 2 - π * cO r / (2 * n + 1) := by
      rw [show n - 1 - r = n - (r + 1) by omega, Nat.cast_sub hr]
      unfold cO; push_cast; field_simp; ring
    have h2 : (((n + r : ℕ):ℝ) + 1) * π / ((n+n:ℕ) + 1) = π * cO r / (2 * n + 1) + π / 2 := by
      unfold cO; push_cast; field_simp; ring
    rw [h1, h2, Real.cos_pi_div_two_sub, Real.cos_add_pi_div_two]
    ring
  rw [prod_congr rfl e, prod_mul_distrib, prod_const, card_range,
    show ((n + n : ℕ):ℤ) / 2 = n by omega, Int.negOnePow_def] at h
  have h3 : ((-1:ℝ))^n ≠ 0 := by positivity
  have h4 : (((-1 : ℤˣ) ^ ((n:ℕ):ℤ) : ℤˣ) : ℤ) = (-1)^n := by simp
  rw [h4] at h
  push_cast at h
  exact (mul_left_cancel₀ h3 (by rw [mul_one]; exact h)).symm

lemma RO_inf (n : ℕ) : R cO (n+1) (2 * n + 1) = 4 := by
  have h := RO_one n
  rw [R] at h ⊢
  rw [prod_range_succ, h, show π * cO n / (2 * n + 1) = π / 2 by unfold cO; field_simp,
    Real.sin_pi_div_two]
  norm_num

lemma prod_two_mul (f : ℕ → ℝ) (n : ℕ) :
    ∏ k ∈ range (2*n), f k = (∏ j ∈ range n, f (2*j)) * ∏ j ∈ range n, f (2*j+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n+1) = 2 * n + 1 + 1 by ring, prod_range_succ, prod_range_succ, ih, prod_range_succ,
      prod_range_succ]
    ring

lemma cE_double (m : ℝ) (j : ℕ) : π * cE (2*j+1) / (2 * m) = π * cE j / m := by
  unfold cE; push_cast; rw [show π * (2 * (j:ℝ) + 1 + 1) = 2 * (π * (j + 1)) by ring, mul_div_mul_left _ _ two_ne_zero]

lemma cO_double (m : ℝ) (j : ℕ) : π * cE (2*j) / (2 * m) = π * cO j / m := by
  unfold cE cO; push_cast; rw [show π * (2 * (j:ℝ) + 1) = 2 * (π * (j + 1 / 2)) by ring, mul_div_mul_left _ _ two_ne_zero]

lemma RE_mid (n : ℕ) : R cE n (2 * n + 1) = 2 * n + 1 := by
  have h := RE_one (2*n)
  rw [R, prod_two_mul, show 2 * ((2*n:ℕ):ℝ) + 2 = 2 * (2 * n + 1) by push_cast; ring] at h
  simp only [cE_double, cO_double] at h
  have h1 := RO_one n
  rw [R] at h1 ⊢
  rw [h1, one_mul] at h
  rw [h]; push_cast; ring

lemma RO_mid (n : ℕ) : R cO (n+1) (2 * n + 2) = 2 := by
  have h := RE_one (2*n+1)
  rw [R, prod_range_succ, prod_two_mul, show 2 * ((2*n+1:ℕ):ℝ) + 2 = 2 * (2 * n + 2) by push_cast; ring] at h
  simp only [cE_double, cO_double] at h
  have h1 := RE_one n
  rw [R] at h1 ⊢
  rw [h1] at h
  rw [prod_range_succ]
  have h2 : ((n:ℝ) + 1) ≠ 0 := by positivity
  push_cast at h
  refine mul_left_cancel₀ h2 ?_
  linear_combination h

/-! ### derivatives of `log sin (x / m)` with respect to `m` -/

/-- `u cot u` -/
noncomputable def w (u : ℝ) : ℝ := u * (Real.cos u / Real.sin u)

/-- `m³ ∂³/∂m³ log sin (x/m) = ψ (x/m)` -/
noncomputable def ψ (u : ℝ) : ℝ :=
  -6 * w u + 6 * (u ^ 2 / Real.sin u ^ 2) - 2 * w u * (u ^ 2 / Real.sin u ^ 2)

lemma w_bounds (u : ℝ) (h0 : 0 < u) (h1 : u ≤ π / 2) : 0 ≤ w u ∧ w u ≤ 1 := by
  have hs : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  have hc : 0 ≤ Real.cos u := Real.cos_nonneg_of_mem_Icc ⟨by linarith, h1⟩
  refine ⟨by unfold w; positivity, ?_⟩
  rw [w, ← mul_div_assoc, div_le_one hs]
  rcases h1.lt_or_eq with h | h
  · have := Real.le_tan h0.le h
    rw [Real.tan_eq_sin_div_cos, le_div_iff₀ (Real.cos_pos_of_mem_Ioo ⟨by linarith, h⟩)] at this
    exact this
  · rw [h]; simp

/-- `ψ(u) = -2 + 4u² + 2vu² + 2v³` with `v = 1 - u cot u ≥ 0` -/
lemma psi_eq (u : ℝ) (hs : Real.sin u ≠ 0) :
    ψ u = -2 + 4 * u ^ 2 + 2 * (1 - w u) * u ^ 2 + 2 * (1 - w u) ^ 3 := by
  have h4 := Real.sin_sq_add_cos_sq u
  have h : u ^ 2 / Real.sin u ^ 2 = u ^ 2 + w u ^ 2 := by
    unfold w; field_simp; linear_combination (-u ^ 2) * h4
  rw [ψ, h]; ring

lemma psi_lower (u : ℝ) (h0 : 0 < u) (h1 : u ≤ π / 2) : -2 + 4 * u ^ 2 ≤ ψ u := by
  have hs : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  have hw := (w_bounds u h0 h1).2
  rw [psi_eq u hs.ne']
  have a1 : 0 ≤ 2 * (1 - w u) * u ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have a2 : 0 ≤ 2 * (1 - w u) ^ 3 := mul_nonneg two_pos.le (pow_nonneg (by linarith) 3)
  linarith

lemma psi_lower' (u : ℝ) (h0 : 0 < u) (h1 : u ≤ π / 2) :
    -2 + 4 * u ^ 2 + 2 * (2 / π ^ 2 - 1 / 6) * u ^ 4 ≤ ψ u := by
  have hs : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  have hw := (w_bounds u h0 h1).2
  rw [psi_eq u hs.ne']
  have a2 : 0 ≤ 2 * (1 - w u) ^ 3 := mul_nonneg two_pos.le (pow_nonneg (by linarith) 3)
  have b1 := Real.cos_le_one_sub_mul_cos_sq (x := u) (by rw [abs_of_pos h0]; linarith [pi_pos])
  have b2 := Real.sin_ge_sub_cube h0.le
  have b3 := Real.sin_le h0.le
  have b5 : (2 / π ^ 2 - 1 / 6) * u ^ 2 ≤ 1 - w u := by
    have e : 1 - w u = (Real.sin u - u * Real.cos u) / Real.sin u := by unfold w; field_simp
    have c1 : u ^ 3 * (2 / π ^ 2 - 1 / 6) ≤ Real.sin u - u * Real.cos u := by
      have := mul_le_mul_of_nonneg_left b1 h0.le
      nlinarith
    rw [e, le_div_iff₀ hs]
    have c2 : 0 ≤ 2 / π ^ 2 - 1 / 6 := by
      rw [sub_nonneg, div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith [Real.pi_lt_d2, pi_pos]
    calc (2 / π ^ 2 - 1 / 6) * u ^ 2 * Real.sin u ≤ (2 / π ^ 2 - 1 / 6) * u ^ 2 * u := by gcongr
      _ = u ^ 3 * (2 / π ^ 2 - 1 / 6) := by ring
      _ ≤ _ := c1
  have := mul_le_mul_of_nonneg_right b5 (sq_nonneg u)
  nlinarith

lemma psi_abs (u : ℝ) (h0 : 0 < u) (h1 : u ≤ π / 2) : |ψ u| ≤ 18 := by
  have hs : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  obtain ⟨a1, a2⟩ := w_bounds u h0 h1
  have a3 : 0 ≤ u ^ 2 / Real.sin u ^ 2 := by positivity
  have a4 : u ^ 2 / Real.sin u ^ 2 ≤ 3 := by
    rw [← div_pow]
    have : u / Real.sin u ≤ π / 2 := by
      rw [div_le_iff₀ hs]
      have := Real.mul_le_sin h0.le h1
      calc u = π / 2 * (2 / π * u) := by field_simp
        _ ≤ _ := by gcongr
    calc (u / Real.sin u) ^ 2 ≤ (π / 2) ^ 2 := by gcongr
      _ ≤ 3 := by nlinarith [Real.pi_lt_d2, pi_pos]
  rw [ψ, abs_le]
  constructor <;> nlinarith [mul_nonneg a1 a3, mul_nonneg (sub_nonneg.2 a2) a3]

lemma hasDerivAt_div (x m : ℝ) (h0 : m ≠ 0) : HasDerivAt (fun m => x / m) (-x / m ^ 2) m := by
  have := (hasDerivAt_const m x).fun_div (hasDerivAt_id' m) h0
  simpa using this

lemma log_sin_derivs (x m : ℝ) (h0 : 0 < m) (h3 : Real.sin (x / m) ≠ 0) :
    HasDerivAt (fun m => Real.log (Real.sin (x / m))) (-w (x / m) / m) m ∧
    HasDerivAt (fun m => -w (x / m) / m) ((2 * w (x / m) - (x / m) ^ 2 / Real.sin (x / m) ^ 2) / m ^ 2) m ∧
    HasDerivAt (fun m => (2 * w (x / m) - (x / m) ^ 2 / Real.sin (x / m) ^ 2) / m ^ 2) (ψ (x / m) / m ^ 3) m := by
  have d := hasDerivAt_div x m h0.ne'
  have h4 := Real.sin_sq_add_cos_sq (x / m)
  have dw : HasDerivAt (fun m => w (x / m)) (-(w (x / m) - (x / m) ^ 2 / Real.sin (x / m) ^ 2) / m) m := by
    refine (d.fun_mul (d.cos.fun_div d.sin h3)).congr_deriv ?_
    unfold w
    set sn := Real.sin (x / m)
    set cs := Real.cos (x / m)
    field_simp
    linear_combination (x ^ 2) * h4
  refine ⟨?_, ?_, ?_⟩
  · refine (d.sin.log h3).congr_deriv ?_
    unfold w; field_simp
  · refine (dw.fun_neg.fun_div (hasDerivAt_id' m) h0.ne').congr_deriv ?_
    field_simp; ring
  · refine (((dw.const_mul 2).fun_sub ((d.fun_pow 2).fun_div (d.sin.fun_pow 2) (pow_ne_zero 2 h3))).fun_div
      ((hasDerivAt_id' m).fun_pow 2) (pow_ne_zero 2 h0.ne')).congr_deriv ?_
    unfold ψ w
    simp only [show 2 - 1 = 1 from rfl, pow_one, Nat.cast_ofNat]
    set sn := Real.sin (x / m)
    set cs := Real.cos (x / m)
    field_simp
    ring

/-- the cubic interpolation error -/
lemma cubic (g g1 g2 g3 : ℝ → ℝ) (a A D : ℝ)
    (h1 : ∀ x ∈ Set.Icc a (a+2), HasDerivAt g (g1 x) x)
    (h2 : ∀ x ∈ Set.Icc a (a+2), HasDerivAt g1 (g2 x) x)
    (h3 : ∀ x ∈ Set.Icc a (a+2), HasDerivAt g2 (g3 x) x)
    (v0 : g a = A) (v1 : g (a+1) = A + D) (v2 : g (a+2) = A + 2 * D)
    (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ y ∈ Set.Ioo a (a+2), g (a+t) = A + t * D + g3 y / 6 * (t * (1 - t) * (2 - t)) := by
  have hp : 0 < t * (1 - t) * (2 - t) := mul_pos (mul_pos ht0 (by linarith)) (by linarith)
  set K := (g (a+t) - A - t * D) / (t * (1 - t) * (2 - t)) with hK
  have hKt : g (a+t) = A + t * D + K * (t * (1 - t) * (2 - t)) := by
    rw [hK, div_mul_cancel₀ _ hp.ne']; ring
  have e1 : ∀ x ∈ Set.Icc a (a+2), HasDerivAt
      (fun x => g x - (A + (x - a) * D + K * ((x - a) * (x - a - 1) * (x - a - 2))))
      (g1 x - (D + K * (3 * (x - a) ^ 2 - 6 * (x - a) + 2))) x := by
    intro x hx
    have i : HasDerivAt (fun x => x - a) 1 x := (hasDerivAt_id' x).sub_const a
    refine ((h1 x hx).fun_sub (((i.mul_const D).const_add A).fun_add
      (((i.fun_mul (i.sub_const 1)).fun_mul (i.sub_const 2)).const_mul K))).congr_deriv ?_
    ring
  have e2 : ∀ x ∈ Set.Icc a (a+2), HasDerivAt
      (fun x => g1 x - (D + K * (3 * (x - a) ^ 2 - 6 * (x - a) + 2)))
      (g2 x - K * (6 * (x - a) - 6)) x := by
    intro x hx
    have i : HasDerivAt (fun x => x - a) 1 x := (hasDerivAt_id' x).sub_const a
    refine ((h2 x hx).fun_sub (((((i.fun_pow 2).const_mul 3).fun_sub (i.const_mul 6)).add_const 2
      |>.const_mul K).const_add D)).congr_deriv ?_
    norm_num; ring_nf; simp
  have e3 : ∀ x ∈ Set.Icc a (a+2), HasDerivAt (fun x => g2 x - K * (6 * (x - a) - 6)) (g3 x - K * 6) x := by
    intro x hx
    have i : HasDerivAt (fun x => x - a) 1 x := (hasDerivAt_id' x).sub_const a
    refine ((h3 x hx).fun_sub (((i.const_mul 6).sub_const 6).const_mul K)).congr_deriv ?_
    ring
  have rolle : ∀ (f f' : ℝ → ℝ), (∀ x ∈ Set.Icc a (a+2), HasDerivAt f (f' x) x) →
      ∀ p q, a ≤ p → p < q → q ≤ a + 2 → f p = 0 → f q = 0 → ∃ c, p < c ∧ c < q ∧ f' c = 0 := by
    intro f f' hf p q h1 h2 h3 h4 h5
    obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_zero (f := f) (f' := f') h2
      (fun x hx => (hf x ⟨by linarith [hx.1], by linarith [hx.2]⟩).continuousAt.continuousWithinAt)
      (h4.trans h5.symm) (fun x hx => hf x ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    exact ⟨c, hc.1, hc.2, hc'⟩
  obtain ⟨p1, p1a, p1b, p1c⟩ := rolle _ _ e1 a (a+t) le_rfl (by linarith) (by linarith)
    (by simp only [v0]; ring) (by simp only [hKt]; ring)
  obtain ⟨p2, p2a, p2b, p2c⟩ := rolle _ _ e1 (a+t) (a+1) (by linarith) (by linarith) (by linarith)
    (by simp only [hKt]; ring) (by simp only [v1]; ring)
  obtain ⟨p3, p3a, p3b, p3c⟩ := rolle _ _ e1 (a+1) (a+2) (by linarith) (by linarith) (by linarith)
    (by simp only [v1]; ring) (by simp only [v2]; ring)
  obtain ⟨q1, q1a, q1b, q1c⟩ := rolle _ _ e2 p1 p2 (by linarith) (by linarith) (by linarith) p1c p2c
  obtain ⟨q2, q2a, q2b, q2c⟩ := rolle _ _ e2 p2 p3 (by linarith) (by linarith) (by linarith) p2c p3c
  obtain ⟨y, ya, yb, yc⟩ := rolle _ _ e3 q1 q2 (by linarith) (by linarith) (by linarith) q1c q2c
  refine ⟨y, ⟨by linarith, by linarith⟩, ?_⟩
  rw [hKt, show g3 y / 6 = K by linarith]

/-- the third derivative of `log R(m) - κ log m` -/
noncomputable def G3 (c : ℕ → ℝ) (n : ℕ) (κ m : ℝ) : ℝ :=
  (2 * ∑ r ∈ range n, ψ (π * c r / m) - 2 * κ) / m ^ 3

lemma R_cubic (c : ℕ → ℝ) (n : ℕ) (κ a A D : ℝ) (ha : 0 < a)
    (hc0 : ∀ r < n, 0 < c r) (hc1 : ∀ r < n, 2 * c r ≤ a)
    (v0 : Real.log (R c n a) - κ * Real.log a = A)
    (v1 : Real.log (R c n (a+1)) - κ * Real.log (a+1) = A + D)
    (v2 : Real.log (R c n (a+2)) - κ * Real.log (a+2) = A + 2 * D) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ y ∈ Set.Ioo a (a+2), Real.log (R c n (a+t)) - κ * Real.log (a+t)
      = A + t * D + G3 c n κ y / 6 * (t * (1 - t) * (2 - t)) := by
  have hs : ∀ m, a ≤ m → ∀ r ∈ range n, Real.sin (π * c r / m) ≠ 0 := by
    intro m hm r hr
    have h0 : 0 < m := ha.trans_le hm
    have hr : r < n := by simpa using hr
    refine (Real.sin_pos_of_pos_of_lt_pi (div_pos (mul_pos pi_pos (hc0 r hr)) h0) ?_).ne'
    rw [div_lt_iff₀ h0]
    exact mul_lt_mul_of_pos_left (by linarith [hc0 r hr, hc1 r hr]) pi_pos
  have hlog : ∀ m, a ≤ m → Real.log (R c n m)
      = ∑ r ∈ range n, (Real.log 4 + 2 * Real.log (Real.sin (π * c r / m))) := by
    intro m hm
    rw [R, Real.log_prod fun r hr => mul_ne_zero four_ne_zero (pow_ne_zero 2 (hs m hm r hr))]
    refine sum_congr rfl fun r hr => ?_
    rw [Real.log_mul four_ne_zero (pow_ne_zero 2 (hs m hm r hr)), Real.log_pow]; norm_num
  rw [hlog a le_rfl] at v0
  rw [hlog (a+1) (by linarith)] at v1
  rw [hlog (a+2) (by linarith)] at v2
  rw [hlog (a+t) (by linarith)]
  refine cubic (fun m => ∑ r ∈ range n, (Real.log 4 + 2 * Real.log (Real.sin (π * c r / m))) - κ * Real.log m)
    (fun m => ∑ r ∈ range n, 2 * (-w (π * c r / m) / m) - κ * m⁻¹)
    (fun m => ∑ r ∈ range n, 2 * ((2 * w (π * c r / m) - (π * c r / m) ^ 2 / Real.sin (π * c r / m) ^ 2) / m ^ 2)
      - κ * (-(m ^ 2)⁻¹))
    (G3 c n κ) a A D ?_ ?_ ?_ v0 v1 v2 t ht0 ht1
  · intro m hm
    have h0 := ha.trans_le hm.1
    exact (HasDerivAt.fun_sum fun r hr => ((log_sin_derivs _ m h0 (hs m hm.1 r hr)).1.const_mul 2).const_add _).fun_sub
      ((Real.hasDerivAt_log h0.ne').const_mul κ)
  · intro m hm
    have h0 := ha.trans_le hm.1
    exact (HasDerivAt.fun_sum fun r hr => (log_sin_derivs _ m h0 (hs m hm.1 r hr)).2.1.const_mul 2).fun_sub
      ((hasDerivAt_inv h0.ne').const_mul κ)
  · intro m hm
    have h0 := ha.trans_le hm.1
    refine ((HasDerivAt.fun_sum fun r hr => (log_sin_derivs _ m h0 (hs m hm.1 r hr)).2.2.const_mul 2).fun_sub
      ((((hasDerivAt_id' m).fun_pow 2).fun_inv (pow_ne_zero 2 h0.ne')).fun_neg.const_mul κ)).congr_deriv ?_
    rw [G3, sub_div, mul_div_assoc, sum_div, mul_sum]
    congr 1
    simp only [show 2 - 1 = 1 from rfl, pow_one, Nat.cast_ofNat]
    field_simp

lemma log_cos_bound (T N : ℕ) (hT : 1 ≤ T) (hN : 1 ≤ N) :
    0 ≤ -Real.log (Real.cos (th T N)) ∧ -Real.log (Real.cos (th T N)) ≤ 5 / 4 / N := by
  have hc := cos_th_pos T N hT hN
  have h0 := th_pos T N
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hT' : (1:ℝ) ≤ T := by exact_mod_cast hT
  have h1 : th T N ≤ π / (N + 2) := by
    unfold th; gcongr; nlinarith
  have h2 : th T N ≤ π / 3 := h1.trans (by gcongr; linarith)
  have h3 : 1 / 2 ≤ Real.cos (th T N) := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi h0.le (by linarith [pi_pos]) h2
  have h4 := Real.one_sub_sq_div_two_le_cos (x := th T N)
  have h5 := Real.one_sub_inv_le_log_of_pos hc
  have h6 : (Real.cos (th T N))⁻¹ - 1 ≤ (th T N) ^ 2 := by
    rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ hc]
    nlinarith [sq_nonneg (th T N)]
  have h7 : (th T N) ^ 2 ≤ 5 / 4 / N := by
    have h8 : (th T N) ^ 2 ≤ (π / (N + 2)) ^ 2 := by gcongr
    refine h8.trans ?_
    · 
        rw [div_pow, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have : π ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2, pi_pos]
        nlinarith [sq_nonneg ((N:ℝ) - 2)]
  exact ⟨by linarith [Real.log_nonpos hc.le (Real.cos_le_one _)], by linarith⟩

lemma four_cos_sq (T N : ℕ) (hT : 1 ≤ T) :
    4 * Real.sin (π * ((N:ℝ) / 2) / (N + 2 * (1 / T))) ^ 2 = 4 * Real.cos (th T N) ^ 2 := by
  have hT' : (0:ℝ) < T := by exact_mod_cast hT
  rw [← Real.sin_pi_div_two_sub]
  congr 3
  have := (M_pos T N).ne'
  have h2 : (N:ℝ) + 2 * (1 / T) = (T * N + 2) / T := by field_simp
  rw [h2]; unfold th; field_simp; ring

lemma S_odd_eq (T n : ℕ) (hT : 1 ≤ T) :
    R cO (n+1) (((2*n+1 : ℕ):ℝ) + 2 * (1 / T)) = sineProduct T (2*n+1) * (4 * Real.cos (th T (2*n+1)) ^ 2) := by
  have hT' : (0:ℝ) < T := by exact_mod_cast hT
  rw [R, prod_range_succ, ← four_cos_sq T _ hT, sineProduct, if_pos (by simp)]
  congr 1
  · symm
    refine prod_nbij' (fun l => l / 2) (fun j => 2 * j + 1) ?_ ?_ ?_ ?_ ?_
    · intro l hl
      simp only [mem_filter, mem_Icc, mem_range] at hl ⊢; omega
    · intro j hj
      simp only [mem_filter, mem_Icc, mem_range] at hj ⊢
      exact ⟨by omega, by simp⟩
    · intro l hl
      simp only [mem_filter, mem_Icc] at hl
      obtain ⟨m, hm⟩ := hl.2; omega
    · intro j _; omega
    · intro l hl
      simp only [mem_filter, mem_Icc] at hl
      obtain ⟨m, rfl⟩ := hl.2
      rw [show (2 * m + 1) / 2 = m by omega]
      congr 3; unfold cO; push_cast; field_simp
  · congr 4; unfold cO; push_cast; ring

lemma S_even_eq (T n : ℕ) (hT : 1 ≤ T) :
    R cE (n+1) (((2*(n+1) : ℕ):ℝ) + 2 * (1 / T)) * (2 / (((2*(n+1) : ℕ):ℝ) + 2 * (1 / T)))
      = sineProduct T (2*(n+1)) * (4 * Real.cos (th T (2*(n+1))) ^ 2) := by
  have hT' : (0:ℝ) < T := by exact_mod_cast hT
  rw [R, prod_range_succ, ← four_cos_sq T _ hT, sineProduct, if_neg (by simp [Nat.not_odd_iff_even])]
  rw [show 2 * (n+1) / 2 - 1 = n by omega, ← Finset.Ico_add_one_right_eq_Icc,
    Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel]
  have e1 : ∏ r ∈ range n, 4 * Real.sin (π * cE r / (((2*(n+1) : ℕ):ℝ) + 2 * (1 / T))) ^ 2
      = ∏ r ∈ range n, 4 * Real.sin (π * T * ((1 + r : ℕ):ℝ) / (T * ((2*(n+1) : ℕ):ℝ) + 2)) ^ 2 := by
    refine prod_congr rfl fun r _ => ?_
    congr 3; unfold cE; push_cast; field_simp; ring
  have e2 : cE n = ((2*(n+1) : ℕ):ℝ) / 2 := by unfold cE; push_cast; ring
  have e3 : 2 / (((2*(n+1) : ℕ):ℝ) + 2 * (1 / T)) = 2 * T / (T * ((2*(n+1) : ℕ):ℝ) + 2) := by
    field_simp
  rw [e1, e2, e3]; ring

lemma R_pos_of (c : ℕ → ℝ) (n : ℕ) (m : ℝ) (h : R c n m ≠ 0) : 0 < R c n m :=
  lt_of_le_of_ne (prod_nonneg fun _ _ => by positivity) h.symm


/-! ### both parities together -/

noncomputable def cc (N : ℕ) : ℕ → ℝ := if Odd N then cO else cE
def nn (N : ℕ) : ℕ := (N + 1) / 2
noncomputable def kk (N : ℕ) : ℝ := if Odd N then 0 else 1

lemma cc_pos (N r : ℕ) : 0 < cc N r := by
  unfold cc; split_ifs
  · unfold cO; positivity
  · unfold cE; positivity

lemma cc_succ (N r : ℕ) : cc N (r+1) = cc N r + 1 := by
  unfold cc; split_ifs
  · unfold cO; push_cast; ring
  · unfold cE; push_cast; ring

lemma cc_zero_le (N : ℕ) : cc N 0 ≤ 1 := by
  unfold cc; split_ifs <;> · simp [cO, cE]; try norm_num

lemma cc_last (N k : ℕ) (hk : nn N = k + 1) : cc N k = N / 2 := by
  unfold nn at hk
  unfold cc; split_ifs with h
  · obtain ⟨m, rfl⟩ := h
    obtain rfl : k = m := by omega
    unfold cO; push_cast; ring
  · obtain ⟨m, rfl⟩ := Nat.not_odd_iff_even.1 h
    obtain rfl : m = k + 1 := by omega
    unfold cE; push_cast; ring

lemma cc_le (N r : ℕ) (hr : r < nn N) : 2 * cc N r ≤ N := by
  obtain ⟨k, hk⟩ : ∃ k, nn N = k + 1 := ⟨nn N - 1, by omega⟩
  have h1 := cc_last N k hk
  have h2 : ((r:ℕ):ℝ) ≤ k := by exact_mod_cast (by omega : r ≤ k)
  have h3 : cc N r ≤ cc N k := by
    unfold cc; split_ifs
    · unfold cO; linarith
    · unfold cE; linarith
  linarith

lemma kk_mem (N : ℕ) : 0 ≤ kk N ∧ kk N ≤ 1 := by
  unfold kk; split_ifs <;> norm_num

noncomputable def LR (N : ℕ) (m : ℝ) : ℝ := Real.log (R (cc N) (nn N) m) - kk N * Real.log m

lemma LR_values (N : ℕ) (hN : 1 ≤ N) :
    LR N N = (Real.log 4 - kk N * Real.log 2) ∧
    LR N (N+1) = (Real.log 4 - kk N * Real.log 2) + (-Real.log 2) ∧
    LR N (N+2) = (Real.log 4 - kk N * Real.log 2) + 2 * (-Real.log 2) := by
  have l4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  unfold LR
  rcases Nat.even_or_odd' N with ⟨K, hK | hK⟩
  · have hno : ¬ Odd N := by rw [hK]; simp [Nat.not_odd_iff_even]
    obtain ⟨n, rfl⟩ : ∃ n, K = n + 1 := ⟨K - 1, by omega⟩
    have hn : nn N = n + 1 := by unfold nn; omega
    have hc : (N:ℝ) = 2 * ((n+1 : ℕ):ℝ) := by rw [hK]; push_cast; ring
    have hp : (0:ℝ) < (n+1 : ℕ) := by positivity
    simp only [cc, kk, if_neg hno, hn, one_mul, l4, hc]
    rw [RE_inf, RE_mid, RE_one, show 2 * (((n+1:ℕ):ℝ)) + 2 = 2 * (((n+1:ℕ):ℝ) + 1) by ring,
      Real.log_mul (by norm_num) hp.ne', Real.log_mul two_ne_zero hp.ne',
      Real.log_mul two_ne_zero (by positivity), l4]
    refine ⟨by ring, by ring, by ring⟩
  · have ho : Odd N := ⟨K, hK⟩
    have hn : nn N = K + 1 := by unfold nn; omega
    have hc : (N:ℝ) = 2 * K + 1 := by rw [hK]; push_cast; ring
    simp only [cc, kk, if_pos ho, hn, zero_mul, sub_zero, hc]
    have h3 := RO_one (K+1)
    rw [show 2 * ((K+1:ℕ):ℝ) + 1 = 2 * K + 1 + 2 by push_cast; ring] at h3
    rw [RO_inf, h3, show 2 * (K:ℝ) + 1 + 1 = 2 * K + 2 by ring, RO_mid, l4, Real.log_one]
    refine ⟨by ring, by ring, by ring⟩

lemma LR_S (T N : ℕ) (hT : 1 ≤ T) (hN : 1 ≤ N) :
    LR N (N + 2 / T) = Real.log (sineProduct T N) + 2 * Real.log (Real.cos (th T N)) + Real.log 4 - kk N * Real.log 2 := by
  have hS := S_pos T N hT hN
  have hc := cos_th_pos T N hT hN
  have hT' : (0:ℝ) < T := by exact_mod_cast hT
  have hlogr : Real.log (sineProduct T N * (4 * Real.cos (th T N) ^ 2))
      = Real.log (sineProduct T N) + 2 * Real.log (Real.cos (th T N)) + Real.log 4 := by
    rw [Real.log_mul hS.ne' (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast; ring
  rw [show 2 / (T:ℝ) = 2 * (1 / T) by ring]
  unfold LR
  rcases Nat.even_or_odd' N with ⟨K, hK | hK⟩
  · have hno : ¬ Odd N := by rw [hK]; simp [Nat.not_odd_iff_even]
    obtain ⟨n, rfl⟩ : ∃ n, K = n + 1 := ⟨K - 1, by omega⟩
    have hn : nn N = n + 1 := by unfold nn; omega
    have h3 := S_even_eq T n hT
    rw [← hK] at h3
    simp only [cc, kk, if_neg hno, hn, one_mul]
    have hR : R cE (n+1) ((N:ℝ) + 2 * (1 / T)) ≠ 0 := by
      intro h; rw [h, zero_mul] at h3
      exact absurd h3.symm (by positivity)
    have h4 := congrArg Real.log h3
    rw [hlogr, Real.log_mul hR (by positivity), Real.log_div two_ne_zero (by positivity)] at h4
    linarith
  · have ho : Odd N := ⟨K, hK⟩
    have hn : nn N = K + 1 := by unfold nn; omega
    have h3 := S_odd_eq T K hT
    rw [← hK] at h3
    simp only [cc, kk, if_pos ho, hn, zero_mul, sub_zero]
    rw [h3, hlogr]

/-- `t (1-t) (2-t)` for `t = 2/T` -/
noncomputable def pT (T : ℕ) : ℝ := 2 / T * (1 - 2 / T) * (2 - 2 / T)

lemma pT_nonneg (T : ℕ) (hT : 1 ≤ T) : 0 ≤ pT T ∧ pT T ≤ 1 / 2 := by
  have hT' : (0:ℝ) < T := by exact_mod_cast hT
  unfold pT
  rcases Nat.lt_or_ge T 3 with h | h
  · obtain rfl | rfl : T = 1 ∨ T = 2 := by omega
    all_goals norm_num
  · have h3 : (3:ℝ) ≤ T := by exact_mod_cast h
    set t : ℝ := 2 / T
    have h0 : 0 < t := by positivity
    have h1 : t ≤ 1 := by rw [div_le_one hT']; linarith
    refine ⟨mul_nonneg (mul_nonneg h0.le (by linarith)) (by linarith), ?_⟩
    nlinarith [sq_nonneg (2 * t - 1), mul_nonneg h0.le (sub_nonneg.2 h1), sq_nonneg (t - 1/2),
      mul_nonneg h0.le (sq_nonneg (t - 1/2))]

/-- exact formula with the cubic interpolation error -/
lemma log_S_eq (T N : ℕ) (hT : 1 ≤ T) (hN : 1 ≤ N) :
    ∃ y ∈ Set.Icc (N:ℝ) (N+2), Real.log (sineProduct T N) + Real.log 4 / T
      = -2 * Real.log (Real.cos (th T N)) + G3 (cc N) (nn N) (kk N) y / 6 * pT T := by
  have l4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have h := LR_S T N hT hN
  obtain ⟨v0, v1, v2⟩ := LR_values N hN
  rcases Nat.lt_or_ge T 3 with h3 | h3
  · refine ⟨N, ⟨le_rfl, by linarith⟩, ?_⟩
    obtain rfl | rfl : T = 1 ∨ T = 2 := by omega
    · rw [show (N:ℝ) + 2 / ((1:ℕ):ℝ) = N + 2 by norm_num, v2] at h
      rw [show pT 1 = 0 by unfold pT; norm_num]
      push_cast; linarith
    · rw [show (N:ℝ) + 2 / ((2:ℕ):ℝ) = N + 1 by norm_num, v1] at h
      rw [show pT 2 = 0 by unfold pT; norm_num]
      push_cast; linarith
  · have hT3 : (3:ℝ) ≤ T := by exact_mod_cast h3
    obtain ⟨y, hy, e⟩ := R_cubic (cc N) (nn N) (kk N) N _ _ hN' (fun r _ => cc_pos N r) (cc_le N) v0 v1 v2
      (2 / T) (by positivity) (by rw [div_lt_one (by linarith)]; linarith)
    refine ⟨y, ⟨hy.1.le, hy.2.le⟩, ?_⟩
    change LR N (N + 2 / T) = _ at e
    rw [e, l4] at h
    rw [l4, pT]
    linear_combination -h

lemma arg_mem (N r : ℕ) (hr : r < nn N) (y : ℝ) (hy : (N:ℝ) ≤ y) (hN : 1 ≤ N) :
    0 < π * cc N r / y ∧ π * cc N r / y ≤ π / 2 := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hy0 : 0 < y := hN'.trans_le hy
  refine ⟨div_pos (mul_pos pi_pos (cc_pos N r)) hy0, ?_⟩
  rw [div_le_iff₀ hy0]
  nlinarith [cc_le N r hr, pi_pos]

lemma G3_abs (N : ℕ) (hN : 1 ≤ N) (y : ℝ) (hy : (N:ℝ) ≤ y) :
    |G3 (cc N) (nn N) (kk N) y| ≤ 38 / N ^ 2 := by
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hy0 : 0 < y := by linarith
  have h1 : |∑ r ∈ range (nn N), ψ (π * cc N r / y)| ≤ nn N * 18 := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [← nsmul_eq_mul, ← card_range (nn N), ← sum_const, card_range]
    refine sum_le_sum fun r hr => ?_
    obtain ⟨a, b⟩ := arg_mem N r (by simpa using hr) y hy hN
    exact psi_abs _ a b
  have h2 : (nn N : ℝ) ≤ N := by exact_mod_cast (by unfold nn; omega : nn N ≤ N)
  obtain ⟨k0, k1⟩ := kk_mem N
  rw [G3, abs_div, abs_of_pos (by positivity : 0 < y ^ 3), show (38:ℝ) / N ^ 2 = 38 * N / N ^ 3 by field_simp]
  refine div_le_div₀ (by positivity) ?_ (by positivity) (pow_le_pow_left₀ (by linarith) hy 3)
  rw [abs_le] at h1 ⊢
  constructor <;> linarith [h1.1, h1.2]

lemma sum_cO (n : ℕ) : ∑ r ∈ range n, cO r ^ 2 = n * (2 * n - 1) * (2 * n + 1) / 12 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; unfold cO; push_cast; ring

lemma sum_cE (n : ℕ) : ∑ r ∈ range n, cE r ^ 2 = n * (n + 1) * (2 * n + 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; unfold cE; push_cast; ring

lemma pi_sq_bounds : 9.869 < π ^ 2 ∧ π ^ 2 < 9.87 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  constructor <;> nlinarith

/-- the third derivative is nonnegative for `N ≥ 3` -/
lemma G3_nonneg (N : ℕ) (hN : 3 ≤ N) (y : ℝ) (hy : (N:ℝ) ≤ y) (hy2 : y ≤ N + 2) :
    0 ≤ G3 (cc N) (nn N) (kk N) y := by
  have hN' : (3:ℝ) ≤ N := by exact_mod_cast hN
  have hy0 : 0 < y := by linarith
  refine div_nonneg ?_ (by positivity)
  obtain ⟨p1, p2⟩ := pi_sq_bounds
  set q : ℝ := π ^ 2 / y ^ 2 with hq
  have hq0 : 0 < q := by positivity
  have hqy : q * (N + 2) ^ 2 ≥ π ^ 2 := by
    calc π ^ 2 = q * y ^ 2 := by rw [hq]; field_simp
      _ ≤ q * (N + 2) ^ 2 := by gcongr
  have harg : ∀ r, (π * cc N r / y) ^ 2 = q * cc N r ^ 2 := fun r => by rw [hq]; ring
  have h1 : -2 * (nn N : ℝ) + 4 * q * ∑ r ∈ range (nn N), cc N r ^ 2 ≤ ∑ r ∈ range (nn N), ψ (π * cc N r / y) := by
    rw [mul_sum, show -2 * (nn N : ℝ) = ∑ r ∈ range (nn N), (-2:ℝ) by simp; ring, ← sum_add_distrib]
    refine sum_le_sum fun r hr => ?_
    obtain ⟨a, b⟩ := arg_mem N r (by simpa using hr) y hy (by omega)
    have := psi_lower _ a b
    rw [harg] at this
    linarith
  rcases Nat.even_or_odd' N with ⟨K, hK | hK⟩
  · have hno : ¬ Odd N := by rw [hK]; simp [Nat.not_odd_iff_even]
    have hn : nn N = K := by unfold nn; omega
    have hc : (N:ℝ) = 2 * K := by rw [hK]; push_cast; ring
    have hK2 : (2:ℝ) ≤ K := by exact_mod_cast (by omega : 2 ≤ K)
    rw [hn] at h1 ⊢
    simp only [kk, if_neg hno]
    have h2 : ∑ r ∈ range K, cc N r ^ 2 = K * (K + 1) * (2 * K + 1) / 6 := by
      rw [← sum_cE]; simp only [cc, if_neg hno]
    rw [h2] at h1
    rw [hc] at hqy
    -- 4 q (K+1)² ≥ π²
    have h3 : π ^ 2 * (K * (2 * K + 1)) ≤ 4 * q * (K + 1) ^ 2 * (K * (2 * K + 1)) := by
      gcongr; nlinarith
    have h4 : (2 * K + 1) * (K + 1) ≤ 4 * q * (K * (K + 1) * (2 * K + 1) / 6) * (K + 1) := by
      nlinarith
    have h5 := le_of_mul_le_mul_right h4 (by linarith)
    linarith
  · have ho : Odd N := ⟨K, hK⟩
    have hn : nn N = K + 1 := by unfold nn; omega
    have hc : (N:ℝ) = 2 * K + 1 := by rw [hK]; push_cast; ring
    simp only [kk, if_pos ho, mul_zero, sub_zero]
    rcases Nat.lt_or_ge K 2 with hK2 | hK2
    · obtain rfl : K = 1 := by omega
      -- N = 3
      have hsum : ∑ r ∈ range (nn N), ψ (π * cc N r / y) = ψ (π * cc N 0 / y) + ψ (π * cc N 1 / y) := by
        rw [hn, sum_range_succ, sum_range_one]
      obtain ⟨a0, b0⟩ := arg_mem N 0 (by omega) y hy (by omega)
      obtain ⟨a1, b1⟩ := arg_mem N 1 (by omega) y hy (by omega)
      have r0 := psi_lower _ a0 b0
      have r1 := psi_lower' _ a1 b1
      rw [show ∀ x : ℝ, x ^ 4 = (x ^ 2) ^ 2 from fun x => by ring] at r1
      rw [harg] at r0 r1
      have c0 : cc N 0 ^ 2 = 1 / 4 := by simp only [cc, if_pos ho, cO]; norm_num
      have c1 : cc N 1 ^ 2 = 9 / 4 := by simp only [cc, if_pos ho, cO]; norm_num
      rw [c0] at r0
      rw [c1] at r1
      have hq1 : 0.39476 ≤ q := by rw [hc] at hqy; push_cast at hqy; nlinarith
      have hk : 0.035967 ≤ 2 / π ^ 2 - 1 / 6 := by
        have : 2 / 9.87 ≤ 2 / π ^ 2 := by gcongr
        have : (0.20263:ℝ) ≤ 2 / 9.87 := by norm_num
        linarith
      have hsq : 0.788 ≤ (q * (9 / 4)) ^ 2 := by nlinarith
      have := mul_le_mul hk hsq (by norm_num) (by linarith)
      rw [hsum]
      nlinarith
    · have hK2' : (2:ℝ) ≤ K := by exact_mod_cast hK2
      have h2 : ∑ r ∈ range (nn N), cc N r ^ 2 = (K+1) * (2 * K + 1) * (2 * K + 3) / 12 := by
        rw [hn]; have := sum_cO (K+1); simp only [cc, if_pos ho]; rw [this]; push_cast; ring
      rw [h2, hn] at h1
      rw [hc] at hqy
      push_cast at h1
      have h3 : π ^ 2 * (2 * K + 1) ≤ q * (2 * K + 1 + 2) ^ 2 * (2 * K + 1) := by gcongr
      have h4 : 6 * (2 * K + 3) ≤ q * (2 * K + 1) * (2 * K + 3) * (2 * K + 3) := by nlinarith
      have h5 := le_of_mul_le_mul_right h4 (by linarith)
      have h6 : 6 * ((K:ℝ) + 1) ≤ q * (2 * K + 1) * (2 * K + 3) * (K + 1) := by gcongr
      rw [hn]
      linarith

lemma rpow_eq (T : ℕ) : (4:ℝ) ^ (-(1:ℝ) / T) = Real.exp (-(Real.log 4 / T)) := by
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 4)]; congr 1; ring

lemma log_cos_neg (T N : ℕ) (hT : 1 ≤ T) (hN : 1 ≤ N) : Real.log (Real.cos (th T N)) < 0 := by
  refine Real.log_neg (cos_th_pos T N hT hN) ?_
  rw [← Real.cos_zero]
  exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [th_lt T N hT hN, pi_pos]) (th_pos T N)

lemma sec_form (T N : ℕ) (hT : 1 ≤ T) (hN : 1 ≤ N) :
    (4:ℝ) ^ (-(1:ℝ) / T) / Real.cos (th T N) ^ 2
      = Real.exp (-(Real.log 4 / T) + -2 * Real.log (Real.cos (th T N))) := by
  have hc := cos_th_pos T N hT hN
  rw [Real.exp_add, ← rpow_eq, div_eq_mul_inv, show -2 * Real.log (Real.cos (th T N))
    = -(Real.log (Real.cos (th T N) ^ 2)) by rw [Real.log_pow]; push_cast; ring, Real.exp_neg,
    Real.exp_log (by positivity)]

/-- `T = 1, 2`: exact value -/
theorem S_exact (T N : ℕ) (hT : 1 ≤ T) (hT2 : T ≤ 2) (hN : 1 ≤ N) :
    sineProduct T N = (4:ℝ) ^ (-(1:ℝ) / T) / Real.cos (th T N) ^ 2 := by
  obtain ⟨y, -, h⟩ := log_S_eq T N hT hN
  have hp : pT T = 0 := by
    obtain rfl | rfl : T = 1 ∨ T = 2 := by omega
    all_goals unfold pT; norm_num
  rw [hp, mul_zero, add_zero] at h
  rw [sec_form T N hT hN, ← h, ← Real.exp_log (S_pos T N hT hN), Real.log_exp]
  congr 1; ring

/-- lower bound, `N ≥ 3` -/
theorem S_lower (T N : ℕ) (hT : 1 ≤ T) (hN : 3 ≤ N) :
    (4:ℝ) ^ (-(1:ℝ) / T) / Real.cos (th T N) ^ 2 ≤ sineProduct T N := by
  obtain ⟨y, hy, h⟩ := log_S_eq T N hT (by omega)
  have h1 := G3_nonneg N hN y hy.1 hy.2
  have h2 := mul_nonneg (div_nonneg h1 (by norm_num : (0:ℝ) ≤ 6)) (pT_nonneg T hT).1
  rw [sec_form T N hT (by omega), ← Real.le_log_iff_exp_le (S_pos T N hT (by omega))]
  linarith

/-- upper bound -/
theorem S_upper (T N : ℕ) (hT : 1 ≤ T) (hN : 1 ≤ N) :
    sineProduct T N ≤ (4:ℝ) ^ (-(1:ℝ) / T) / Real.cos (th T N) ^ 2 * Real.exp (4 / N ^ 2) := by
  obtain ⟨y, hy, h⟩ := log_S_eq T N hT hN
  have h1 := (abs_le.1 (G3_abs N hN y hy.1)).2
  obtain ⟨p0, p1⟩ := pT_nonneg T hT
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have h2 : G3 (cc N) (nn N) (kk N) y / 6 * pT T ≤ 4 / N ^ 2 := by
    have e : (4:ℝ) / N ^ 2 = 48 / N ^ 2 / 6 * (1 / 2) := by ring
    rw [e]
    have a : (0:ℝ) ≤ 38 / N ^ 2 := by positivity
    have b : (38:ℝ) / N ^ 2 ≤ 48 / N ^ 2 := by gcongr; norm_num
    calc _ ≤ 38 / N ^ 2 / 6 * pT T := by gcongr
      _ ≤ 38 / N ^ 2 / 6 * (1 / 2) := by gcongr
      _ ≤ _ := by gcongr
  rw [sec_form T N hT hN, ← Real.exp_add, ← Real.log_le_iff_le_exp (S_pos T N hT hN)]
  linarith

/-- `S_N > 4^(-1/T)` for all `T, N ≥ 1` -/
theorem S_gt (T N : ℕ) (hT : 1 ≤ T) (hN : 1 ≤ N) : (4:ℝ) ^ (-(1:ℝ) / T) < sineProduct T N := by
  have hT' : (0:ℝ) < T := by exact_mod_cast hT
  have hl : 0 < Real.log 4 := Real.log_pos (by norm_num)
  rcases Nat.lt_or_ge N 3 with h | h
  · obtain rfl | rfl : N = 1 ∨ N = 2 := by omega
    · have : sineProduct T 1 = 1 := by simp [sineProduct]
      rw [this, rpow_eq, Real.exp_lt_one_iff]
      have : 0 < Real.log 4 / T := by positivity
      linarith
    · have : sineProduct T 2 = T / (T + 1) := by
        rw [sineProduct, if_neg (by decide)]; norm_num; field_simp
      rw [this, rpow_eq, Real.exp_neg, ← one_div, div_lt_div_iff₀ (Real.exp_pos _) (by positivity)]
      have h1 : 1 / (T:ℝ) + 1 ≤ Real.exp (1 / T) := Real.add_one_le_exp _
      have h2 : Real.exp (1 / T) < Real.exp (Real.log 4 / T) := by
        rw [Real.exp_lt_exp]; gcongr
        rw [Real.lt_log_iff_exp_lt (by norm_num)]
        linarith [Real.exp_one_lt_d9]
      have h3 := mul_lt_mul_of_pos_left (h1.trans_lt h2) hT'
      have h4 : (T:ℝ) * (1 / T + 1) = 1 + T := by field_simp
      linarith
  · refine lt_of_lt_of_le ?_ (S_lower T N hT h)
    rw [sec_form T N hT hN, rpow_eq, Real.exp_lt_exp]
    linarith [log_cos_neg T N hT hN]

/-! ### the next term -/

lemma w_hasDeriv (u : ℝ) (hs : Real.sin u ≠ 0) :
    HasDerivAt w ((Real.sin u * Real.cos u - u) / Real.sin u ^ 2) u := by
  refine ((hasDerivAt_id' u).fun_mul ((Real.hasDerivAt_cos u).fun_div (Real.hasDerivAt_sin u) hs)).congr_deriv ?_
  have h4 := Real.sin_sq_add_cos_sq u
  field_simp
  linear_combination (-u) * h4

lemma sin_pos' (u : ℝ) (h0 : 0 < u) (h1 : u ≤ π / 2) : 0 < Real.sin u :=
  Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])

lemma w_anti : AntitoneOn w (Set.Ioc 0 (π / 2)) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ioc _ _) ?_ ?_ ?_
  · exact fun u hu => (w_hasDeriv u (sin_pos' u hu.1 hu.2).ne').continuousAt.continuousWithinAt
  · exact fun u hu => by
      have hu := interior_subset hu
      exact (w_hasDeriv u (sin_pos' u hu.1 hu.2).ne').differentiableAt.differentiableWithinAt
  · intro u hu
    have hu := interior_subset hu
    have hs := sin_pos' u hu.1 hu.2
    rw [(w_hasDeriv u hs.ne').deriv]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
    nlinarith [Real.cos_le_one u, Real.sin_le hu.1.le]

lemma psi_mono : MonotoneOn ψ (Set.Ioc 0 (π / 2)) := by
  intro u hu v hv huv
  have h1 := w_anti hu hv huv
  have h2 := (w_bounds u hu.1 hu.2).2
  rw [psi_eq u (sin_pos' u hu.1 hu.2).ne', psi_eq v (sin_pos' v hv.1 hv.2).ne']
  have h3 : u ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ hu.1.le huv 2
  have h4 : (1 - w u) ^ 3 ≤ (1 - w v) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
  have h5 : (1 - w u) * u ^ 2 ≤ (1 - w v) * v ^ 2 :=
    mul_le_mul (by linarith) h3 (sq_nonneg _) (by linarith)
  linarith

/-- a primitive of `ψ` -/
noncomputable def Psi (u : ℝ) : ℝ := u * (u ^ 2 / Real.sin u ^ 2) - 3 * (u * w u)

lemma Psi_deriv (u : ℝ) (hs : Real.sin u ≠ 0) : HasDerivAt Psi (ψ u) u := by
  refine (((hasDerivAt_id' u).fun_mul (((hasDerivAt_id' u).fun_pow 2).fun_div
    ((Real.hasDerivAt_sin u).fun_pow 2) (pow_ne_zero 2 hs))).fun_sub
    (((hasDerivAt_id' u).fun_mul (w_hasDeriv u hs)).const_mul 3)).congr_deriv ?_
  unfold ψ w
  simp only [show 2 - 1 = 1 from rfl, pow_one, Nat.cast_ofNat]
  field_simp
  ring

lemma Psi_step (u v : ℝ) (h0 : 0 < u) (huv : u < v) (h1 : v ≤ π / 2) :
    (v - u) * ψ u ≤ Psi v - Psi u ∧ Psi v - Psi u ≤ (v - u) * ψ v := by
  have hd : ∀ x ∈ Set.Icc u v, HasDerivAt Psi (ψ x) x := fun x hx =>
    Psi_deriv x (sin_pos' x (h0.trans_le hx.1) (hx.2.trans h1)).ne'
  obtain ⟨c, hc, e⟩ := exists_hasDerivAt_eq_slope Psi ψ huv
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt) (fun x hx => hd x ⟨hx.1.le, hx.2.le⟩)
  have hvu : 0 < v - u := by linarith
  have e2 : Psi v - Psi u = (v - u) * ψ c := by rw [e]; field_simp
  have hu : u ∈ Set.Ioc 0 (π / 2) := ⟨h0, by linarith⟩
  have hv : v ∈ Set.Ioc 0 (π / 2) := ⟨by linarith, h1⟩
  have hc' : c ∈ Set.Ioc 0 (π / 2) := ⟨by linarith [hc.1], by linarith [hc.2]⟩
  rw [e2]
  exact ⟨mul_le_mul_of_nonneg_left (psi_mono hu hc' hc.1.le) hvu.le,
    mul_le_mul_of_nonneg_left (psi_mono hc' hv hc.2.le) hvu.le⟩

/-- the Riemann sum of `ψ` -/
lemma riemann (u h : ℝ) (hu : 0 < u) (hh : 0 < h) (k : ℕ) (hk : u + k * h ≤ π / 2) :
    |h * ∑ r ∈ range (k+1), ψ (u + r * h) - (Psi (u + k * h) - Psi u)| ≤ 18 * h := by
  have main : ∀ j ≤ k, Psi (u + j * h) - Psi u + h * ψ u ≤ h * ∑ r ∈ range (j+1), ψ (u + r * h) ∧
      h * ∑ r ∈ range (j+1), ψ (u + r * h) ≤ Psi (u + j * h) - Psi u + h * ψ (u + j * h) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      obtain ⟨a, b⟩ := ih (by omega)
      have hj' : ((j+1:ℕ):ℝ) ≤ k := by exact_mod_cast hj
      have hle : u + ((j+1:ℕ):ℝ) * h ≤ π / 2 := by nlinarith
      have e : u + ((j+1:ℕ):ℝ) * h - (u + j * h) = h := by push_cast; ring
      obtain ⟨c, d⟩ := Psi_step (u + j * h) (u + ((j+1:ℕ):ℝ) * h) (by positivity) (by linarith) hle
      rw [e] at c d
      rw [sum_range_succ, mul_add]
      constructor <;> linarith
  obtain ⟨a, b⟩ := main k le_rfl
  have hkh : 0 ≤ (k:ℝ) * h := by positivity
  have c := mul_le_mul_of_nonneg_left (abs_le.1 (psi_abs u hu (by linarith))).1 hh.le
  have d := mul_le_mul_of_nonneg_left (abs_le.1 (psi_abs (u + k * h) (by positivity) hk)).2 hh.le
  rw [abs_le]; constructor <;> linarith

lemma Psi_small (u : ℝ) (h0 : 0 < u) (h1 : u ≤ π / 2) : |Psi u| ≤ 6 * u := by
  have hs := sin_pos' u h0 h1
  obtain ⟨a1, a2⟩ := w_bounds u h0 h1
  have a3 : 0 ≤ u ^ 2 / Real.sin u ^ 2 := by positivity
  have a4 : u ^ 2 / Real.sin u ^ 2 ≤ 3 := by
    rw [← div_pow]
    have : u / Real.sin u ≤ π / 2 := by
      rw [div_le_iff₀ hs]
      have := Real.mul_le_sin h0.le h1
      calc u = π / 2 * (2 / π * u) := by field_simp
        _ ≤ _ := by gcongr
    calc (u / Real.sin u) ^ 2 ≤ (π / 2) ^ 2 := by gcongr
      _ ≤ 3 := by nlinarith [Real.pi_lt_d2, pi_pos]
  rw [show Psi u = u * (u ^ 2 / Real.sin u ^ 2 - 3 * w u) by unfold Psi; ring, abs_mul, abs_of_pos h0, mul_comm]
  gcongr
  rw [abs_le]; constructor <;> linarith

lemma Psi_top : Psi (π / 2) = π ^ 3 / 8 := by
  unfold Psi w; simp; ring

lemma cc_eq (N r : ℕ) : cc N r = cc N 0 + r := by
  induction r with
  | zero => simp
  | succ r ih => rw [cc_succ, ih]; push_cast; ring

/-- `y² G3(y) → π²/4` along `y_N ∈ [N, N+2]` -/
lemma G3_limit (y : ℕ → ℝ) (hy : ∀ N : ℕ, 1 ≤ N → y N ∈ Set.Icc (N:ℝ) (N+2)) :
    Tendsto (fun N => (y N) ^ 2 * G3 (cc N) (nn N) (kk N) (y N)) atTop (𝓝 (π ^ 2 / 4)) := by
  have hN1 : ∀ᶠ N : ℕ in atTop, 1 ≤ N := eventually_ge_atTop 1
  have ytop : Tendsto y atTop atTop :=
    tendsto_atTop_mono' _ (show ∀ᶠ N : ℕ in atTop, (N:ℝ) ≤ y N from hN1.mono fun N h => (hy N h).1)
      tendsto_natCast_atTop_atTop
  have yinv : Tendsto (fun N : ℕ => (y N)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp ytop
  have hratio : Tendsto (fun N : ℕ => (N:ℝ) / y N) atTop (𝓝 1) := by
    have h1 : Tendsto (fun N : ℕ => 1 - 2 * (y N)⁻¹) atTop (𝓝 1) := by simpa using (yinv.const_mul 2).const_sub 1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
    · filter_upwards [hN1] with N h
      have h0 : 0 < y N := lt_of_lt_of_le (by exact_mod_cast h) (hy N h).1
      rw [le_div_iff₀ h0, sub_mul, mul_assoc, inv_mul_cancel₀ h0.ne']
      linarith [(hy N h).2]
    · filter_upwards [hN1] with N h
      have h0 : 0 < y N := lt_of_lt_of_le (by exact_mod_cast h) (hy N h).1
      rw [div_le_one h0]; exact (hy N h).1
  have hPsi : Tendsto (fun N : ℕ => Psi (π / 2 * ((N:ℝ) / y N))) atTop (𝓝 (π ^ 3 / 8)) := by
    have hc := (Psi_deriv (π / 2) (by simp)).continuousAt.tendsto
    rw [Psi_top] at hc
    refine hc.comp ?_
    simpa using hratio.const_mul (π / 2)
  have hsum : Tendsto (fun N => π * (y N)⁻¹ * ∑ r ∈ range (nn N), ψ (π * cc N r / y N)) atTop (𝓝 (π ^ 3 / 8)) := by
    refine (tendsto_iff_of_dist ?_).2 hPsi
    have hb : Tendsto (fun N => 24 * π * (y N)⁻¹) atTop (𝓝 0) := by simpa using yinv.const_mul (24 * π)
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hb
    filter_upwards [hN1] with N h
    have h0 : 0 < y N := lt_of_lt_of_le (by exact_mod_cast h) (hy N h).1
    obtain ⟨k, hk⟩ : ∃ k, nn N = k + 1 := ⟨nn N - 1, by unfold nn; omega⟩
    have hh : 0 < π * (y N)⁻¹ := by positivity
    have harg : ∀ r, π * cc N r / y N = π * cc N 0 / y N + r * (π * (y N)⁻¹) := by
      intro r; rw [cc_eq]; field_simp
    have hlast : π * cc N 0 / y N + k * (π * (y N)⁻¹) = π / 2 * ((N:ℝ) / y N) := by
      rw [← harg, cc_last N k hk]; ring
    obtain ⟨a, b⟩ := arg_mem N 0 (by omega) (y N) (hy N h).1 h
    have hl := (arg_mem N k (by omega) (y N) (hy N h).1 h).2
    rw [harg] at hl
    have h1 := riemann _ _ a hh k hl
    have h2 := Psi_small _ a b
    have h3 : π * cc N 0 / y N ≤ π * (y N)⁻¹ := by
      rw [div_eq_mul_inv]; gcongr; nlinarith [cc_zero_le N, pi_pos]
    rw [hlast] at h1
    rw [Real.dist_eq, hk, sum_congr rfl fun r _ => by rw [harg r]]
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hk0 : Tendsto (fun N => 2 * kk N * (y N)⁻¹) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (by simpa using yinv.const_mul 2 : Tendsto (fun N => 2 * (y N)⁻¹) atTop (𝓝 0))
    all_goals
      filter_upwards [hN1] with N h
      have h0 : 0 < y N := lt_of_lt_of_le (by exact_mod_cast h) (hy N h).1
      obtain ⟨a, b⟩ := kk_mem N
    · positivity
    · gcongr; linarith
  have := (hsum.const_mul (2 / π)).sub hk0
  rw [show 2 / π * (π ^ 3 / 8) - 0 = π ^ 2 / 4 by field_simp; ring] at this
  refine this.congr' ?_
  filter_upwards [hN1] with N h
  have h0 : 0 < y N := lt_of_lt_of_le (by exact_mod_cast h) (hy N h).1
  unfold G3
  field_simp

/-- `(-2 log cos x) / x² → 1` as `x → 0` -/
lemma log_cos_limit (x : ℕ → ℝ) (hx : Tendsto x atTop (𝓝 0)) (hx0 : ∀ N, 0 < x N) :
    Tendsto (fun N => (-2 * Real.log (Real.cos (x N))) / x N ^ 2) atTop (𝓝 1) := by
  have hcos : Tendsto (fun N => Real.cos (x N)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_cos.tendsto 0).comp hx
  have hpos : ∀ᶠ N in atTop, 0 < Real.cos (x N) := hcos.eventually (lt_mem_nhds one_pos)
  have hsinc : Tendsto (fun N => Real.sin (x N) / x N) atTop (𝓝 1) := by
    have h := (Real.hasDerivAt_sin 0).tendsto_slope_zero
    simp only [zero_add, Real.sin_zero, sub_zero, Real.cos_zero, smul_eq_mul] at h
    have h2 : Tendsto x atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨hx, Eventually.of_forall fun N => (hx0 N).ne'⟩
    refine (h.comp h2).congr fun N => ?_
    simp only [Function.comp]; field_simp
  -- `sin² ≤ -log (cos²) ≤ sin² / cos²`
  have lo := hsinc.pow 2
  have hi := (hsinc.pow 2).div (hcos.pow 2) (by norm_num)
  simp only [one_pow, div_one] at lo hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi ?_ ?_
  all_goals
    filter_upwards [hpos] with N hc
    have h0 := hx0 N
    have hsq := Real.sin_sq_add_cos_sq (x N)
    have e : -2 * Real.log (Real.cos (x N)) = -Real.log (Real.cos (x N) ^ 2) := by
      rw [Real.log_pow]; push_cast; ring
    rw [e]
  · rw [div_pow]; gcongr
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < Real.cos (x N) ^ 2)]
  · simp only [Pi.div_apply]
    rw [div_pow, div_right_comm]; gcongr
    have := Real.one_sub_inv_le_log_of_pos (by positivity : 0 < Real.cos (x N) ^ 2)
    have e2 : Real.sin (x N) ^ 2 / Real.cos (x N) ^ 2 = (Real.cos (x N) ^ 2)⁻¹ - 1 := by
      field_simp; linarith
    rw [e2]; linarith

/-- the second term of the asymptotic expansion -/
theorem S_asymptotic (T : ℕ) (hT : 1 ≤ T) :
    Tendsto (fun N : ℕ => ((T:ℝ) * N + 2) ^ 2 * ((4:ℝ) ^ ((1:ℝ) / T) * sineProduct T N - 1)) atTop
      (𝓝 (π ^ 2 * (T + 1) * (T + 2) / (6 * T))) := by
  have hT' : (0:ℝ) < T := by exact_mod_cast hT
  have hN1 : ∀ᶠ N : ℕ in atTop, 1 ≤ N := eventually_ge_atTop 1
  choose! y hy using fun (N : ℕ) (h : 1 ≤ N) => log_S_eq T N hT h
  have hMtop : Tendsto (fun N : ℕ => (T:ℝ) * N + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop hT')
  have hMinv : Tendsto (fun N : ℕ => ((T:ℝ) * N + 2)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hMtop
  have hth : Tendsto (fun N => th T N) atTop (𝓝 0) := by
    simpa [th, div_eq_mul_inv] using hMinv.const_mul π
  have ytop : Tendsto y atTop atTop :=
    tendsto_atTop_mono' _ (show ∀ᶠ N : ℕ in atTop, (N:ℝ) ≤ y N from hN1.mono fun N h => (hy N h).1.1)
      tendsto_natCast_atTop_atTop
  have yinv : Tendsto (fun N => (y N)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp ytop
  -- M / y → T
  have hMy : Tendsto (fun N : ℕ => ((T:ℝ) * N + 2) / y N) atTop (𝓝 T) := by
    have lo : Tendsto (fun N : ℕ => (T:ℝ) - 2 * T * (y N)⁻¹) atTop (𝓝 T) := by
      simpa using (yinv.const_mul (2 * (T:ℝ))).const_sub (T:ℝ)
    have hi : Tendsto (fun N : ℕ => (T:ℝ) + 2 * (y N)⁻¹) atTop (𝓝 T) := by
      simpa using (yinv.const_mul 2).const_add (T:ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi ?_ ?_
    all_goals
      filter_upwards [hN1] with N h
      have h1 := (hy N h).1
      have h0 : 0 < y N := lt_of_lt_of_le (by exact_mod_cast h) h1.1
    · rw [le_div_iff₀ h0, sub_mul, mul_assoc, inv_mul_cancel₀ h0.ne']
      nlinarith [h1.2]
    · rw [div_le_iff₀ h0, add_mul, mul_assoc, inv_mul_cancel₀ h0.ne']
      nlinarith [h1.1]
  have hG := G3_limit y fun (N : ℕ) h => (hy N h).1
  have hL := log_cos_limit (fun N => th T N) hth (th_pos T)
  -- the logarithm
  set E : ℕ → ℝ := fun N => Real.log (sineProduct T N) + Real.log 4 / T with hE
  have hE1 : Tendsto (fun N : ℕ => ((T:ℝ) * N + 2) ^ 2 * E N) atTop (𝓝 (π ^ 2 * (T + 1) * (T + 2) / (6 * T))) := by
    have := (hL.const_mul (π ^ 2)).add (((hMy.pow 2).mul hG).mul_const (pT T / 6))
    have e : π ^ 2 * 1 + (T:ℝ) ^ 2 * (π ^ 2 / 4) * (pT T / 6) = π ^ 2 * (T + 1) * (T + 2) / (6 * T) := by
      unfold pT; field_simp; ring
    rw [e] at this
    refine this.congr' ?_
    filter_upwards [hN1] with N h
    have h0 : 0 < y N := lt_of_lt_of_le (by exact_mod_cast h) (hy N h).1.1
    have hM := M_pos T N
    simp only [hE]
    rw [(hy N h).2]
    unfold th
    field_simp
  have hE0 : Tendsto E atTop (𝓝 0) := by
    have := (hE1.mul (hMinv.pow 2))
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at this
    refine this.congr fun N => ?_
    have hM := M_pos T N
    field_simp
  have hhi := hE1.add (hE1.mul hE0)
  rw [mul_zero, add_zero] at hhi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hE1 hhi ?_ ?_
  all_goals
    filter_upwards [hN1, hE0.eventually (Metric.ball_mem_nhds 0 one_pos)] with N h hb
    have hexp : (4:ℝ) ^ ((1:ℝ) / T) * sineProduct T N = Real.exp (E N) := by
      change _ = Real.exp (Real.log (sineProduct T N) + Real.log 4 / T)
      rw [add_comm, Real.exp_add, Real.exp_log (S_pos T N hT h), Real.rpow_def_of_pos (by norm_num)]
      congr 2; ring
    rw [hexp]
  · gcongr
    linarith [Real.add_one_le_exp (E N)]
  · have hb' : |E N| ≤ 1 := by simpa [Real.dist_eq] using (Metric.mem_ball.1 hb).le
    have h2 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le hb')).2
    calc _ ≤ ((T:ℝ) * N + 2) ^ 2 * (E N + E N ^ 2) := by gcongr; linarith
      _ = _ := by ring

/-! ## The theorems -/

theorem boundaryValue : Statements.BoundaryValue := boundary_value

theorem boundaryNorm : Statements.BoundaryNorm := fun T N hT hN =>
  ⟨boundary_norm T N hT hN, S_pos T N hT hN⟩

theorem aboveLimit : Statements.AboveLimit := fun T N hT hN => by
  rw [(boundaryNorm T N hT hN).1]; exact S_gt T N hT hN

theorem exactSmallT : Statements.ExactSmallT := fun T N hT hT2 hN => by
  rw [(boundaryNorm T N hT hN).1]; exact S_exact T N hT hT2 hN

theorem lowerBound : Statements.LowerBound := fun T N hT hN => by
  rw [(boundaryNorm T N hT (by omega)).1]; exact S_lower T N hT hN

theorem upperBound : Statements.UpperBound := fun T N hT hN => by
  rw [(boundaryNorm T N hT hN).1]; exact S_upper T N hT hN

theorem nextTerm : Statements.NextTerm := fun T hT => by
  refine (S_asymptotic T hT).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [(boundaryNorm T N hT hN).1]

theorem limit : Statements.Limit := fun T hT => by
  have hT' : (0:ℝ) < T := by exact_mod_cast hT
  have hM : Tendsto (fun N : ℕ => ((T:ℝ) * N + 2)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop hT'))
  have h := ((((nextTerm T hT).mul (hM.pow 2)).add_const 1).const_mul ((4:ℝ) ^ (-(1:ℝ) / T)))
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add, mul_one] at h
  refine h.congr fun N => ?_
  have hM0 := (M_pos T N).ne'
  have e : (4:ℝ) ^ (-(1:ℝ) / T) * (4:ℝ) ^ ((1:ℝ) / T) = 1 := by
    rw [← Real.rpow_add (by norm_num), neg_div, neg_add_cancel, Real.rpow_zero]
  have e2 : ∀ x : ℝ, ((T:ℝ) * N + 2) ^ 2 * x * ((T:ℝ) * N + 2)⁻¹ ^ 2 = x := fun x => by field_simp
  rw [e2]
  linear_combination (tSymmEvalAtRoot T (tSymmExtPolynomial T N)) * e

end FoldSymmetric

#print axioms FoldSymmetric.boundaryValue
#print axioms FoldSymmetric.boundaryNorm
#print axioms FoldSymmetric.limit
#print axioms FoldSymmetric.aboveLimit
#print axioms FoldSymmetric.exactSmallT
#print axioms FoldSymmetric.lowerBound
#print axioms FoldSymmetric.upperBound
#print axioms FoldSymmetric.nextTerm
