import Mathlib

/-!
# The expansion of the generalized-Euler-constant function envelopes its value

X.-S. Ma and C.-P. Chen, J. Inequal. Appl. 2018:147, Conjecture 3.1, and
A. Xu, J. Inequal. Appl. 2019:198, Theorem 3.1 and the conjecture in Remark 3.2.

The proof uses no integrals: the coefficients alternate in sign, and the remainders of the Taylor
polynomials of `ln(1+t)` and of `(1+t)^(-k)` have a known sign for all `t > 0`.
-/

open Finset

namespace SomosEnvelope

/-- log(1+t) minus its Taylor polynomial of degree n has the sign (-1)^n, for t > 0. -/
lemma log_sign (n : ℕ) {t : ℝ} (ht : 0 < t) :
    0 < (-1) ^ n * (Real.log (1 + t) - ∑ r ∈ range n, (-1) ^ r * t ^ (r + 1) / (r + 1)) := by
  let f : ℝ → ℝ := fun t => (-1) ^ n * (Real.log (1 + t) - ∑ r ∈ range n, (-1) ^ r * t ^ (r + 1) / (r + 1))
  have hd : ∀ s : ℝ, 0 ≤ s → HasDerivAt f (s ^ n / (1 + s)) s := by
    intro s hs
    have h1 : HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 / (1 + s)) s := by
      have := ((hasDerivAt_id s).const_add 1).log (by simp; positivity)
      simpa using this
    have h2 : HasDerivAt (fun t : ℝ => ∑ r ∈ range n, (-1) ^ r * t ^ (r + 1) / ((r : ℝ) + 1))
        (∑ r ∈ range n, (-s) ^ r) s := by
      apply HasDerivAt.fun_sum
      intro r _
      have h := (((hasDerivAt_pow (r + 1) s).const_mul ((-1 : ℝ) ^ r)).div_const ((r : ℝ) + 1))
      refine h.congr_deriv ?_
      have : (r : ℝ) + 1 ≠ 0 := by positivity
      rw [neg_pow s, Nat.add_sub_cancel]
      push_cast
      field_simp
    refine ((h1.sub h2).const_mul ((-1 : ℝ) ^ n)).congr_deriv ?_
    have hg := mul_neg_geom_sum (-s) n
    have h3 : (1 + s) ≠ 0 := by positivity
    have h4 : ∑ r ∈ range n, (-s) ^ r = (1 - (-s) ^ n) / (1 + s) := by
      rw [eq_div_iff h3]; linarith
    rw [h4, ← sub_div, mul_div_assoc']
    congr 1
    rw [neg_pow s]
    have : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
    linear_combination (s ^ n) * this
  have hm : StrictMonoOn f (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    · intro s hs; exact (hd s hs).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      have hs' : 0 < s := hs
      rw [(hd s hs'.le).deriv]; positivity
  have h := hm (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht.le) ht
  have h0 : f 0 = 0 := by simp [f]
  rw [h0] at h
  exact h

lemma mul_trunc (k n : ℕ) (t : ℝ) :
    (1 + t) * ∑ r ∈ range n, (-1) ^ r * ((k + 1 + r).choose r : ℝ) * t ^ r
      = ∑ r ∈ range n, (-1) ^ r * ((k + r).choose r : ℝ) * t ^ r
        - (-1) ^ n * (((k + 1 + n).choose n : ℝ) - (k + n).choose n) * t ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, mul_add, ih]
    have h : ((k + 1 + (n + 1)).choose (n + 1) : ℝ)
        = (k + 1 + n).choose n + (k + (n + 1)).choose (n + 1) := by
      rw [show k + 1 + (n + 1) = (k + 1 + n) + 1 by ring, Nat.choose_succ_succ,
        show k + (n + 1) = k + 1 + n by ring]
      push_cast; ring
    rw [h]; ring

/-- (1+t)^(-k-1) minus its Taylor polynomial has the sign (-1)^n or is 0, for t > 0. -/
lemma binom_sign (k n : ℕ) {t : ℝ} (ht : 0 < t) :
    0 ≤ (-1) ^ n * (1 / (1 + t) ^ (k + 1)
      - ∑ r ∈ range n, (-1) ^ r * ((k + r).choose r : ℝ) * t ^ r) := by
  have h1 : 0 < 1 + t := by positivity
  have hsq : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
  induction k with
  | zero =>
    have hg := mul_neg_geom_sum (-t) n
    have h4 : ∑ r ∈ range n, (-1) ^ r * ((0 + r).choose r : ℝ) * t ^ r
        = (1 - (-t) ^ n) / (1 + t) := by
      rw [eq_div_iff h1.ne', ← sub_neg_eq_add 1 t, ← hg, mul_comm]
      congr 1
      apply sum_congr rfl; intro r _
      rw [neg_pow t]; simp
    rw [h4]
    have : (-1) ^ n * (1 / (1 + t) ^ (0 + 1) - (1 - (-t) ^ n) / (1 + t)) = t ^ n / (1 + t) := by
      rw [neg_pow t]; field_simp; linear_combination ((1 + t) * t ^ n) * hsq
    rw [this]; positivity
  | succ k ih =>
    have hc : ((k + n).choose n : ℝ) ≤ (k + 1 + n).choose n := by
      exact_mod_cast Nat.choose_le_choose n (by omega)
    refine nonneg_of_mul_nonneg_right (a := 1 + t) ?_ h1
    have e : (1 + t) * ((-1) ^ n * (1 / (1 + t) ^ (k + 1 + 1)
        - ∑ r ∈ range n, (-1) ^ r * ((k + 1 + r).choose r : ℝ) * t ^ r))
        = (-1) ^ n * (1 / (1 + t) ^ (k + 1) - ∑ r ∈ range n, (-1) ^ r * ((k + r).choose r : ℝ) * t ^ r)
          + (((k + 1 + n).choose n : ℝ) - (k + n).choose n) * t ^ n := by
      have h5 : (1 + t) * (1 / (1 + t) ^ (k + 1 + 1)) = 1 / (1 + t) ^ (k + 1) := by
        rw [pow_succ (1 + t) (k + 1)]; field_simp
      have h6 := mul_trunc k n t
      linear_combination ((-1) ^ n) * h5 - ((-1) ^ n) * h6
        + (((k + 1 + n).choose n : ℝ) - (k + n).choose n) * t ^ n * hsq
    rw [e]
    have := mul_nonneg (sub_nonneg.2 hc) (pow_nonneg ht.le n)
    linarith

/-- `1/y - ln((y+1)/y) - sum_{2 <= j < M} (-1)^j / (j y^j)`. -/
noncomputable def phi (M : ℕ) (y : ℝ) : ℝ :=
  1 / y - Real.log ((y + 1) / y) - ∑ j ∈ Ico 2 M, (-1) ^ j / (j * y ^ j)

/-- The function that is expanded: `R_M(x) = sum_{i >= 0} z^i phi_M(x + i)`. -/
noncomputable def R (z : ℝ) (M : ℕ) (x : ℝ) : ℝ := ∑' i : ℕ, z ^ i * phi M (x + i)

/-- The recursion for the coefficients `a_M, a_(M+1), ...`. -/
def IsCoeff (z : ℝ) (M : ℕ) (a : ℕ → ℝ) : Prop :=
  ∀ j, M ≤ j → a j - z * ∑ k ∈ Icc M j, (-1) ^ (j - k) * ((j - 1).choose (j - k) : ℝ) * a k
    = (-1) ^ j / j

/-- The partial sum `S_J(x) = a_M/x^M + ... + a_J/x^J` (it is 0 for `J < M`). -/
noncomputable def S (a : ℕ → ℝ) (M J : ℕ) (x : ℝ) : ℝ := ∑ j ∈ Icc M J, a j / x ^ j

lemma neg_one_sq (n : ℕ) : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp

/-- The coefficients alternate in sign. -/
theorem coeff_sign {z : ℝ} (h0 : 0 < z) (h1 : z < 1) {M : ℕ} (hM : 1 ≤ M) {a : ℕ → ℝ}
    (ha : IsCoeff z M a) (j : ℕ) (hj : M ≤ j) : 0 < (-1) ^ j * a j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    have h := ha j hj
    rw [← Finset.sum_Ico_add_eq_sum_Icc hj] at h
    simp only [Nat.sub_self, pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul] at h
    have hs : 0 ≤ (-1) ^ j * ∑ k ∈ Ico M j, (-1) ^ (j - k) * ((j - 1).choose (j - k) : ℝ) * a k := by
      rw [mul_sum]
      apply sum_nonneg
      intro k hk
      obtain ⟨hk1, hk2⟩ := mem_Ico.1 hk
      have hp := ih k hk2 hk1
      have e : (-1 : ℝ) ^ j * (-1) ^ (j - k) = (-1) ^ k := by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk2.le
        rw [Nat.add_sub_cancel_left, pow_add, mul_assoc, neg_one_sq, mul_one]
      calc (0 : ℝ) ≤ ((j - 1).choose (j - k) : ℝ) * ((-1) ^ k * a k) := by positivity
        _ = _ := by rw [← e]; ring
    have hj0 : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
    have hsq := neg_one_sq j
    have e : (1 - z) * ((-1) ^ j * a j) = 1 / j
        + z * ((-1) ^ j * ∑ k ∈ Ico M j, (-1) ^ (j - k) * ((j - 1).choose (j - k) : ℝ) * a k) := by
      have : (-1 : ℝ) ^ j * ((-1) ^ j / j) = 1 / j := by rw [← mul_div_assoc, hsq]
      rw [← this, ← h]; ring
    have : 0 < (1 - z) * ((-1) ^ j * a j) := by rw [e]; positivity
    exact (mul_pos_iff_of_pos_left (by linarith)).1 this

/-- The remainder of `1/(y+1)^k` in powers of `1/y`. -/
lemma rem_sign {k J : ℕ} (hk : 1 ≤ k) (hJ : k ≤ J) {y : ℝ} (hy : 0 < y) :
    0 ≤ (-1) ^ (J + 1 - k) * (1 / (y + 1) ^ k
      - ∑ j ∈ Icc k J, (-1) ^ (j - k) * ((j - 1).choose (j - k) : ℝ) / y ^ j) := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hJ
  have h := binom_sign p (d + 1) (t := 1 / y) (by positivity)
  have h2 := mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / y ^ (p + 1)) h
  have hI : Icc (p + 1) (p + 1 + d) = Ico (p + 1) (p + 1 + d + 1) := by
    ext; simp only [mem_Icc, mem_Ico]; omega
  rw [show p + 1 + d + 1 - (p + 1) = d + 1 by omega, hI, sum_Ico_eq_sum_range,
    show p + 1 + d + 1 - (p + 1) = d + 1 by omega]
  have e1 : 1 / (y + 1) ^ (p + 1) = 1 / y ^ (p + 1) * (1 / (1 + 1 / y) ^ (p + 1)) := by
    rw [one_div_mul_one_div, ← mul_pow]
    congr 2
    field_simp
  have e2 : ∑ r ∈ range (d + 1), (-1 : ℝ) ^ (p + 1 + r - (p + 1))
        * ((p + 1 + r - 1).choose (p + 1 + r - (p + 1)) : ℝ) / y ^ (p + 1 + r)
      = 1 / y ^ (p + 1) * ∑ r ∈ range (d + 1), (-1) ^ r * ((p + r).choose r : ℝ) * (1 / y) ^ r := by
    rw [mul_sum]
    apply sum_congr rfl
    intro r _
    rw [show p + 1 + r - (p + 1) = r by omega, show p + 1 + r - 1 = p + r by omega, pow_add y,
      one_div_pow]
    field_simp
  rw [e1, e2, ← mul_sub, mul_left_comm]
  exact h2

lemma log_sign' {J : ℕ} (hJ : 1 ≤ J) {y : ℝ} (hy : 0 < y) :
    0 < (-1) ^ (J + 1) * (1 / y - Real.log ((y + 1) / y)
      - ∑ j ∈ Icc 2 J, (-1) ^ j / (j * y ^ j)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hJ
  have h := log_sign (d + 1) (t := 1 / y) (by positivity)
  have e1 : 1 + 1 / y = (y + 1) / y := by field_simp
  have hI : Icc 2 (d + 1) = Ico 2 (d + 2) := by ext; simp only [mem_Icc, mem_Ico]; omega
  rw [e1, sum_range_succ'] at h
  rw [hI, sum_Ico_eq_sum_range, show d + 2 - 2 = d by omega]
  have e2 : ∑ k ∈ range d, (-1 : ℝ) ^ (2 + k) / ((2 + k : ℕ) * y ^ (2 + k))
      = - ∑ k ∈ range d, (-1) ^ (k + 1) * (1 / y) ^ (k + 1 + 1) / ((k + 1 : ℕ) + 1) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro k _
    rw [one_div_pow, show 2 + k = k + 1 + 1 by ring, pow_succ (-1 : ℝ) (k + 1)]
    push_cast; field_simp
  rw [e2, pow_succ]
  convert h using 1
  simp; ring


/-- The key step: `phi_M(y)` against `S_J(y) - z S_J(y+1)`. -/
lemma step_sign {z : ℝ} (h0 : 0 < z) (h1 : z < 1) {M : ℕ} (hM : 2 ≤ M) {a : ℕ → ℝ}
    (ha : IsCoeff z M a) {J : ℕ} (hJ : M ≤ J + 1) {y : ℝ} (hy : 0 < y) :
    0 < (-1) ^ (J + 1) * (phi M y - (S a M J y - z * S a M J (y + 1))) := by
  have hlog := log_sign' (J := J) (by omega) hy
  have hrem : 0 ≤ ∑ k ∈ Icc M J, (-1) ^ (J + 1) * (a k * (1 / (y + 1) ^ k
      - ∑ j ∈ Icc k J, (-1) ^ (j - k) * ((j - 1).choose (j - k) : ℝ) / y ^ j)) := by
    apply sum_nonneg
    intro k hk
    obtain ⟨hk1, hk2⟩ := mem_Icc.1 hk
    have p1 := (coeff_sign h0 h1 (by omega) ha k hk1).le
    have p2 := rem_sign (k := k) (J := J) (by omega) hk2 hy
    have e : (-1 : ℝ) ^ (J + 1) = (-1) ^ k * (-1) ^ (J + 1 - k) := by
      rw [← pow_add]; congr 1; omega
    rw [e]
    calc (0 : ℝ) ≤ _ := mul_nonneg p1 p2
      _ = _ := by ring
  have hswap : ∑ k ∈ Icc M J, a k * ∑ j ∈ Icc k J, (-1) ^ (j - k) * ((j - 1).choose (j - k) : ℝ) / y ^ j
      = ∑ j ∈ Icc M J, (∑ k ∈ Icc M j, (-1) ^ (j - k) * ((j - 1).choose (j - k) : ℝ) * a k) / y ^ j := by
    simp_rw [mul_sum, sum_div]
    rw [sum_comm' (t' := Icc M J) (s' := fun j => Icc M j)]
    · apply sum_congr rfl; intro j _; apply sum_congr rfl; intro k _; ring
    · intro k j; simp only [mem_Icc]; omega
  have hmain : S a M J y - z * S a M J (y + 1) = ∑ j ∈ Icc M J, (-1) ^ j / (j * y ^ j)
      - z * ∑ k ∈ Icc M J, a k * (1 / (y + 1) ^ k
      - ∑ j ∈ Icc k J, (-1) ^ (j - k) * ((j - 1).choose (j - k) : ℝ) / y ^ j) := by
    have e1 : ∑ j ∈ Icc M J, (-1 : ℝ) ^ j / (j * y ^ j)
        = S a M J y - z * ∑ j ∈ Icc M J,
          (∑ k ∈ Icc M j, (-1) ^ (j - k) * ((j - 1).choose (j - k) : ℝ) * a k) / y ^ j := by
      rw [S, mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl
      intro j hj
      rw [← div_div, ← ha j (mem_Icc.1 hj).1]; ring
    rw [e1, ← hswap]
    simp_rw [mul_sub, sum_sub_distrib, S]
    simp_rw [mul_one_div]
    ring
  have hsplit : ∑ j ∈ Icc 2 J, (-1 : ℝ) ^ j / (j * y ^ j)
      = ∑ j ∈ Ico 2 M, (-1) ^ j / (j * y ^ j) + ∑ j ∈ Icc M J, (-1) ^ j / (j * y ^ j) := by
    have i1 : Icc 2 J = Ico 2 (J + 1) := by ext; simp only [mem_Icc, mem_Ico]; omega
    have i2 : Icc M J = Ico M (J + 1) := by ext; simp only [mem_Icc, mem_Ico]; omega
    rw [i1, i2, sum_Ico_consecutive _ hM hJ]
  rw [← mul_sum] at hrem
  have : (-1) ^ (J + 1) * (phi M y - (S a M J y - z * S a M J (y + 1)))
      = (-1) ^ (J + 1) * (1 / y - Real.log ((y + 1) / y) - ∑ j ∈ Icc 2 J, (-1) ^ j / (j * y ^ j))
        + z * ((-1) ^ (J + 1) * ∑ k ∈ Icc M J, a k * (1 / (y + 1) ^ k
          - ∑ j ∈ Icc k J, (-1) ^ (j - k) * ((j - 1).choose (j - k) : ℝ) / y ^ j)) := by
    rw [hmain, hsplit, phi]; ring
  rw [this]
  have := mul_nonneg h0.le hrem
  linarith

lemma phi_abs_le {M : ℕ} (hM : 2 ≤ M) {y : ℝ} (hy : 0 < y) : |phi M y| ≤ 1 / y ^ M := by
  have e : ∀ J, M ≤ J + 1 → ∑ j ∈ Icc 2 J, (-1 : ℝ) ^ j / (j * y ^ j)
      = ∑ j ∈ Ico 2 M, (-1) ^ j / (j * y ^ j) + ∑ j ∈ Icc M J, (-1) ^ j / (j * y ^ j) := by
    intro J hJ
    have i1 : Icc 2 J = Ico 2 (J + 1) := by ext; simp only [mem_Icc, mem_Ico]; omega
    have i2 : Icc M J = Ico M (J + 1) := by ext; simp only [mem_Icc, mem_Ico]; omega
    rw [i1, i2, sum_Ico_consecutive _ hM hJ]
  have h1 := log_sign' (J := M - 1) (by omega) hy
  have h2 := log_sign' (J := M) (by omega) hy
  rw [e _ (by omega), show Icc M (M - 1) = ∅ from Icc_eq_empty (by omega), sum_empty, add_zero,
    show M - 1 + 1 = M by omega] at h1
  rw [e _ (by omega), Icc_self, sum_singleton, ← sub_sub, pow_succ] at h2
  change 0 < (-1) ^ M * phi M y at h1
  change 0 < (-1) ^ M * -1 * (phi M y - _) at h2
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
  have hsq := neg_one_sq M
  have h3 : (-1) ^ M * phi M y < 1 / (M * y ^ M) := by
    have : (-1 : ℝ) ^ M * ((-1) ^ M / (M * y ^ M)) = 1 / (M * y ^ M) := by
      rw [← mul_div_assoc, hsq]
    linarith
  have h4 : 1 / (M * y ^ M) ≤ 1 / y ^ M := by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith [pow_pos hy M]
  have h5 : |phi M y| = (-1) ^ M * phi M y := by
    rw [← abs_of_pos h1, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [h5]; linarith

/-- The series that defines `R` converges. -/
theorem summable_R {z : ℝ} (h0 : 0 < z) (h1 : z < 1) {M : ℕ} (hM : 2 ≤ M) {x : ℝ} (hx : 0 < x) :
    Summable (fun i : ℕ => z ^ i * phi M (x + i)) := by
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one h0.le h1).mul_right (1 / x ^ M)) ?_
  intro i
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos h0 i)]
  apply mul_le_mul_of_nonneg_left _ (pow_pos h0 i).le
  refine (phi_abs_le hM (by positivity)).trans ?_
  apply one_div_le_one_div_of_le (by positivity)
  gcongr; linarith

lemma summable_S {z : ℝ} (h0 : 0 < z) (h1 : z < 1) (a : ℕ → ℝ) (M J : ℕ) {x : ℝ} (hx : 0 < x) :
    Summable (fun i : ℕ => z ^ i * S a M J (x + i)) := by
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one h0.le h1).mul_right (∑ j ∈ Icc M J, |a j| / x ^ j)) ?_
  intro i
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos h0 i)]
  apply mul_le_mul_of_nonneg_left _ (pow_pos h0 i).le
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro j _
  rw [abs_div, abs_of_pos (by positivity : 0 < (x + i) ^ j)]
  gcongr; linarith

/-- The sign of the error: `S_J > R` for even `J` and `S_J < R` for odd `J`. -/
theorem envelope_sign {z : ℝ} (h0 : 0 < z) (h1 : z < 1) {M : ℕ} (hM : 2 ≤ M) {a : ℕ → ℝ}
    (ha : IsCoeff z M a) {J : ℕ} (hJ : M ≤ J + 1) {x : ℝ} (hx : 0 < x) :
    0 < (-1) ^ (J + 1) * (R z M x - S a M J x) := by
  have s1 := summable_R h0 h1 hM hx
  have s2 := summable_S h0 h1 a M J hx
  have s3 : Summable (fun i : ℕ => z ^ (i + 1) * S a M J (x + (i + 1 : ℕ))) :=
    (summable_nat_add_iff (f := fun i : ℕ => z ^ i * S a M J (x + i)) 1).2 s2
  have t2 := s2.tsum_eq_zero_add
  simp only [pow_zero, one_mul, Nat.cast_zero, add_zero] at t2
  have h4 : HasSum (fun i : ℕ => z ^ i * S a M J (x + i)
      - z ^ (i + 1) * S a M J (x + (i + 1 : ℕ))) (S a M J x) := by
    have := s2.hasSum.sub s3.hasSum
    rwa [t2, add_sub_cancel_right] at this
  have h5 := (s1.hasSum.sub h4).mul_left ((-1) ^ (J + 1))
  have hpos : ∀ i : ℕ, 0 < (-1) ^ (J + 1) * (z ^ i * phi M (x + i)
      - (z ^ i * S a M J (x + i) - z ^ (i + 1) * S a M J (x + (i + 1 : ℕ)))) := by
    intro i
    have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have h6 := mul_pos (pow_pos h0 i) (step_sign h0 h1 hM ha hJ (y := x + i) (by positivity))
    have e : x + ((i + 1 : ℕ) : ℝ) = x + i + 1 := by push_cast; ring
    rw [e, pow_succ z i]
    refine lt_of_lt_of_eq h6 ?_
    ring
  rw [R, ← h5.tsum_eq]
  exact h5.summable.tsum_pos (fun i => (hpos i).le) 0 (hpos 0)

/-- **The envelope theorem.** For `0 < z < 1`, `M >= 2`, `x > 0` and `J >= M - 1` the error
`R_M(x) - S_J(x)` has the sign of the first omitted term and is smaller than it. -/
theorem envelope {z : ℝ} (h0 : 0 < z) (h1 : z < 1) {M : ℕ} (hM : 2 ≤ M) {a : ℕ → ℝ}
    (ha : IsCoeff z M a) {J : ℕ} (hJ : M ≤ J + 1) {x : ℝ} (hx : 0 < x) :
    0 < (-1) ^ (J + 1) * (R z M x - S a M J x) ∧
      |R z M x - S a M J x| < |a (J + 1)| / x ^ (J + 1) := by
  have p1 := envelope_sign h0 h1 hM ha hJ hx
  have p2 := envelope_sign h0 h1 hM ha (J := J + 1) (by omega) hx
  have p3 := coeff_sign h0 h1 (by omega) ha (J + 1) hJ
  have e : S a M (J + 1) x = S a M J x + a (J + 1) / x ^ (J + 1) := by
    rw [S, sum_Icc_succ_top hJ, S]
  have ab : ∀ r : ℝ, 0 < (-1) ^ (J + 1) * r → |r| = (-1) ^ (J + 1) * r := by
    intro r hr
    rw [← abs_of_pos hr, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  refine ⟨p1, ?_⟩
  rw [ab _ p1, ab _ p3, mul_div_assoc]
  rw [e, pow_succ] at p2
  linarith

/-! ## The coefficients exist and are unique -/

/-- The coefficients, computed one after the other. -/
noncomputable def coeff (z : ℝ) (M : ℕ) : ℕ → ℝ
  | j => ((-1) ^ j / j + z * ∑ k : Fin j, if M ≤ k.val then
      (-1) ^ (j - k.val) * ((j - 1).choose (j - k.val) : ℝ) * coeff z M k.val else 0) / (1 - z)

lemma isCoeff_iff {z : ℝ} (h1 : z < 1) {M : ℕ} {a : ℕ → ℝ} :
    IsCoeff z M a ↔ ∀ j, M ≤ j → a j = ((-1) ^ j / j
      + z * ∑ k ∈ Ico M j, (-1) ^ (j - k) * ((j - 1).choose (j - k) : ℝ) * a k) / (1 - z) := by
  have hz : 1 - z ≠ 0 := by linarith
  refine forall₂_congr fun j hj => ?_
  rw [← Finset.sum_Ico_add_eq_sum_Icc hj, eq_div_iff hz]
  simp only [Nat.sub_self, pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul]
  constructor <;> intro h <;> linarith

theorem isCoeff_coeff {z : ℝ} (h1 : z < 1) (M : ℕ) : IsCoeff z M (coeff z M) := by
  rw [isCoeff_iff h1]
  intro j _
  conv_lhs => rw [coeff]
  congr 3
  rw [Fin.sum_univ_eq_sum_range (fun k => if M ≤ k then
      (-1) ^ (j - k) * ((j - 1).choose (j - k) : ℝ) * coeff z M k else 0) j, ← sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext k; simp only [mem_filter, mem_range, mem_Ico]; omega

theorem isCoeff_unique {z : ℝ} (h1 : z < 1) {M : ℕ} {a b : ℕ → ℝ} (ha : IsCoeff z M a)
    (hb : IsCoeff z M b) (j : ℕ) (hj : M ≤ j) : a j = b j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rw [(isCoeff_iff h1).1 ha j hj, (isCoeff_iff h1).1 hb j hj]
    congr 3
    apply sum_congr rfl
    intro k hk
    rw [ih k (mem_Ico.1 hk).2 (mem_Ico.1 hk).1]

/-! ## The two conjectures -/

/-- `gamma(z) = sum_{k >= 1} z^(k-1) (1/k - ln((k+1)/k))`, with `k = i + 1`. -/
noncomputable def gammaFn (z : ℝ) : ℝ :=
  ∑' i : ℕ, z ^ i * (1 / ((i : ℝ) + 1) - Real.log (((i : ℝ) + 1 + 1) / ((i : ℝ) + 1)))

/-- `gamma_n(z)`, the partial sum with the terms `k = 1, ..., n`. -/
noncomputable def gammaPart (n : ℕ) (z : ℝ) : ℝ :=
  ∑ k ∈ Icc 1 n, z ^ (k - 1) * (1 / (k : ℝ) - Real.log (((k : ℝ) + 1) / k))

lemma phi_two (y : ℝ) : phi 2 y = 1 / y - Real.log ((y + 1) / y) := by simp [phi]

theorem gamma_tail {z : ℝ} (h0 : 0 < z) (h1 : z < 1) (n : ℕ) :
    gammaFn z - gammaPart n z = z ^ n * R z 2 (n + 1) := by
  have s := summable_R h0 h1 le_rfl (x := 1) one_pos
  have h := s.sum_add_tsum_nat_add n
  have e1 : gammaFn z = ∑' i : ℕ, z ^ i * phi 2 (1 + i) := by
    apply tsum_congr; intro i; rw [phi_two, add_comm (1 : ℝ)]
  have e2 : gammaPart n z = ∑ i ∈ range n, z ^ i * phi 2 (1 + i) := by
    have hI : Icc 1 n = Ico 1 (n + 1) := by ext; simp only [mem_Icc, mem_Ico]; omega
    rw [gammaPart, hI, sum_Ico_eq_sum_range]
    apply sum_congr rfl; intro i _
    rw [phi_two, Nat.add_sub_cancel_left]; push_cast; rfl
  have e3 : ∑' i : ℕ, z ^ (i + n) * phi 2 (1 + (i + n : ℕ)) = z ^ n * R z 2 (n + 1) := by
    rw [R, ← tsum_mul_left]
    apply tsum_congr; intro i
    rw [show (1 : ℝ) + (i + n : ℕ) = n + 1 + i by push_cast; ring, pow_add]; ring
  rw [e1, e2, ← e3, ← h]; ring

/-- The expression in braces in (3.12) of Ma and Chen. The outer sum is over `k = n + 1 + i`. -/
noncomputable def braces (m n : ℕ) : ℝ :=
  gammaFn (1 / m) - gammaPart n (1 / m)
    - ∑' i : ℕ, ∑ j ∈ Ico 2 m, (-1) ^ j / ((j : ℝ) * (m : ℝ) ^ (n + 1 + i - 1) * ((n + 1 + i : ℕ) : ℝ) ^ j)

theorem braces_eq {m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    braces m n = 1 / (m : ℝ) ^ n * R (1 / m) m (n + 1) := by
  have hm' : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
  have h0 : (0 : ℝ) < 1 / m := by positivity
  have h1 : (1 : ℝ) / m < 1 := by rw [div_lt_one (by linarith)]; exact hm'
  have hx : (0 : ℝ) < n + 1 := by positivity
  have s2 := summable_R h0 h1 le_rfl hx
  have sm := summable_R h0 h1 hm hx
  have e : ∑' i : ℕ, ∑ j ∈ Ico 2 m,
      (-1) ^ j / ((j : ℝ) * (m : ℝ) ^ (n + 1 + i - 1) * ((n + 1 + i : ℕ) : ℝ) ^ j)
      = 1 / (m : ℝ) ^ n * (R (1 / m) 2 (n + 1) - R (1 / m) m (n + 1)) := by
    rw [R, R, ← s2.tsum_sub sm, ← tsum_mul_left]
    apply tsum_congr; intro i
    rw [phi_two, phi, show n + 1 + i - 1 = n + i by omega, one_div_pow]
    rw [← mul_sub, sub_sub_cancel, mul_sum, mul_sum]
    apply sum_congr rfl; intro j hj
    have : (j : ℝ) ≠ 0 := by have := (mem_Ico.1 hj).1; positivity
    push_cast
    rw [pow_add]; field_simp
  rw [braces, e, gamma_tail h0 h1, one_div_pow]; ring

/-- The recursion (2.3) of Ma and Chen. -/
def IsMaChen (m : ℕ) (a : ℕ → ℝ) : Prop :=
  ∀ j, m ≤ j → a j = (-1) ^ j / ((m : ℝ) - 1)
    * ((m : ℝ) / j + ∑ k ∈ Ico m j, (-1) ^ k * a k * ((j - 1).choose (j - k) : ℝ))

theorem isMaChen_iff {m : ℕ} (hm : 2 ≤ m) {a : ℕ → ℝ} : IsMaChen m a ↔ IsCoeff (1 / m) m a := by
  have hm' : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
  have h1 : (1 : ℝ) / m < 1 := by rw [div_lt_one (by linarith)]; exact hm'
  have h2 : (m : ℝ) - 1 ≠ 0 := by linarith
  have h3 : (m : ℝ) ≠ 0 := by linarith
  rw [isCoeff_iff h1]
  refine forall₂_congr fun j hj => ?_
  have e : ∑ k ∈ Ico m j, (-1) ^ (j - k) * ((j - 1).choose (j - k) : ℝ) * a k
      = (-1) ^ j * ∑ k ∈ Ico m j, (-1) ^ k * a k * ((j - 1).choose (j - k) : ℝ) := by
    rw [mul_sum]
    apply sum_congr rfl; intro k hk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (mem_Ico.1 hk).2.le
    rw [Nat.add_sub_cancel_left, pow_add]
    linear_combination (-((-1) ^ d * ((k + d - 1).choose d : ℝ) * a k)) * neg_one_sq k
  have hj0 : (j : ℝ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
  rw [e]
  have : (-1 : ℝ) ^ j / ((m : ℝ) - 1)
      * ((m : ℝ) / j + ∑ k ∈ Ico m j, (-1) ^ k * a k * ((j - 1).choose (j - k) : ℝ))
      = ((-1) ^ j / j + 1 / m * ((-1) ^ j
        * ∑ k ∈ Ico m j, (-1) ^ k * a k * ((j - 1).choose (j - k) : ℝ))) / (1 - 1 / m) := by
    have h4 : (1 : ℝ) - 1 / m = (m - 1) / m := by field_simp
    rw [h4]; field_simp
  rw [this]

/-- Conjecture 3.1 of Ma and Chen, the double inequality (3.12) as printed, for one `m`, `n`, `N`. -/
def Printed (a : ℕ → ℝ) (m n N : ℕ) : Prop :=
  (-1) ^ m / (m : ℝ) ^ n * ∑ j ∈ Icc m (2 * N), a j / ((n : ℝ) + 1) ^ j < (-1) ^ m * braces m n ∧
    (-1) ^ m * braces m n
      < (-1) ^ m / (m : ℝ) ^ n * ∑ j ∈ Icc m (2 * N + 1), a j / ((n : ℝ) + 1) ^ j

/-- The order that is right for all `m >= 2`. -/
theorem ma_chen_all {m : ℕ} (hm : 2 ≤ m) {a : ℕ → ℝ} (ha : IsMaChen m a) (n : ℕ) {N : ℕ}
    (hN : m ≤ 2 * N + 1) :
    1 / (m : ℝ) ^ n * ∑ j ∈ Icc m (2 * N + 1), a j / ((n : ℝ) + 1) ^ j < braces m n ∧
      braces m n < 1 / (m : ℝ) ^ n * ∑ j ∈ Icc m (2 * N), a j / ((n : ℝ) + 1) ^ j := by
  have hm' : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
  have h0 : (0 : ℝ) < 1 / m := by positivity
  have h1 : (1 : ℝ) / m < 1 := by rw [div_lt_one (by linarith)]; exact hm'
  have hc := (isMaChen_iff hm).1 ha
  have hx : (0 : ℝ) < n + 1 := by positivity
  have p1 := envelope_sign h0 h1 hm hc hN hx
  have p2 := envelope_sign h0 h1 hm hc (J := 2 * N + 1) (by omega) hx
  rw [pow_succ, pow_mul] at p1
  rw [show 2 * N + 1 + 1 = 2 * (N + 1) by ring, pow_mul] at p2
  norm_num at p1 p2
  rw [braces_eq hm]
  have hp : (0 : ℝ) < 1 / (m : ℝ) ^ n := by positivity
  constructor
  · apply mul_lt_mul_of_pos_left _ hp
    simpa [S] using p2
  · apply mul_lt_mul_of_pos_left _ hp
    simpa [S] using p1

/-- For odd `m` the printed inequality is true. -/
theorem printed_of_odd {m : ℕ} (hm : 2 ≤ m) (hodd : Odd m) {a : ℕ → ℝ} (ha : IsMaChen m a)
    (n : ℕ) {N : ℕ} (hN : m ≤ 2 * N + 1) : Printed a m n N := by
  obtain ⟨p1, p2⟩ := ma_chen_all hm ha n hN
  rw [Printed, hodd.neg_one_pow, neg_div, neg_mul, neg_mul, neg_mul, one_mul]
  exact ⟨neg_lt_neg p2, neg_lt_neg p1⟩

/-- For even `m` the printed inequality is false, for all `n` and all `N >= m/2`. -/
theorem not_printed_of_even {m : ℕ} (hm : 2 ≤ m) (heven : Even m) {a : ℕ → ℝ} (ha : IsMaChen m a)
    (n : ℕ) {N : ℕ} (hN : m ≤ 2 * N) : ¬ Printed a m n N := by
  obtain ⟨_, p2⟩ := ma_chen_all hm ha n (N := N) (by omega)
  rw [Printed, heven.neg_one_pow, one_mul]
  exact fun h => lt_asymm h.1 p2

/-- The recursion (3.22), (3.23) of Xu. -/
def IsXu (z : ℝ) (c : ℕ → ℝ) : Prop :=
  c 2 = 1 / (2 * (1 - z)) ∧ ∀ k, 3 ≤ k → c k = z / (1 - z) * ∑ j ∈ Icc 2 (k - 1),
    (-1) ^ (k - j) * ((k - 1).choose (j - 1) : ℝ) * c j + (-1) ^ k / (k * (1 - z))

theorem isXu_iff {z : ℝ} (h1 : z < 1) {c : ℕ → ℝ} : IsXu z c ↔ IsCoeff z 2 c := by
  have hz : 1 - z ≠ 0 := by linarith
  rw [isCoeff_iff h1]
  have key : ∀ k, 3 ≤ k → z / (1 - z) * ∑ j ∈ Icc 2 (k - 1),
      (-1) ^ (k - j) * ((k - 1).choose (j - 1) : ℝ) * c j + (-1) ^ k / (k * (1 - z))
      = ((-1) ^ k / k + z * ∑ j ∈ Ico 2 k, (-1) ^ (k - j) * ((k - 1).choose (k - j) : ℝ) * c j)
        / (1 - z) := by
    intro k hk
    have hI : Icc 2 (k - 1) = Ico 2 k := by ext; simp only [mem_Icc, mem_Ico]; omega
    have hs : ∑ j ∈ Ico 2 k, (-1) ^ (k - j) * ((k - 1).choose (j - 1) : ℝ) * c j
        = ∑ j ∈ Ico 2 k, (-1) ^ (k - j) * ((k - 1).choose (k - j) : ℝ) * c j := by
      apply sum_congr rfl; intro j hj
      obtain ⟨hj1, hj2⟩ := mem_Ico.1 hj
      rw [Nat.choose_symm_of_eq_add (by omega : k - 1 = (j - 1) + (k - j))]
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    rw [hI, hs]; field_simp; ring
  have k2 : ((-1 : ℝ) ^ 2 / (2 : ℕ)
      + z * ∑ j ∈ Ico 2 2, (-1) ^ (2 - j) * ((2 - 1).choose (2 - j) : ℝ) * c j) / (1 - z)
      = 1 / (2 * (1 - z)) := by
    simp; ring
  constructor
  · rintro ⟨h2, h3⟩ k hk
    rcases eq_or_lt_of_le hk with rfl | hk
    · rw [k2, h2]
    · rw [← key k hk]; exact h3 k hk
  · intro h
    exact ⟨by rw [← k2]; exact h 2 le_rfl, fun k hk => by rw [key k hk]; exact h k (by omega)⟩

/-- Theorem 3.1 of Xu without the conditions on `N`, for every `z` in (0,1). -/
theorem xu_all {z : ℝ} (h0 : 0 < z) (h1 : z < 1) {c : ℕ → ℝ} (hc : IsXu z c) {p q N : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hN : 1 ≤ N) :
    z ^ (N - 1) * ∑ k ∈ Icc 2 (2 * p + 1), c k / (N : ℝ) ^ k < gammaFn z - gammaPart (N - 1) z ∧
      gammaFn z - gammaPart (N - 1) z < z ^ (N - 1) * ∑ k ∈ Icc 2 (2 * q), c k / (N : ℝ) ^ k := by
  have hc' := (isXu_iff h1).1 hc
  have hx : (0 : ℝ) < N := by exact_mod_cast hN
  have p1 := envelope_sign h0 h1 le_rfl hc' (J := 2 * q) (by omega) hx
  have p2 := envelope_sign h0 h1 le_rfl hc' (J := 2 * p + 1) (by omega) hx
  rw [pow_succ, pow_mul] at p1
  rw [show 2 * p + 1 + 1 = 2 * (p + 1) by ring, pow_mul] at p2
  norm_num at p1 p2
  have e : ((N - 1 : ℕ) : ℝ) + 1 = N := by rw [Nat.cast_sub hN]; simp
  rw [gamma_tail h0 h1, e]
  exact ⟨mul_lt_mul_of_pos_left (by simpa [S] using p2) (pow_pos h0 _),
    mul_lt_mul_of_pos_left (by simpa [S] using p1) (pow_pos h0 _)⟩

/-- Sequences as in the two papers exist. -/
theorem coefficients_exist : (∀ m, 2 ≤ m → ∃ a, IsMaChen m a) ∧ ∀ z : ℝ, z < 1 → ∃ c, IsXu z c := by
  refine ⟨fun m hm => ⟨coeff (1 / m) m, (isMaChen_iff hm).2 (isCoeff_coeff ?_ m)⟩,
    fun z h1 => ⟨coeff z 2, (isXu_iff h1).2 (isCoeff_coeff h1 2)⟩⟩
  have hm' : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
  rw [div_lt_one (by linarith)]; exact hm'

end SomosEnvelope

#print axioms SomosEnvelope.summable_R
#print axioms SomosEnvelope.coeff_sign
#print axioms SomosEnvelope.envelope
#print axioms SomosEnvelope.isCoeff_coeff
#print axioms SomosEnvelope.isCoeff_unique
#print axioms SomosEnvelope.ma_chen_all
#print axioms SomosEnvelope.printed_of_odd
#print axioms SomosEnvelope.not_printed_of_even
#print axioms SomosEnvelope.xu_all
#print axioms SomosEnvelope.coefficients_exist
