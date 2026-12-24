import Mathlib

/-!
# When is the geometric mean below the mean `H_p` made of power sums?

For positive `t_1, ..., t_n` (indexed by a finite type) let `G` be the geometric mean and
`H_p(t) = (((∑ t_i)^p - ∑ t_i^p)/(n^p - n))^(1/p)`, `p ≠ 0, 1`. The means `H_p` are from S. Khalid,
J. Pečarić, I. Perić, *On an inequality for 3-convex functions and related results*,
J. Math. Inequal. 16 (2022) 327-343, formula (23).

* `G_le_H_iff`: for `n ≥ 3`, `G ≤ H_p` for all `t` exactly if `p ≥ n/(n-1)`.
* `H_le_G_iff`: for `n ≥ 3`, `H_p ≤ G` for all `t` exactly if `p < 0`.
* `G_lt_H`, `H_lt_G`: the inequalities are strict if the `t_i` are not all equal.
* `conjecture_false`: for `1 < p < n/(n-1)` the condition `n^(p-1) ≥ p` holds, but (23) fails.
* `example_neg`: `n = 3`, `p = -1`, `t = (1, 1, 2)`.

The proofs follow `PROOF.md`.
-/

open Finset Real
open scoped Topology
noncomputable section
namespace PowerSumGeom

variable {ι : Type*} [Fintype ι]

/-- The geometric mean. -/
def G (t : ι → ℝ) : ℝ := (∏ i, t i) ^ ((Fintype.card ι : ℝ)⁻¹)

/-- `((∑ t_i)^p - ∑ t_i^p) / (n^p - n)`. -/
def Q (p : ℝ) (t : ι → ℝ) : ℝ :=
  ((∑ i, t i) ^ p - ∑ i, t i ^ p) / ((Fintype.card ι : ℝ) ^ p - Fintype.card ι)

/-- The mean `H_p` of formula (23). -/
def H (p : ℝ) (t : ι → ℝ) : ℝ := Q p t ^ p⁻¹

/-! ## Inequalities in one variable -/

/-- `k (1 - u) < (k + 1) (1 - u^k) (n - 1) / n` for `1/n < u < 1`, `k ≥ 1`, `n ≥ 3`. -/
lemma chord {n k u : ℝ} (hn : 3 ≤ n) (hk : 1 ≤ k) (hu : 1 / n < u) (hu1 : u < 1) :
    k * (1 - u) < (k + 1) * (n - 1) / n * (1 - u ^ k) := by
  have hn0 : 0 < n := by linarith
  have h1 : k + 1 < n ^ k := by
    have h2 := one_add_mul_self_le_rpow_one_add (s := n - 1) (by linarith) hk
    rw [show 1 + (n - 1) = n by ring] at h2
    nlinarith
  set a := (1 - u) * n / (n - 1) with ha
  have ha0 : 0 < a := div_pos (mul_pos (by linarith) hn0) (by linarith)
  have ha1 : a ≤ 1 := by
    rw [ha, div_le_one (by linarith)]
    rw [div_lt_iff₀ hn0] at hu
    nlinarith
  have h2 := (convexOn_rpow hk).2 (show (1 : ℝ) ∈ Set.Ici 0 by simp)
    (show 1 / n ∈ Set.Ici 0 by simp [hn0.le]) (sub_nonneg.2 ha1) ha0.le (by ring)
  simp only [smul_eq_mul, one_rpow] at h2
  have e1 : (1 - a) * 1 + a * (1 / n) = u := by
    rw [ha]; field_simp [show n - 1 ≠ 0 by linarith]; ring
  rw [e1, one_div, inv_rpow hn0.le] at h2
  have hN : 0 < n ^ k := rpow_pos_of_pos hn0 _
  have h3 : (k + 1) * (n ^ k)⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one hN]; exact h1
  have e2 : (k + 1) * (n - 1) / n * a = (k + 1) * (1 - u) := by
    rw [ha]; field_simp [show n - 1 ≠ 0 by linarith]
  have h4 : (k + 1) * (n - 1) / n * (a * (1 - (n ^ k)⁻¹))
      ≤ (k + 1) * (n - 1) / n * (1 - u ^ k) :=
    mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (mul_nonneg (by linarith) (by linarith))
      hn0.le)
  refine lt_of_lt_of_le ?_ h4
  have e3 : (k + 1) * (n - 1) / n * (a * (1 - (n ^ k)⁻¹))
      = (1 - u) * (k + 1 - (k + 1) * (n ^ k)⁻¹) := by
    rw [← mul_assoc, e2]; ring
  rw [e3]; nlinarith

/-- The case of one large variable. -/
lemma key_one {n p y : ℝ} (hn : 3 ≤ n) (hp : n / (n - 1) ≤ p) (hy : 0 < y) (hy1 : y < 1) :
    (n ^ (p - 1) - 1) * y ^ (p * (n - 1) / n) < (1 + (n - 1) * y) ^ (p - 1) - 1 := by
  have hn0 : 0 < n := by linarith
  have he : 1 ≤ p * (n - 1) / n := by
    rw [le_div_iff₀ hn0, one_mul]; rwa [div_le_iff₀ (by linarith)] at hp
  have hp1 : 1 < p := lt_of_lt_of_le (by rw [lt_div_iff₀ (by linarith)]; linarith) hp
  have hN : 1 < n ^ (p - 1) := one_lt_rpow (by linarith) (by linarith)
  rcases le_total p 2 with h2 | h2
  · -- `p ≤ 2`: a concave function is above its chord
    have hye : y ^ (p * (n - 1) / n) ≤ y := by
      simpa using rpow_le_rpow_of_exponent_ge hy hy1.le he
    rcases h2.eq_or_lt with rfl | h2
    · have he' : 1 < 2 * (n - 1) / n := by rw [lt_div_iff₀ hn0]; linarith
      have : y ^ (2 * (n - 1) / n) < y := by
        simpa using rpow_lt_rpow_of_exponent_gt hy hy1 he'
      rw [show (2 : ℝ) - 1 = 1 by norm_num, rpow_one, rpow_one]
      nlinarith
    · have h3 := (strictConcaveOn_rpow (sub_pos.2 hp1) (by linarith : p - 1 < 1)).2
        (show (1 : ℝ) ∈ Set.Ici 0 by simp) (show n ∈ Set.Ici 0 from hn0.le) (by linarith)
        (sub_pos.2 hy1) hy (by ring)
      simp only [smul_eq_mul, one_rpow] at h3
      rw [show (1 - y) * 1 + y * n = 1 + (n - 1) * y by ring] at h3
      nlinarith
  · -- `p ≥ 2`: `((1 + (n-1) y)^(p-1) - 1) y^(-e)` falls
    set e := p * (n - 1) / n with hee
    set k := p - 1 with hk
    have hW : ∀ z : ℝ, 0 < z → 0 < 1 + (n - 1) * z := fun z hz => by nlinarith
    have hd : ∀ z : ℝ, 0 < z → HasDerivAt (fun z => ((1 + (n - 1) * z) ^ k - 1) * z ^ (-e))
        ((n - 1) * k * (1 + (n - 1) * z) ^ (k - 1) * z ^ (-e)
          + ((1 + (n - 1) * z) ^ k - 1) * (-e * z ^ (-e - 1))) z := by
      intro z hz
      have h3 : HasDerivAt (fun z => 1 + (n - 1) * z) (n - 1) z := by
        simpa using ((hasDerivAt_id z).const_mul (n - 1)).const_add 1
      have h4 := (h3.rpow_const (p := k) (Or.inl (hW z hz).ne')).sub_const 1
      exact h4.mul (hasDerivAt_rpow_const (p := -e) (Or.inl hz.ne'))
    have hanti : StrictAntiOn (fun z => ((1 + (n - 1) * z) ^ k - 1) * z ^ (-e)) (Set.Ioc 0 1) := by
      refine strictAntiOn_of_deriv_neg (convex_Ioc 0 1)
        (fun z hz => (hd z hz.1).continuousAt.continuousWithinAt) fun z hz => ?_
      rw [interior_Ioc] at hz
      rw [(hd z hz.1).deriv]
      have hWz := hW z hz.1
      set W := 1 + (n - 1) * z with hWdef
      have hW1 : 1 < W := by rw [hWdef]; nlinarith [hz.1]
      have hWn : W < n := by rw [hWdef]; nlinarith [hz.2]
      have h3 := chord (u := W⁻¹) hn (by linarith : 1 ≤ k)
        (by rw [one_div]; exact inv_strictAnti₀ hWz hWn) (inv_lt_one_of_one_lt₀ hW1)
      rw [show k + 1 = p by rw [hk]; ring, ← hee, inv_rpow hWz.le] at h3
      have hWk : 0 < W ^ k := rpow_pos_of_pos hWz _
      have h4 := mul_lt_mul_of_pos_right h3 hWk
      have e1 : W ^ (k - 1) = W ^ k * W⁻¹ := by
        rw [rpow_sub hWz, rpow_one, div_eq_mul_inv]
      have e2 : z ^ (-e) = z ^ (-e - 1) * z := by
        rw [rpow_sub hz.1, rpow_one]; field_simp [hz.1.ne']
      have e3 : (n - 1) * z = W - 1 := by rw [hWdef]; ring
      have hzz : 0 < z ^ (-e - 1) := rpow_pos_of_pos hz.1 _
      have h5 : k * (W ^ k * (1 - W⁻¹)) < e * (W ^ k - 1) := by
        have : e * (1 - (W ^ k)⁻¹) * W ^ k = e * (W ^ k - 1) := by field_simp
        rw [← this]; linarith
      rw [e1, e2]
      have : (n - 1) * k * (W ^ k * W⁻¹) * (z ^ (-e - 1) * z)
          = z ^ (-e - 1) * (k * (W ^ k * (1 - W⁻¹))) := by
        have : 1 - W⁻¹ = (n - 1) * z * W⁻¹ := by rw [e3]; field_simp
        rw [this]; ring
      rw [this]; nlinarith
    have h3 := hanti ⟨hy, hy1.le⟩ (show (1 : ℝ) ∈ Set.Ioc 0 1 by simp) hy1
    simp only [mul_one, one_rpow] at h3
    rw [show 1 + (n - 1) = n by ring] at h3
    have h4 := mul_lt_mul_of_pos_right h3 (rpow_pos_of_pos hy e)
    rwa [mul_assoc, ← rpow_add hy, neg_add_cancel, rpow_zero, mul_one] at h4

/-- `j` large variables and `n - j` small ones. -/
lemma key_pos {n p y j : ℝ} (hn : 3 ≤ n) (hp : n / (n - 1) ≤ p) (hy : 0 < y) (hy1 : y < 1)
    (hj : 1 ≤ j) (hjn : j < n) :
    (n ^ (p - 1) - 1) * y ^ (p * (n - j) / n) < (j + (n - j) * y) ^ (p - 1) - 1 := by
  have hn0 : 0 < n := by linarith
  have hp1 : 1 < p := lt_of_lt_of_le (by rw [lt_div_iff₀ (by linarith)]; linarith) hp
  set θ := (n - j) / (n - 1) with hθ
  have h0 : 0 < θ := div_pos (by linarith) (by linarith)
  have h1 : θ ≤ 1 := by rw [hθ, div_le_one (by linarith)]; linarith
  have hY : 0 < y ^ θ := rpow_pos_of_pos hy _
  have h2 := key_one hn hp hY (rpow_lt_one hy.le hy1 h0)
  rw [← rpow_mul hy.le, show θ * (p * (n - 1) / n) = p * (n - j) / n by
    rw [hθ]; field_simp [show n - 1 ≠ 0 by linarith]] at h2
  refine h2.trans_le ?_
  have h3 := rpow_one_add_le_one_add_mul_self (s := y - 1) (by linarith) h0.le h1
  rw [show 1 + (y - 1) = y by ring] at h3
  have h4 : 1 + (n - 1) * y ^ θ ≤ j + (n - j) * y := by
    have h5 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ n - 1 by linarith)
    have : (n - 1) * (1 + θ * (y - 1)) = n - 1 + (n - j) * (y - 1) := by
      rw [hθ]; field_simp [show n - 1 ≠ 0 by linarith]
    linarith
  have := rpow_le_rpow (by nlinarith) h4 (show 0 ≤ p - 1 by linarith)
  linarith

/-- The same for `p < 0`. -/
lemma key_neg {n p y j : ℝ} (hn : 1 < n) (hp : p < 0) (hy : 0 < y) (hy1 : y < 1)
    (hj : 1 ≤ j) (hjn : j < n) :
    (n ^ (p - 1) - 1) * y ^ (p * (n - j) / n) < (j + (n - j) * y) ^ (p - 1) - 1 := by
  have hn0 : 0 < n := by linarith
  have h1 : 1 < y ^ (p * (n - j) / n) := one_lt_rpow_of_pos_of_lt_one_of_neg hy hy1
    (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hp (by linarith)) hn0)
  have h2 : n ^ (p - 1) < 1 := rpow_lt_one_of_one_lt_of_neg hn (by linarith)
  have h3 : n ^ (p - 1) < (j + (n - j) * y) ^ (p - 1) :=
    rpow_lt_rpow_of_neg (by nlinarith) (by nlinarith) (by linarith)
  nlinarith

/-- `Ψ(x) = (n-j+jx)^p - (n-j) - j x^p - (n^p-n) x^(pj/n)`. -/
def Ψ (n p j x : ℝ) : ℝ :=
  (n - j + j * x) ^ p - (n - j) - j * x ^ p - (n ^ p - n) * x ^ (p * j / n)

lemma Ψ_one (n p j : ℝ) : Ψ n p j 1 = 0 := by simp [Ψ]; ring

lemma Ψ_deriv {n p j x : ℝ} (hn : 0 < n) (hj : 1 ≤ j) (hjn : j < n) (hx : 0 < x) :
    HasDerivAt (Ψ n p j) (p * (j * x ^ (p - 1) * (((j + (n - j) * x⁻¹) ^ (p - 1) - 1)
      - (n ^ (p - 1) - 1) * x⁻¹ ^ (p * (n - j) / n)))) x := by
  have hS : 0 < n - j + j * x := by nlinarith
  have h1 : HasDerivAt (fun x => n - j + j * x) j x := by
    simpa using ((hasDerivAt_id x).const_mul j).const_add (n - j)
  have h2 := (((h1.rpow_const (p := p) (Or.inl hS.ne')).sub_const (n - j)).sub
    ((hasDerivAt_rpow_const (p := p) (Or.inl hx.ne')).const_mul j)).sub
    ((hasDerivAt_rpow_const (p := p * j / n) (Or.inl hx.ne')).const_mul (n ^ p - n))
  refine h2.congr_deriv ?_
  have e1 : (n - j + j * x) ^ (p - 1) = x ^ (p - 1) * (j + (n - j) * x⁻¹) ^ (p - 1) := by
    rw [← mul_rpow hx.le (by have := inv_pos.2 hx; nlinarith)]
    congr 1; field_simp; ring
  have e2 : x ^ (p * j / n - 1) = x ^ (p - 1) * x⁻¹ ^ (p * (n - j) / n) := by
    rw [inv_rpow hx.le, ← rpow_neg hx.le, ← rpow_add hx]
    congr 1; field_simp; ring
  have e3 : n ^ p = n ^ (p - 1) * n := by rw [rpow_sub_one hn.ne']; field_simp
  rw [e1, e2, e3]
  field_simp

lemma Ψ_pos {n p j x : ℝ} (hn : 3 ≤ n) (hp : n / (n - 1) ≤ p) (hj : 1 ≤ j) (hjn : j < n)
    (hx : 1 < x) : 0 < Ψ n p j x := by
  have hp0 : 0 < p := lt_of_lt_of_le (div_pos (by linarith) (by linarith)) hp
  have hm : StrictMonoOn (Ψ n p j) (Set.Ici 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 1) (fun z hz => (Ψ_deriv (by linarith) hj hjn
      (one_pos.trans_le hz)).continuousAt.continuousWithinAt) fun z hz => ?_
    rw [interior_Ici] at hz
    have hz0 : 0 < z := one_pos.trans hz
    rw [(Ψ_deriv (by linarith) hj hjn hz0).deriv]
    have := key_pos hn hp (inv_pos.2 hz0) (inv_lt_one_of_one_lt₀ hz) hj hjn
    exact mul_pos hp0 (mul_pos (mul_pos (by linarith) (rpow_pos_of_pos hz0 _)) (by linarith))
  rw [← Ψ_one n p j]
  exact hm (by simp) hx.le hx

lemma Ψ_neg {n p j x : ℝ} (hn : 1 < n) (hp : p < 0) (hj : 1 ≤ j) (hjn : j < n)
    (hx : 1 < x) : Ψ n p j x < 0 := by
  have hm : StrictAntiOn (Ψ n p j) (Set.Ici 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici 1) (fun z hz => (Ψ_deriv (by linarith) hj hjn
      (one_pos.trans_le hz)).continuousAt.continuousWithinAt) fun z hz => ?_
    rw [interior_Ici] at hz
    have hz0 : 0 < z := one_pos.trans hz
    rw [(Ψ_deriv (by linarith) hj hjn hz0).deriv]
    have := key_neg hn hp (inv_pos.2 hz0) (inv_lt_one_of_one_lt₀ hz) hj hjn
    exact mul_neg_of_neg_of_pos hp
      (mul_pos (mul_pos (by linarith) (rpow_pos_of_pos hz0 _)) (by linarith))
  rw [← Ψ_one n p j]
  exact hm (by simp) hx.le hx

/-! ## Extremal points have at most two different values -/

/-- `A e^(ps) + B e^s + C` has at most two zeros. -/
lemma two_zeros {p A B C s₁ s₂ s₃ : ℝ} (hp0 : p ≠ 0) (hp1 : p ≠ 1) (h12 : s₁ < s₂) (h23 : s₂ < s₃)
    (h1 : A * exp (p * s₁) + B * exp s₁ + C = 0) (h2 : A * exp (p * s₂) + B * exp s₂ + C = 0)
    (h3 : A * exp (p * s₃) + B * exp s₃ + C = 0) : A = 0 ∧ B = 0 ∧ C = 0 := by
  have hd : ∀ s, HasDerivAt (fun s => A * exp (p * s) + B * exp s + C)
      (A * (exp (p * s) * p) + B * exp s) s := fun s => by
    have h4 : HasDerivAt (fun s => p * s) p s := by simpa using (hasDerivAt_id s).const_mul p
    exact ((h4.exp.const_mul A).add ((hasDerivAt_exp s).const_mul B)).add_const C
  have hc : Continuous fun s => A * exp (p * s) + B * exp s + C := by fun_prop
  obtain ⟨c, hc1, hc2⟩ := exists_hasDerivAt_eq_zero h12 hc.continuousOn (h1.trans h2.symm)
    fun s _ => hd s
  obtain ⟨d, hd1, hd2⟩ := exists_hasDerivAt_eq_zero h23 hc.continuousOn (h2.trans h3.symm)
    fun s _ => hd s
  have e : ∀ s, A * (exp (p * s) * p) + B * exp s = 0 → A * p * exp ((p - 1) * s) = -B := by
    intro s hs
    have : exp (p * s) = exp ((p - 1) * s) * exp s := by rw [← exp_add]; ring_nf
    rw [this] at hs
    apply mul_right_cancel₀ (exp_pos s).ne'
    linear_combination hs
  have hA : A = 0 := by
    by_contra hA
    have h4 : exp ((p - 1) * c) = exp ((p - 1) * d) :=
      mul_left_cancel₀ (mul_ne_zero hA hp0) ((e c hc2).trans (e d hd2).symm)
    have h5 := mul_left_cancel₀ (sub_ne_zero.2 hp1) (exp_injective h4)
    linarith [hc1.2, hd1.1]
  subst hA
  have hB : B = 0 := by simpa using hc2
  subst hB
  exact ⟨rfl, rfl, by simpa using h1⟩

/-- The set of all `s` with given `∑ e^(s_i)` and `∑ s_i`. -/
def K (s₀ : ι → ℝ) : Set (ι → ℝ) := {s | ∑ i, exp (s i) = ∑ i, exp (s₀ i) ∧ ∑ i, s i = ∑ i, s₀ i}

lemma isCompact_K (s₀ : ι → ℝ) : IsCompact (K s₀) := by
  classical
  rcases isEmpty_or_nonempty ι with h | h
  · exact (Set.toFinite _).isCompact
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_eq (by fun_prop) (by fun_prop))
  · set S := ∑ i, exp (s₀ i) with hS
    set l := ∑ i, s₀ i
    refine (Metric.isBounded_Icc (fun _ => l - Fintype.card ι * S) (fun _ => S)).subset ?_
    rintro s ⟨h1, h2⟩
    have hub : ∀ i, s i ≤ S := fun i => by
      have h3 := single_le_sum (f := fun i => exp (s i)) (fun j _ => (exp_pos _).le) (mem_univ i)
      linarith [add_one_le_exp (s i)]
    have hS0 : 0 ≤ S := sum_nonneg fun i _ => (exp_pos _).le
    refine ⟨fun i => ?_, hub⟩
    have h3 : ∑ j ∈ univ.erase i, s j ≤ ∑ j ∈ univ.erase i, S := sum_le_sum fun j _ => hub j
    have h4 := add_sum_erase univ s (mem_univ i)
    rw [sum_const, card_erase_of_mem (mem_univ i), card_univ, nsmul_eq_mul,
      Nat.cast_sub Fintype.card_pos] at h3
    push_cast at h3
    nlinarith

/-- At an extremum of `∑ e^(p s_i)` on `K` the `s_i` have at most two different values. -/
lemma extr_two {p : ℝ} (hp0 : p ≠ 0) (hp1 : p ≠ 1) {s₀ s : ι → ℝ} (hs : s ∈ K s₀)
    (hext : IsExtrOn (fun s : ι → ℝ => ∑ i, exp (p * s i)) (K s₀) s) {i j k : ι}
    (hij : s i < s j) (hjk : s j < s k) : False := by
  have hK : K s₀ = {x : ι → ℝ | ∀ b : Bool,
      (fun b x => bif b then ∑ i, exp (x i) else ∑ i, x i : Bool → (ι → ℝ) → ℝ) b x
        = (fun b x => bif b then ∑ i, exp (x i) else ∑ i, x i : Bool → (ι → ℝ) → ℝ) b s} := by
    ext x
    simp only [K, Set.mem_ofPred_eq, Bool.forall_bool, cond_true, cond_false, hs.1, hs.2]
    exact and_comm
  rw [hK] at hext
  have pr : ∀ i, HasStrictFDerivAt (fun x : ι → ℝ => x i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i) s := fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).hasStrictFDerivAt
  obtain ⟨Λ, Λ₀, hne, h0⟩ := IsLocalExtrOn.exists_multipliers_of_hasStrictFDerivAt
    (f' := fun b => bif b then ∑ i, exp (s i) • ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : ι => ℝ) i else ∑ i, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i)
    (φ' := ∑ i, exp (p * s i) • p • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i)
    hext.localize (fun b => by
      cases b
      · exact HasStrictFDerivAt.fun_sum fun i _ => pr i
      · exact HasStrictFDerivAt.fun_sum fun i _ => (pr i).exp)
    (HasStrictFDerivAt.fun_sum fun i _ => ((pr i).const_mul p).exp)
  have hall : ∀ m, Λ₀ * p * exp (p * s m) + Λ true * exp (s m) + Λ false = 0 := by
    classical
    intro m
    have h1 := congrArg (fun L => L (Pi.single m 1)) h0
    simp [Pi.single_apply] at h1
    linear_combination h1
  obtain ⟨h1, h2, h3⟩ := two_zeros hp0 hp1 hij hjk (hall i) (hall j) (hall k)
  apply hne
  have h4 : Λ₀ = 0 := (mul_eq_zero.1 h1).resolve_right hp0
  ext b
  · cases b <;> simp [h2, h3]
  · simp [h4]

/-- `T = (∑ t_i)^p - ∑ t_i^p - (n^p - n) G^p` for `t_i = e^(s_i)`. -/
def T (p : ℝ) (s : ι → ℝ) : ℝ := (∑ i, exp (s i)) ^ p - ∑ i, exp (p * s i)
  - ((Fintype.card ι : ℝ) ^ p - Fintype.card ι) * exp (p * (∑ i, s i) / Fintype.card ι)

/-- A point of `K s₀` is not constant if `s₀` is not constant. -/
lemma not_const {s₀ s : ι → ℝ} (hs : s ∈ K s₀) (h0 : ∃ i j, s₀ i ≠ s₀ j) : ∃ i j, s i ≠ s j := by
  by_contra! hcon
  obtain ⟨i, j, hij⟩ := h0
  have e1 : ∑ m, exp (s₀ m) = ∑ _m : ι, exp (s i) := by
    rw [← hs.1]; exact sum_congr rfl fun m _ => by rw [hcon m i]
  have e2 : ∑ m, s₀ m = ∑ _m : ι, s i := by
    rw [← hs.2]; exact sum_congr rfl fun m _ => by rw [hcon m i]
  obtain ⟨m, hm⟩ : ∃ m, s₀ m ≠ s i := by
    by_contra! h; exact hij ((h i).trans (h j).symm)
  have h1 : ∑ m, (s₀ m - s i + 1) < ∑ m, exp (s₀ m - s i) :=
    sum_lt_sum (fun m _ => add_one_le_exp _) ⟨m, mem_univ m, add_one_lt_exp (sub_ne_zero.2 hm)⟩
  have h2 : ∑ m, exp (s₀ m - s i) = (∑ m, exp (s₀ m)) / exp (s i) := by
    rw [sum_div]; exact sum_congr rfl fun m _ => exp_sub _ _
  rw [h2, e1, sum_add_distrib, sum_sub_distrib, e2] at h1
  simp at h1

/-- At a nonconstant extremal point `T` is a positive multiple of a value of `Ψ`. -/
lemma T_eq {p : ℝ} (hp0 : p ≠ 0) (hp1 : p ≠ 1) {s₀ s : ι → ℝ} (hs : s ∈ K s₀)
    (hext : IsExtrOn (fun s : ι → ℝ => ∑ i, exp (p * s i)) (K s₀) s) (hc : ∃ i j, s i ≠ s j) :
    ∃ j x c : ℝ, 1 ≤ j ∧ j < Fintype.card ι ∧ 1 < x ∧ 0 < c ∧
      T p s = c * Ψ (Fintype.card ι) p j x := by
  classical
  obtain ⟨i₀, j₀, hij⟩ := hc
  have : Nonempty ι := ⟨i₀⟩
  obtain ⟨m, hm⟩ := Finite.exists_min s
  obtain ⟨M, hM⟩ := Finite.exists_max s
  have hmM : s m < s M := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact (hm _).trans_lt (h.trans_le (hM _))
    · exact (hm _).trans_lt (h.trans_le (hM _))
  have htwo : ∀ i, s i ≠ s M → s i = s m := fun i hi => by
    by_contra h
    exact extr_two hp0 hp1 hs hext (lt_of_le_of_ne (hm i) (Ne.symm h)) (lt_of_le_of_ne (hM i) hi)
  set J := univ.filter fun i => s i = s M with hJ
  have hsum : ∀ φ : ℝ → ℝ, ∑ i, φ (s i)
      = J.card * φ (s M) + ((Fintype.card ι : ℝ) - J.card) * φ (s m) := by
    intro φ
    have h1 : ∀ i, φ (s i) = if s i = s M then φ (s M) else φ (s m) := fun i => by
      split_ifs with h
      · rw [h]
      · rw [htwo i h]
    rw [sum_congr rfl fun i _ => h1 i, sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have h2 := card_filter_add_card_filter_not (s := (univ : Finset ι)) (fun i => s i = s M)
    rw [card_univ] at h2
    rw [← h2]; push_cast; ring
  have hJ1 : 1 ≤ J.card := card_pos.2 ⟨M, by simp [hJ]⟩
  have hJn : J.card < Fintype.card ι := by
    rw [← card_univ]
    exact card_lt_card ((ssubset_univ_iff).2 fun h => by
      have : m ∈ J := by rw [h]; exact mem_univ m
      simp [hJ] at this; exact hmM.ne this)
  have hn0 : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  refine ⟨J.card, exp (s M - s m), exp (p * s m), by exact_mod_cast hJ1, by exact_mod_cast hJn,
    by simpa using hmM, exp_pos _, ?_⟩
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  set j : ℝ := (J.card : ℝ) with hj
  have hjn : j < n := by rw [hn, hj]; exact_mod_cast hJn
  have hj1 : 1 ≤ j := by rw [hj]; exact_mod_cast hJ1
  have e1 := hsum fun x => exp x
  have e2 := hsum fun x => exp (p * x)
  have e3 := hsum fun x => x
  rw [T, e1, e2, e3, Ψ]
  have hpow : ∀ a b : ℝ, exp a ^ b = exp (b * a) := fun a b => by rw [← exp_mul]; ring_nf
  have a1 : j * exp (s M) + (n - j) * exp (s m) = exp (s m) * (n - j + j * exp (s M - s m)) := by
    rw [exp_sub]; field_simp; ring
  rw [a1, mul_rpow (exp_pos _).le (by have := exp_pos (s M - s m); nlinarith), hpow, hpow, hpow]
  have a2 : exp (p * s M) = exp (p * s m) * exp (p * (s M - s m)) := by rw [← exp_add]; ring_nf
  have a3 : exp (p * (j * s M + (n - j) * s m) / n)
      = exp (p * s m) * exp (p * j / n * (s M - s m)) := by
    rw [← exp_add]; congr 1; field_simp; ring
  rw [a2, a3]; ring

lemma T_pos {p : ℝ} {s₀ : ι → ℝ} (hn : 3 ≤ Fintype.card ι)
    (hp : (Fintype.card ι : ℝ) / (Fintype.card ι - 1) ≤ p) (h0 : ∃ i j, s₀ i ≠ s₀ j) :
    0 < T p s₀ := by
  have hn' : (3 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
  have hp1 : 1 < p := lt_of_lt_of_le (by rw [lt_div_iff₀ (by linarith)]; linarith) hp
  have hc : Continuous fun s : ι → ℝ => ∑ i, exp (p * s i) := by fun_prop
  obtain ⟨s, hs, hmax⟩ := (isCompact_K s₀).exists_isMaxOn ⟨s₀, rfl, rfl⟩ hc.continuousOn
  obtain ⟨j, x, c, h1, h2, h3, h4, h5⟩ := T_eq (by linarith) hp1.ne' hs (Or.inr hmax)
    (not_const hs h0)
  have h6 : ∑ i, exp (p * s₀ i) ≤ ∑ i, exp (p * s i) := hmax ⟨rfl, rfl⟩
  have h7 : T p s ≤ T p s₀ := by rw [T, T, hs.1, hs.2]; linarith
  exact lt_of_lt_of_le (by rw [h5]; exact mul_pos h4 (Ψ_pos hn' hp h1 h2 h3)) h7

lemma T_neg {p : ℝ} {s₀ : ι → ℝ} (hp : p < 0) (h0 : ∃ i j, s₀ i ≠ s₀ j) : T p s₀ < 0 := by
  have hn' : (1 : ℝ) < Fintype.card ι := by
    obtain ⟨i, j, hij⟩ := h0
    exact_mod_cast Fintype.one_lt_card_iff.2 ⟨i, j, fun h => hij (by rw [h])⟩
  have hc : Continuous fun s : ι → ℝ => ∑ i, exp (p * s i) := by fun_prop
  obtain ⟨s, hs, hmin⟩ := (isCompact_K s₀).exists_isMinOn ⟨s₀, rfl, rfl⟩ hc.continuousOn
  obtain ⟨j, x, c, h1, h2, h3, h4, h5⟩ := T_eq hp.ne (by linarith) hs (Or.inl hmin)
    (not_const hs h0)
  have h6 : ∑ i, exp (p * s i) ≤ ∑ i, exp (p * s₀ i) := hmin ⟨rfl, rfl⟩
  have h7 : T p s₀ ≤ T p s := by rw [T, T, hs.1, hs.2]; linarith
  exact lt_of_le_of_lt h7 (by rw [h5]; exact mul_neg_of_pos_of_neg h4 (Ψ_neg hn' hp h1 h2 h3))

/-! ## The theorems about `G` and `H_p` -/

variable {t : ι → ℝ} {p : ℝ}

/-- The same quantity in terms of `t`. -/
def D (p : ℝ) (t : ι → ℝ) : ℝ := (∑ i, t i) ^ p - ∑ i, t i ^ p
  - ((Fintype.card ι : ℝ) ^ p - Fintype.card ι) * G t ^ p

lemma G_pos (ht : ∀ i, 0 < t i) : 0 < G t := rpow_pos_of_pos (prod_pos fun i _ => ht i) _

lemma D_eq (ht : ∀ i, 0 < t i) : D p t = T p fun i => log (t i) := by
  have e1 : ∀ i, exp (log (t i)) = t i := fun i => exp_log (ht i)
  have e2 : ∀ i, exp (p * log (t i)) = t i ^ p := fun i => by
    rw [rpow_def_of_pos (ht i), mul_comm]
  have e3 : G t ^ p = exp (p * (∑ i, log (t i)) / Fintype.card ι) := by
    have h : 0 < ∏ i, t i := prod_pos fun i _ => ht i
    rw [G, ← rpow_mul h.le, rpow_def_of_pos h, log_prod fun i _ => (ht i).ne']
    congr 1; ring
  simp only [D, T, e1, e2, e3]

/-- `(∑ t_i)^p - ∑ t_i^p` has the sign of `p - 1`. -/
lemma num_sign (hn : 1 < Fintype.card ι) (ht : ∀ i, 0 < t i) :
    (1 < p → 0 < (∑ i, t i) ^ p - ∑ i, t i ^ p) ∧
    (p < 1 → (∑ i, t i) ^ p - ∑ i, t i ^ p < 0) := by
  classical
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 hn
  set S := ∑ i, t i with hS
  have hlt : ∀ i, t i < S := fun i => by
    obtain ⟨j, hj⟩ := exists_ne i
    exact single_lt_sum hj (mem_univ i) (mem_univ j) (ht j) fun k _ _ => (ht k).le
  obtain ⟨i₀⟩ : Nonempty ι := inferInstance
  have hS0 : 0 < S := (ht i₀).trans (hlt i₀)
  have e : ∀ x : ℝ, 0 < x → x ^ p = x * x ^ (p - 1) := fun x hx => by
    rw [rpow_sub_one hx.ne']; field_simp
  have e1 : S ^ p = ∑ i, t i * S ^ (p - 1) := by rw [e S hS0, ← sum_mul]
  have e2 : ∑ i, t i ^ p = ∑ i, t i * t i ^ (p - 1) := sum_congr rfl fun i _ => e _ (ht i)
  rw [e1, e2, sub_pos, sub_neg]
  exact ⟨fun hp => sum_lt_sum_of_nonempty ⟨i₀, mem_univ _⟩ fun i _ =>
      mul_lt_mul_of_pos_left (rpow_lt_rpow (ht i).le (hlt i) (by linarith)) (ht i),
    fun hp => sum_lt_sum_of_nonempty ⟨i₀, mem_univ _⟩ fun i _ =>
      mul_lt_mul_of_pos_left (rpow_lt_rpow_of_neg (ht i) (hlt i) (by linarith)) (ht i)⟩

lemma den_sign {n : ℝ} (hn : 1 < n) : (1 < p → 0 < n ^ p - n) ∧ (p < 1 → n ^ p - n < 0) :=
  ⟨fun hp => sub_pos.2 (by simpa using rpow_lt_rpow_of_exponent_lt hn hp),
    fun hp => sub_neg.2 (by simpa using rpow_lt_rpow_of_exponent_lt hn hp)⟩

/-- How the order of `G` and `H_p` is read off from the sign of `D`. -/
lemma order (hn : 1 < Fintype.card ι) (ht : ∀ i, 0 < t i) :
    (1 < p → (G t < H p t ↔ 0 < D p t) ∧ (H p t < G t ↔ D p t < 0)) ∧
    (0 < p → p < 1 → (G t < H p t ↔ D p t < 0) ∧ (H p t < G t ↔ 0 < D p t)) ∧
    (p < 0 → (G t < H p t ↔ 0 < D p t) ∧ (H p t < G t ↔ D p t < 0)) := by
  have hn' : (1 : ℝ) < Fintype.card ι := by exact_mod_cast hn
  have hG := G_pos ht
  obtain ⟨a1, a2⟩ := num_sign (p := p) hn ht
  obtain ⟨b1, b2⟩ := den_sign (p := p) hn'
  refine ⟨fun hp => ?_, fun hp0 hp => ?_, fun hp => ?_⟩
  · have hQ : 0 < Q p t := div_pos (a1 hp) (b1 hp)
    rw [H, lt_rpow_inv_iff_of_pos hG.le hQ.le (by linarith),
      rpow_inv_lt_iff_of_pos hQ.le hG.le (by linarith), Q, lt_div_iff₀ (b1 hp),
      div_lt_iff₀ (b1 hp), D]
    constructor <;> constructor <;> intro h <;> linarith
  · have hQ : 0 < Q p t := div_pos_of_neg_of_neg (a2 hp) (b2 hp)
    rw [H, lt_rpow_inv_iff_of_pos hG.le hQ.le hp0, rpow_inv_lt_iff_of_pos hQ.le hG.le hp0, Q,
      lt_div_iff_of_neg (b2 hp), div_lt_iff_of_neg (b2 hp), D]
    constructor <;> constructor <;> intro h <;> linarith
  · have hp1 : p < 1 := by linarith
    have hQ : 0 < Q p t := div_pos_of_neg_of_neg (a2 hp1) (b2 hp1)
    rw [H, lt_rpow_inv_iff_of_neg hG hQ hp, rpow_inv_lt_iff_of_neg hQ hG hp, Q,
      lt_div_iff_of_neg (b2 hp1), div_lt_iff_of_neg (b2 hp1), D]
    constructor <;> constructor <;> intro h <;> linarith

omit [Fintype ι] in
lemma log_ne (ht : ∀ i, 0 < t i) (h : ∃ i j, t i ≠ t j) : ∃ i j, log (t i) ≠ log (t j) := by
  obtain ⟨i, j, hij⟩ := h
  exact ⟨i, j, fun h => hij (log_injOn_pos (ht i) (ht j) h)⟩

/-- **`G < H_p` for `p ≥ n/(n-1)`**, `n ≥ 3`, if the `t_i` are not all equal. -/
theorem G_lt_H (hn : 3 ≤ Fintype.card ι)
    (hp : (Fintype.card ι : ℝ) / (Fintype.card ι - 1) ≤ p) (ht : ∀ i, 0 < t i)
    (h : ∃ i j, t i ≠ t j) : G t < H p t := by
  have hn' : (3 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
  have hp1 : 1 < p := lt_of_lt_of_le (by rw [lt_div_iff₀ (by linarith)]; linarith) hp
  rw [((order (by omega) ht).1 hp1).1, D_eq ht]
  exact T_pos hn hp (log_ne ht h)

/-- **`H_p < G` for `p < 0`**, if the `t_i` are not all equal. -/
theorem H_lt_G (hp : p < 0) (ht : ∀ i, 0 < t i) (h : ∃ i j, t i ≠ t j) : H p t < G t := by
  have hn : 1 < Fintype.card ι := by
    obtain ⟨i, j, hij⟩ := h
    exact Fintype.one_lt_card_iff.2 ⟨i, j, fun h => hij (by rw [h])⟩
  rw [((order hn ht).2.2 hp).2, D_eq ht]
  exact T_neg hp (log_ne ht h)

/-- For equal `t_i` both means agree. -/
theorem eq_of_const (hn : 1 < Fintype.card ι) (hp0 : p ≠ 0) (hp1 : p ≠ 1) (ht : ∀ i, 0 < t i)
    (h : ∀ i j, t i = t j) : G t = H p t := by
  have hn' : (1 : ℝ) < Fintype.card ι := by exact_mod_cast hn
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨i₀⟩ := this
  obtain ⟨b1, b2⟩ := den_sign (p := p) hn'
  have hd : (Fintype.card ι : ℝ) ^ p - Fintype.card ι ≠ 0 := by
    rcases lt_or_gt_of_ne hp1 with h | h
    · exact (b2 h).ne
    · exact (b1 h).ne'
  have e : t = fun _ => t i₀ := funext fun i => h i i₀
  have e1 : G t = t i₀ := by
    rw [G, e]; simp only [prod_const, card_univ]
    rw [← rpow_natCast, ← rpow_mul (ht i₀).le, mul_inv_cancel₀ (by positivity), rpow_one]
  have e2 : Q p t = t i₀ ^ p := by
    rw [Q, e]; simp only [sum_const, card_univ, nsmul_eq_mul]
    rw [mul_rpow (by positivity) (ht i₀).le, div_eq_iff hd]; ring
  rw [e1, H, e2, ← rpow_mul (ht i₀).le, mul_inv_cancel₀ hp0, rpow_one]

/-! ## Between 0 and `n/(n-1)` neither inequality holds for all `t` -/

lemma D_block [DecidableEq ι] (A : Finset ι) {e : ℝ} (he : 0 < e) :
    D p (fun i => if i ∈ A then 1 else e)
      = (A.card + ((Fintype.card ι : ℝ) - A.card) * e) ^ p - A.card
        - ((Fintype.card ι : ℝ) - A.card) * e ^ p
        - ((Fintype.card ι : ℝ) ^ p - Fintype.card ι)
          * e ^ (p * ((Fintype.card ι : ℝ) - A.card) / Fintype.card ι) := by
  have h1 : ((univ.filter fun i => i ∉ A).card : ℝ) = (Fintype.card ι : ℝ) - A.card := by
    have h2 := card_filter_add_card_filter_not (s := (univ : Finset ι)) (fun i => i ∈ A)
    rw [card_univ, filter_mem_eq_inter, univ_inter] at h2
    rw [← h2]; push_cast; ring
  have e1 : ∀ x : ℝ, ∑ i, (if i ∈ A then 1 else x)
      = A.card + ((Fintype.card ι : ℝ) - A.card) * x := fun x => by
    rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, h1, filter_mem_eq_inter,
      univ_inter, mul_one]
  have e2 : ∀ i, (if i ∈ A then (1 : ℝ) else e) ^ p = if i ∈ A then 1 else e ^ p := fun i => by
    split_ifs <;> simp
  have e3 : G (fun i => if i ∈ A then (1 : ℝ) else e) ^ p
      = e ^ (p * ((Fintype.card ι : ℝ) - A.card) / Fintype.card ι) := by
    rw [G, prod_ite, prod_const_one, one_mul, prod_const, ← rpow_natCast, h1, ← rpow_mul he.le,
      ← rpow_mul he.le]
    congr 1; ring
  rw [D, e1, sum_congr rfl fun i _ => e2 i, e1, e3]
  ring

lemma tendsto_rpow {r : ℝ} (hr : 0 < r) :
    Filter.Tendsto (fun e : ℝ => e ^ r) (𝓝[>] 0) (𝓝 0) := by
  have h := (continuous_rpow_const hr.le).tendsto 0
  rw [zero_rpow hr.ne'] at h
  exact h.mono_left nhdsWithin_le_nhds

/-- For `0 < p < n/(n-1)`, `p ≠ 1`, some `t = (1, e, ..., e)` has `H_p < G`. -/
theorem exists_H_lt_G (hn : 1 < Fintype.card ι) (hp0 : 0 < p) (hp1 : p ≠ 1)
    (hp : p < (Fintype.card ι : ℝ) / (Fintype.card ι - 1)) :
    ∃ t : ι → ℝ, (∀ i, 0 < t i) ∧ H p t < G t := by
  classical
  have hn' : (1 : ℝ) < Fintype.card ι := by exact_mod_cast hn
  obtain ⟨i₀⟩ : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hpos : ∀ e : ℝ, 0 < e → ∀ i, 0 < if i ∈ ({i₀} : Finset ι) then (1 : ℝ) else e :=
    fun e he i => by split_ifs <;> linarith
  have hD := fun (e : ℝ) (he : 0 < e) => D_block (p := p) ({i₀} : Finset ι) he
  simp only [card_singleton, Nat.cast_one] at hD
  obtain ⟨b1, b2⟩ := den_sign (p := p) hn'
  set n : ℝ := (Fintype.card ι : ℝ) with hnd
  have hn0 : 0 < n := by linarith
  rw [lt_div_iff₀ (by linarith)] at hp
  rcases lt_or_gt_of_ne hp1 with h | h
  · -- `p < 1`
    have hc : 0 < n - n ^ p := by linarith [b2 h]
    have h1 := ((tendsto_rpow (div_pos hp0 hn0)).const_mul (n - 1)).eventually_lt_const
      (by rwa [mul_zero] : (n - 1) * 0 < n - n ^ p)
    obtain ⟨e, h1, h2 : 0 < e⟩ := (h1.and self_mem_nhdsWithin).exists
    refine ⟨_, hpos e h2, ?_⟩
    rw [(((order hn (hpos e h2)).2.1 hp0 h).2), hD e h2]
    have h3 : 1 ≤ (1 + (n - 1) * e) ^ p := one_le_rpow (by nlinarith) hp0.le
    have h4 : e ^ p = e ^ (p / n) * e ^ (p * (n - 1) / n) := by
      rw [← rpow_add h2]; congr 1; field_simp; ring
    have h5 : 0 < e ^ (p * (n - 1) / n) := rpow_pos_of_pos h2 _
    rw [h4]
    nlinarith
  · -- `1 < p < n/(n-1)`
    have hc := b1 h
    have hr : 0 < 1 - p * (n - 1) / n := by rw [sub_pos, div_lt_one hn0]; exact hp
    have h1 := ((tendsto_rpow hr).const_mul ((2 ^ p - 1) * (n - 1))).eventually_lt_const
      (by rwa [mul_zero] : (2 ^ p - 1) * (n - 1) * 0 < n ^ p - n)
    have h0 : ∀ᶠ e in 𝓝[>] (0 : ℝ), (n - 1) * e < 1 := by
      have : Filter.Tendsto (fun e : ℝ => (n - 1) * e) (𝓝 0) (𝓝 ((n - 1) * 0)) :=
        Filter.tendsto_id.const_mul _
      exact (this.mono_left nhdsWithin_le_nhds).eventually_lt_const (by simp)
    obtain ⟨e, ⟨h1, h0⟩, h2 : 0 < e⟩ := ((h1.and h0).and self_mem_nhdsWithin).exists
    refine ⟨_, hpos e h2, ?_⟩
    rw [(((order hn (hpos e h2)).1 h).2), hD e h2]
    have hu : 0 < (n - 1) * e := mul_pos (by linarith) h2
    have h3 := (convexOn_rpow h.le).2 (show (1 : ℝ) ∈ Set.Ici 0 by simp)
      (show (2 : ℝ) ∈ Set.Ici 0 by simp) (sub_nonneg.2 h0.le) hu.le (by ring)
    simp only [smul_eq_mul, one_rpow] at h3
    rw [show (1 - (n - 1) * e) * 1 + (n - 1) * e * 2 = 1 + (n - 1) * e by ring] at h3
    have h4 : e = e ^ (1 - p * (n - 1) / n) * e ^ (p * (n - 1) / n) := by
      rw [← rpow_add h2, sub_add_cancel, rpow_one]
    have h5 : 0 < e ^ (p * (n - 1) / n) := rpow_pos_of_pos h2 _
    have h6 : 0 < e ^ p := rpow_pos_of_pos h2 _
    have h7 : (2 ^ p - 1) * (n - 1) * e < (n ^ p - n) * e ^ (p * (n - 1) / n) := by
      calc (2 ^ p - 1) * (n - 1) * e
          = (2 ^ p - 1) * (n - 1) * e ^ (1 - p * (n - 1) / n) * e ^ (p * (n - 1) / n) := by
            rw [mul_assoc _ (e ^ _) (e ^ _), ← h4]
        _ < _ := mul_lt_mul_of_pos_right h1 h5
    nlinarith

/-- For `n ≥ 3` and `p > 0`, `p ≠ 1`, some `t = (1, 1, e, ..., e)` has `G < H_p`. -/
theorem exists_G_lt_H (hn : 3 ≤ Fintype.card ι) (hp0 : 0 < p) (hp1 : p ≠ 1) :
    ∃ t : ι → ℝ, (∀ i, 0 < t i) ∧ G t < H p t := by
  classical
  have hn' : (3 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
  obtain ⟨i₀, j₀, hij⟩ := Fintype.exists_pair_of_one_lt_card (α := ι) (by omega)
  have hpos : ∀ e : ℝ, 0 < e → ∀ i, 0 < if i ∈ ({i₀, j₀} : Finset ι) then (1 : ℝ) else e :=
    fun e he i => by split_ifs <;> linarith
  have hD := fun (e : ℝ) (he : 0 < e) => D_block (p := p) ({i₀, j₀} : Finset ι) he
  simp only [card_pair hij, Nat.cast_ofNat] at hD
  obtain ⟨b1, b2⟩ := den_sign (p := p) (n := 2) (by norm_num)
  set n : ℝ := (Fintype.card ι : ℝ) with hnd
  have hn0 : 0 < n := by linarith
  have hlim : Filter.Tendsto (fun e : ℝ => (2 + (n - 2) * e) ^ p - 2 - (n - 2) * e ^ p
      - (n ^ p - n) * e ^ (p * (n - 2) / n)) (𝓝[>] 0) (𝓝 (2 ^ p - 2)) := by
    have h1 : Filter.Tendsto (fun e : ℝ => (2 + (n - 2) * e) ^ p) (𝓝[>] 0) (𝓝 (2 ^ p)) := by
      have h2 : Continuous fun e : ℝ => (2 + (n - 2) * e) ^ p :=
        (continuous_rpow_const hp0.le).comp (by fun_prop)
      have h3 := h2.tendsto 0
      simp only [mul_zero, add_zero] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    have h2 := ((h1.sub_const 2).sub ((tendsto_rpow hp0).const_mul (n - 2))).sub
      ((tendsto_rpow (div_pos (mul_pos hp0 (by linarith : 0 < n - 2)) hn0)).const_mul (n ^ p - n))
    simpa using h2
  rcases lt_or_gt_of_ne hp1 with h | h
  · obtain ⟨e, h1, h2 : 0 < e⟩ :=
      ((hlim.eventually_lt_const (b2 h)).and self_mem_nhdsWithin).exists
    refine ⟨_, hpos e h2, ?_⟩
    rw [(((order (by omega) (hpos e h2)).2.1 hp0 h).1), hD e h2]
    exact h1
  · obtain ⟨e, h1, h2 : 0 < e⟩ :=
      ((hlim.eventually_const_lt (b1 h)).and self_mem_nhdsWithin).exists
    refine ⟨_, hpos e h2, ?_⟩
    rw [(((order (by omega) (hpos e h2)).1 h).1), hD e h2]
    exact h1

/-! ## The exact range, and the conjecture -/

/-- **`G ≤ H_p` for all positive `t` exactly if `p ≥ n/(n-1)`** (`n ≥ 3`). -/
theorem G_le_H_iff (hn : 3 ≤ Fintype.card ι) (hp0 : p ≠ 0) (hp1 : p ≠ 1) :
    (∀ t : ι → ℝ, (∀ i, 0 < t i) → G t ≤ H p t) ↔
      (Fintype.card ι : ℝ) / (Fintype.card ι - 1) ≤ p := by
  constructor
  · intro h
    by_contra! hp
    rcases lt_or_gt_of_ne hp0 with h0 | h0
    · classical
      obtain ⟨i, j, hij⟩ := Fintype.exists_pair_of_one_lt_card (α := ι) (by omega)
      have ht : ∀ m, 0 < if m = i then (1 : ℝ) else 2 := fun m => by split_ifs <;> norm_num
      exact (h _ ht).not_gt (H_lt_G h0 ht ⟨i, j, by simp [hij.symm]⟩)
    · obtain ⟨t, ht, h1⟩ := exists_H_lt_G (by omega) h0 hp1 hp
      exact (h t ht).not_gt h1
  · intro hp t ht
    by_cases h : ∃ i j, t i ≠ t j
    · exact (G_lt_H hn hp ht h).le
    · push Not at h
      exact (eq_of_const (by omega) hp0 hp1 ht h).le

/-- **`H_p ≤ G` for all positive `t` exactly if `p < 0`** (`n ≥ 3`). -/
theorem H_le_G_iff (hn : 3 ≤ Fintype.card ι) (hp0 : p ≠ 0) (hp1 : p ≠ 1) :
    (∀ t : ι → ℝ, (∀ i, 0 < t i) → H p t ≤ G t) ↔ p < 0 := by
  constructor
  · intro h
    by_contra! hp
    obtain ⟨t, ht, h1⟩ := exists_G_lt_H hn (lt_of_le_of_ne hp hp0.symm) hp1
    exact (h t ht).not_gt h1
  · intro hp t ht
    by_cases h : ∃ i j, t i ≠ t j
    · exact (H_lt_G hp ht h).le
    · push Not at h
      exact (eq_of_const (by omega) hp0 hp1 ht h).ge

/-- **The conjecture fails**, if it is read as "(23) holds exactly if `n^(p-1) ≥ p`". For `n ≥ 3` and `1 < p < n/(n-1)` the condition `n^(p-1) ≥ p` holds,
but the inequality (23), `G ≤ H_p`, does not hold for all `t`. -/
theorem conjecture_false (hn : 3 ≤ Fintype.card ι) (hp1 : 1 < p)
    (hp : p < (Fintype.card ι : ℝ) / (Fintype.card ι - 1)) :
    p ≤ (Fintype.card ι : ℝ) ^ (p - 1) ∧ ∃ t : ι → ℝ, (∀ i, 0 < t i) ∧ H p t < G t := by
  refine ⟨?_, exists_H_lt_G (by omega) (by linarith) hp1.ne' hp⟩
  have hn' : (3 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
  have h1 : 1 ≤ log (Fintype.card ι) := by
    rw [le_log_iff_exp_le (by linarith)]; linarith [exp_one_lt_d9]
  rw [rpow_def_of_pos (by linarith)]
  nlinarith [add_one_le_exp (log (Fintype.card ι) * (p - 1))]

/-- The example `n = 3`, `p = -1`, `t = (1, 1, 2)`: `H = 32/27`, and `H < G = 2^(1/3)`. -/
theorem example_neg : H (-1) ![(1 : ℝ), 1, 2] = 32 / 27 ∧
    H (-1) ![(1 : ℝ), 1, 2] < G ![(1 : ℝ), 1, 2] := by
  refine ⟨?_, H_lt_G (by norm_num) (fun i => by fin_cases i <;> simp) ⟨0, 2, by simp⟩⟩
  simp [H, Q, Fin.sum_univ_three, rpow_neg_one]
  norm_num

end PowerSumGeom

#print axioms PowerSumGeom.G_lt_H
#print axioms PowerSumGeom.H_lt_G
#print axioms PowerSumGeom.eq_of_const
#print axioms PowerSumGeom.exists_H_lt_G
#print axioms PowerSumGeom.exists_G_lt_H
#print axioms PowerSumGeom.G_le_H_iff
#print axioms PowerSumGeom.H_le_G_iff
#print axioms PowerSumGeom.conjecture_false
#print axioms PowerSumGeom.example_neg
