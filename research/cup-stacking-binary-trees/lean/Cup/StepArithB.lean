/-
Step Theorem (proof.md, Theorem 7.2), Steps 2 and 3 over ℚ, for an arbitrary data set satisfying (N1)-(N5):
the real pairing `xhat`, the mixing weights `theta = theta0 + alpha u + beta w` on the dyadic grid, and the
bounds (7.2).
-/
import Cup.StepArithA

namespace Cup

open Finset

/-- dot product of two vectors of length 4 -/
def dot (z g : ℕ → ℚ) : ℚ := ∑ k ∈ range 4, z k * g k

theorem dot_split (z g : ℕ → ℚ) : dot z g = s1 z / 4 + ∑ k ∈ range 4, z k * (g k - 1 / 4) := by
  simp only [dot, s1, sum_range_succ, sum_range_zero]; ring

theorem dot_err (z g : ℕ → ℚ) (η : ℚ) (hg : ∀ k < 4, |g k - 1 / 4| ≤ η) :
    |∑ k ∈ range 4, z k * (g k - 1 / 4)| ≤ η * n1 z := by
  unfold n1
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hg k (mem_range.mp hk)) (abs_nonneg _)

theorem n1_nonneg (z : ℕ → ℚ) : 0 ≤ n1 z := sum_nonneg fun _ _ => abs_nonneg _

theorem abs_le_add (x y : ℚ) : |x| ≤ |y| + |x - y| := by
  have := abs_add_le y (x - y)
  rwa [add_sub_cancel] at this

theorem sEta_nonneg : (0 : ℚ) ≤ sEta := by norm_num [sEta, sGam, sEps, sV]

theorem sum_ite_pair (m a b : ℕ) (ha : a < m) (hb : b < 4) :
    ∑ c ∈ range m, ∑ k ∈ range 4, (if a = c ∧ b = k then (1 : ℚ) else 0) = 1 := by
  rw [sum_eq_single a, sum_eq_single b]
  · simp
  · intro k _ hne; rw [if_neg]; intro h; exact hne h.2.symm
  · intro h; exact absurd (mem_range.mpr hb) h
  · intro c _ hne; apply sum_eq_zero; intro k _; rw [if_neg]; intro h; exact hne h.1.symm
  · intro h; exact absurd (mem_range.mpr ha) h

section
variable (D : StepCase) (g : ℕ → ℕ → ℚ)

theorem StepCase.ed_mem (e : ℕ) (he : e < D.nE) : D.ed e ∈ D.E := by
  unfold StepCase.ed; rw [List.getD_eq_getElem _ _ he]; exact List.getElem_mem _

theorem lin_err (hg : ∀ c < D.m, ∀ k < 4, |g c k - 1 / 4| ≤ sEta) (a : ℕ → ℚ) (Z : ℕ → ℕ → ℚ) :
    |∑ c ∈ range D.m, a c * dot (Z c) (g c) - ∑ c ∈ range D.m, a c * s1 (Z c) / 4|
      ≤ sEta * ∑ c ∈ range D.m, |a c| * n1 (Z c) := by
  rw [← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c hc => ?_)
  have e : a c * dot (Z c) (g c) - a c * s1 (Z c) / 4 = a c * ∑ k ∈ range 4, Z c k * (g c k - 1 / 4) := by
    rw [dot_split]; ring
  rw [e, abs_mul]
  have := dot_err (Z c) (g c) sEta (hg c (mem_range.mp hc))
  calc _ ≤ |a c| * (sEta * n1 (Z c)) := mul_le_mul_of_nonneg_left this (abs_nonneg _)
    _ = sEta * (|a c| * n1 (Z c)) := by ring

/-- The real pairing `xhat_e = sum_c theta_c rho_(e,c) . g^c`  (`= (R (Yhat; betahat))_e`). -/
def xh (θ : ℕ → ℚ) (e : ℕ) : ℚ := ∑ c ∈ range D.m, θ c * dot (D.rho e c) (g c)

/-- `|Yhat|`, the sum of the entries of `Yhat_(c,k) = theta_c g^c_k`. -/
def Yt (θ : ℕ → ℚ) : ℚ := ∑ c ∈ range D.m, θ c * s1 (g c)

/-- `delta_j = (B xhat)_j - |Yhat|/8 = sum_c theta_c Dm_(j,c) . g^c`. -/
def delta (θ : ℕ → ℚ) (j : ℕ) : ℚ := ∑ c ∈ range D.m, θ c * dot (D.Dm j c) (g c)

theorem xh_lin (θ W : ℕ → ℚ) :
    ∑ e ∈ range D.nE, W e * xh D g θ e
      = ∑ c ∈ range D.m, θ c * ∑ k ∈ range 4, (∑ e ∈ range D.nE, W e * D.rho e c k) * g c k := by
  simp only [xh, dot, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun e _ => by ring

theorem A_rho (h1 : D.N1) (c0 k0 c k : ℕ) (hc0 : c0 < D.m) (hk0 : k0 < 4) (hc : c < D.m) (hk : k < 4) :
    ∑ e ∈ range D.nE, D.A c0 k0 e * D.rho e c k = if c = c0 ∧ k = k0 then 1 else 0 := by
  have ha := (h1 (4 * c + k) (by omega)).1 c0 hc0 k0 hk0
  have hb := (h1 (4 * D.m) (by omega)).1 c0 hc0 k0 hk0
  simp only [StepCase.rho, mul_add, sum_add_distrib, ← mul_div_assoc, ← sum_div]
  rw [ha, hb, if_neg (show ¬ (4 * c0 + k0 = 4 * D.m) by omega)]
  by_cases h : c = c0 ∧ k = k0
  · rw [if_pos h, if_pos (show 4 * c0 + k0 = 4 * c + k by omega)]; simp
  · rw [if_neg h, if_neg (show ¬ (4 * c0 + k0 = 4 * c + k) by omega)]; simp

theorem B_rho (j c k : ℕ) : ∑ e ∈ range D.nE, D.Bm j e * D.rho e c k = D.Dm j c k + 1 / 8 := by
  simp only [StepCase.rho, StepCase.Dm, StepCase.BR, mul_add, sum_add_distrib, ← mul_div_assoc, ← sum_div]
  ring

/-- `A xhat = Yhat` (from (N1)). -/
theorem A_xh (h1 : D.N1) (θ : ℕ → ℚ) (c0 k0 : ℕ) (hc0 : c0 < D.m) (hk0 : k0 < 4) :
    ∑ e ∈ range D.nE, D.A c0 k0 e * xh D g θ e = θ c0 * g c0 k0 := by
  rw [xh_lin]
  rw [sum_eq_single c0]
  · rw [sum_eq_single k0]
    · rw [A_rho D h1 c0 k0 c0 k0 hc0 hk0 hc0 hk0, if_pos ⟨rfl, rfl⟩]; ring
    · intro k hk hne
      rw [A_rho D h1 _ _ _ _ hc0 hk0 hc0 (mem_range.mp hk), if_neg (by tauto)]; ring
    · intro h; exact absurd (mem_range.mpr hk0) h
  · intro c hc hne
    apply mul_eq_zero_of_right
    apply sum_eq_zero; intro k hk
    rw [A_rho D h1 _ _ _ _ hc0 hk0 (mem_range.mp hc) (mem_range.mp hk), if_neg (by tauto)]; ring
  · intro h; exact absurd (mem_range.mpr hc0) h

/-- `(B xhat)_j = |Yhat|/8 + delta_j`. -/
theorem B_xh (θ : ℕ → ℚ) (j : ℕ) :
    ∑ e ∈ range D.nE, D.Bm j e * xh D g θ e = Yt D g θ / 8 + delta D g θ j := by
  rw [xh_lin, Yt, delta, sum_div, ← sum_add_distrib]
  refine sum_congr rfl fun c _ => ?_
  simp only [B_rho, dot, s1, sum_range_succ, sum_range_zero]; ring

/-- Every column of `A` sums to 2. -/
theorem A_colsum (hwf : D.WF) (y : ℕ → ℚ) :
    ∑ c ∈ range D.m, ∑ k ∈ range 4, ∑ e ∈ range D.nE, D.A c k e * y e = 2 * ∑ e ∈ range D.nE, y e := by
  have : ∀ c ∈ range D.m, ∑ k ∈ range 4, ∑ e ∈ range D.nE, D.A c k e * y e
      = ∑ e ∈ range D.nE, ∑ k ∈ range 4, D.A c k e * y e := fun c _ => sum_comm
  rw [sum_congr rfl this, sum_comm, mul_sum]
  refine sum_congr rfl fun e he => ?_
  obtain ⟨h1, h2, h3, h4⟩ := hwf.2.2.1 _ (D.ed_mem e (mem_range.mp he))
  simp only [StepCase.A, add_mul, sum_add_distrib, ← sum_mul]
  rw [sum_ite_pair _ _ _ h1 h2, sum_ite_pair _ _ _ h3 h4]; ring

/-- Every column of `B` sums to 1. -/
theorem B_colsum (hwf : D.WF) (y : ℕ → ℚ) :
    ∑ j ∈ range 4, ∑ e ∈ range D.nE, D.Bm j e * y e = ∑ e ∈ range D.nE, y e := by
  rw [sum_comm]
  refine sum_congr rfl fun e he => ?_
  obtain ⟨h1, h2, h3, h4⟩ := hwf.2.2.1 _ (D.ed_mem e (mem_range.mp he))
  have : ∑ j ∈ range 4, (if (D.ed e).j = j then (1 : ℚ) else 0) = 1 := by
    rw [sum_ite_eq]; simp [h4]
  simp only [StepCase.Bm, ← sum_mul, this, one_mul]

/-- `delta_0 + delta_1 + delta_2 + delta_3 = 0`. -/
theorem delta_sum (h1 : D.N1) (hwf : D.WF) (θ : ℕ → ℚ) : ∑ j ∈ range 4, delta D g θ j = 0 := by
  have e1 : ∑ j ∈ range 4, (Yt D g θ / 8 + delta D g θ j) = ∑ e ∈ range D.nE, xh D g θ e := by
    rw [← B_colsum D hwf]
    exact sum_congr rfl fun j _ => (B_xh D g θ j).symm
  have e2 : 2 * ∑ e ∈ range D.nE, xh D g θ e = Yt D g θ := by
    rw [← A_colsum D hwf, Yt]
    refine sum_congr rfl fun c hc => ?_
    rw [s1, mul_sum]
    exact sum_congr rfl fun k hk => A_xh D g h1 θ c k (mem_range.mp hc) (mem_range.mp hk)
  rw [sum_add_distrib] at e1
  simp only [sum_const, card_range, nsmul_eq_mul] at e1
  push_cast at e1
  linarith

theorem delta_lin (θ a b d : ℕ → ℚ) (α β : ℚ) (hθ : ∀ c, θ c = a c + α * b c + β * d c) (j : ℕ) :
    delta D g θ j = delta D g a j + α * delta D g b j + β * delta D g d j := by
  simp only [delta, hθ, add_mul, sum_add_distrib, mul_assoc, ← mul_sum]

/-! ### Non-negativity of the constants -/

theorem StepCase.dMj_nonneg (j : ℕ) : 0 ≤ D.dMj j :=
  mul_nonneg sEta_nonneg (sum_nonneg fun _ _ =>
    mul_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (n1_nonneg _))

theorem StepCase.dM_nonneg : 0 ≤ D.dM := le_max_of_le_left (D.dMj_nonneg 2)

theorem StepCase.ninv_nonneg : 0 ≤ D.ninv := le_max_of_le_left (add_nonneg (abs_nonneg _) (abs_nonneg _))

theorem StepCase.mu_nonneg (h3 : D.N3) : 0 ≤ D.mu :=
  div_nonneg D.ninv_nonneg (by have := h3.2; linarith)

theorem StepCase.e0j_nonneg (hwf : D.WF) (j : ℕ) : 0 ≤ D.e0j j :=
  mul_nonneg sEta_nonneg (sum_nonneg fun c hc =>
    mul_nonneg (hwf.2.2.2 c (mem_range.mp hc)) (n1_nonneg _))

theorem StepCase.astar_nonneg (h3 : D.N3) (hwf : D.WF) : 0 ≤ D.astar :=
  mul_nonneg (D.mu_nonneg h3) (le_max_of_le_left (D.e0j_nonneg hwf 2))

theorem StepCase.kM_nonneg : 0 ≤ D.kM :=
  add_nonneg (le_max_of_le_left (add_nonneg (abs_nonneg _) (abs_nonneg _))) D.dM_nonneg

/-! ### Step 2 -/

/-- `|e0_j| ≤ eta sum_c theta0_c ||Dm_(j,c)||` (uses (N2)). -/
theorem e0_bound (h2 : D.N2) (hwf : D.WF) (hg : ∀ c < D.m, ∀ k < 4, |g c k - 1 / 4| ≤ sEta)
    (j : ℕ) (hj : j < 4) (hj1 : 1 ≤ j) : |delta D g D.th0 j| ≤ D.e0j j := by
  have := lin_err D g hg D.th0 (D.Dm j)
  rw [← sum_div, h2.2 j hj hj1, zero_div, sub_zero] at this
  refine this.trans (le_of_eq ?_)
  unfold StepCase.e0j
  congr 1
  exact sum_congr rfl fun c hc => by rw [abs_of_nonneg (hwf.2.2.2 c (mem_range.mp hc))]

/-- The matrix `Mg` differs from `M0` by at most `dM` (row `j`). -/
theorem Mg_bound (hg : ∀ c < D.m, ∀ k < 4, |g c k - 1 / 4| ≤ sEta) (j : ℕ) :
    |delta D g D.uq j - D.M0u j| + |delta D g D.wq j - D.M0w j| ≤ D.dMj j := by
  have hu := lin_err D g hg D.uq (D.Dm j)
  have hw := lin_err D g hg D.wq (D.Dm j)
  have e : D.dMj j = sEta * ∑ c ∈ range D.m, |D.uq c| * n1 (D.Dm j c)
      + sEta * ∑ c ∈ range D.m, |D.wq c| * n1 (D.Dm j c) := by
    rw [StepCase.dMj, ← mul_add, ← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun c _ => by ring
  rw [e]
  exact add_le_add hu hw

/-- The solution `(alpha*, beta*)` of `Mg (alpha, beta)^T = -e0`, with `|alpha*|, |beta*| ≤ astar`. -/
theorem exists_star (h2 : D.N2) (h3 : D.N3) (hwf : D.WF)
    (hg : ∀ c < D.m, ∀ k < 4, |g c k - 1 / 4| ≤ sEta) :
    ∃ αs βs : ℚ, delta D g D.uq 2 * αs + delta D g D.wq 2 * βs = -delta D g D.th0 2 ∧
      delta D g D.uq 3 * αs + delta D g D.wq 3 * βs = -delta D g D.th0 3 ∧
      |αs| ≤ D.astar ∧ |βs| ≤ D.astar := by
  have hdet : D.det ≠ 0 := h3.1
  have hdef : D.det = D.M0u 2 * D.M0w 3 - D.M0w 2 * D.M0u 3 := rfl
  obtain ⟨αs, βs, q1, q2, b1, b2⟩ := solve2 (delta D g D.uq 2) (delta D g D.wq 2) (delta D g D.uq 3)
    (delta D g D.wq 3) (D.M0u 2) (D.M0w 2) (D.M0u 3) (D.M0w 3) (delta D g D.th0 2) (delta D g D.th0 3)
    (D.M0w 3 / D.det) (-D.M0w 2 / D.det) (-D.M0u 3 / D.det) (D.M0u 2 / D.det) D.ninv D.dM
    (by rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hdet, hdef]; ring)
    (by rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hdet]; ring)
    (by rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hdet]; ring)
    (by rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hdet, hdef]; ring)
    (by rw [neg_div, abs_neg]; exact le_max_left _ _)
    (by rw [neg_div, abs_neg]; exact le_max_right _ _)
    ((Mg_bound D g hg 2).trans (le_max_left _ _))
    ((Mg_bound D g hg 3).trans (le_max_right _ _))
    h3.2
  have hm : max |delta D g D.th0 2| |delta D g D.th0 3| ≤ max (D.e0j 2) (D.e0j 3) :=
    max_le_max (e0_bound D g h2 hwf hg 2 (by norm_num) (by norm_num))
      (e0_bound D g h2 hwf hg 3 (by norm_num) (by norm_num))
  have hb : D.ninv / (1 - D.ninv * D.dM) * max |delta D g D.th0 2| |delta D g D.th0 3| ≤ D.astar :=
    mul_le_mul_of_nonneg_left hm (D.mu_nonneg h3)
  exact ⟨αs, βs, q1, q2, b1.trans hb, b2.trans hb⟩

/-- Step 2 of Theorem 7.2: integer mixing weights `tZ c = 2^N theta_c`, with the bounds (7.2). -/
theorem exists_theta (h1 : D.N1) (h2 : D.N2) (h3 : D.N3) (h4 : D.N4) (hwf : D.WF)
    (hg : ∀ c < D.m, ∀ k < 4, |g c k - 1 / 4| ≤ sEta) :
    ∃ tZ : ℕ → ℤ, (∀ c < D.m, 0 < tZ c) ∧ (∀ c, Even (tZ c)) ∧ ∑ c ∈ range D.m, tZ c = 2 ^ 20 ∧
      (∀ c < D.m, |(tZ c : ℚ) / 2 ^ 20 - D.th0 c| ≤ D.zeta c) ∧
      ∀ j < 4, |delta D g (fun c => (tZ c : ℚ) / 2 ^ 20) j| ≤ 2 * D.kM / 2 ^ 20 := by
  obtain ⟨αs, βs, q1, q2, b1, b2⟩ := exists_star D g h2 h3 hwf hg
  obtain ⟨A, hA⟩ : ∃ A : ℤ, A = round (αs * 2 ^ 19) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℤ, B = round (βs * 2 ^ 19) := ⟨_, rfl⟩
  have hα : |(A : ℚ) / 2 ^ 19 - αs| ≤ 1 / 2 ^ 20 := by
    have := abs_sub_round (αs * 2 ^ 19)
    rw [← hA, abs_sub_comm] at this
    have e : (A : ℚ) / 2 ^ 19 - αs = (A - αs * 2 ^ 19) / 2 ^ 19 := by field_simp
    rw [e, abs_div, abs_of_pos (show (0 : ℚ) < 2 ^ 19 by norm_num), div_le_iff₀ (by norm_num)]
    norm_num at this ⊢
    linarith
  have hβ : |(B : ℚ) / 2 ^ 19 - βs| ≤ 1 / 2 ^ 20 := by
    have := abs_sub_round (βs * 2 ^ 19)
    rw [← hB, abs_sub_comm] at this
    have e : (B : ℚ) / 2 ^ 19 - βs = (B - βs * 2 ^ 19) / 2 ^ 19 := by field_simp
    rw [e, abs_div, abs_of_pos (show (0 : ℚ) < 2 ^ 19 by norm_num), div_le_iff₀ (by norm_num)]
    norm_num at this ⊢
    linarith
  obtain ⟨α, hαd⟩ : ∃ α : ℚ, α = (A : ℚ) / 2 ^ 19 := ⟨_, rfl⟩
  obtain ⟨β, hβd⟩ : ∃ β : ℚ, β = (B : ℚ) / 2 ^ 19 := ⟨_, rfl⟩
  rw [← hαd] at hα
  rw [← hβd] at hβ
  obtain ⟨tZ, htZ⟩ : ∃ tZ : ℕ → ℤ, tZ = fun c =>
      2 ^ 16 * D.th16.getD c 0 + 2 * A * D.u.getD c 0 + 2 * B * D.w.getD c 0 := ⟨_, rfl⟩
  have hθ : ∀ c, (tZ c : ℚ) / 2 ^ 20 = D.th0 c + α * D.uq c + β * D.wq c := by
    intro c
    rw [htZ, hαd, hβd]
    simp only [StepCase.th0, StepCase.uq, StepCase.wq]
    push_cast
    ring
  have ha0 := D.astar_nonneg h3 hwf
  have hαabs : |α| ≤ D.astar + 1 / 2 ^ 20 := by
    have := abs_le_add α αs; linarith
  have hβabs : |β| ≤ D.astar + 1 / 2 ^ 20 := by
    have := abs_le_add β βs; linarith
  have hzeta : ∀ c, |(tZ c : ℚ) / 2 ^ 20 - D.th0 c| ≤ D.zeta c := by
    intro c
    rw [hθ c]
    have e : D.th0 c + α * D.uq c + β * D.wq c - D.th0 c = D.uq c * α + D.wq c * β := by ring
    rw [e]
    exact abs_lin2 _ _ _ _ _ hαabs hβabs
  have hsum : ∑ c ∈ range D.m, (tZ c : ℚ) / 2 ^ 20 = 1 := by
    simp only [hθ, sum_add_distrib, ← mul_sum]
    rw [h4.2.1, h4.2.2.1, h4.2.2.2]; ring
  have hkM := D.kM_nonneg
  have hrow : ∀ j, j = 2 ∨ j = 3 →
      delta D g D.uq j * αs + delta D g D.wq j * βs = -delta D g D.th0 j →
      |delta D g (fun c => (tZ c : ℚ) / 2 ^ 20) j| ≤ D.kM / 2 ^ 20 := by
    intro j hj q
    rw [delta_lin D g _ D.th0 D.uq D.wq α β hθ j]
    have e : delta D g D.th0 j + α * delta D g D.uq j + β * delta D g D.wq j
        = delta D g D.uq j * (α - αs) + delta D g D.wq j * (β - βs) := by linarith
    rw [e]
    refine (abs_lin2 _ _ _ _ _ hα hβ).trans ?_
    have hb := Mg_bound D g hg j
    have t1 := abs_le_add (delta D g D.uq j) (D.M0u j)
    have t2 := abs_le_add (delta D g D.wq j) (D.M0w j)
    have t3 : |D.M0u j| + |D.M0w j| + D.dMj j ≤ D.kM := by
      unfold StepCase.kM StepCase.dM
      rcases hj with rfl | rfl
      · exact add_le_add (le_max_left _ _) (le_max_left _ _)
      · exact add_le_add (le_max_right _ _) (le_max_right _ _)
    rw [show D.kM / 2 ^ 20 = D.kM * (1 / 2 ^ 20) by ring]
    exact mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
  have d2 := hrow 2 (Or.inl rfl) q1
  have d3 := hrow 3 (Or.inr rfl) q2
  have d0 : delta D g (fun c => (tZ c : ℚ) / 2 ^ 20) 0 = 0 := by
    unfold delta
    refine sum_eq_zero fun c hc => ?_
    have : dot (D.Dm 0 c) (g c) = 0 := by
      unfold dot
      exact sum_eq_zero fun k hk => by rw [h2.1 c (mem_range.mp hc) k (mem_range.mp hk)]; ring
    rw [this]; ring
  have ds := delta_sum D g h1 hwf (fun c => (tZ c : ℚ) / 2 ^ 20)
  simp only [sum_range_succ, sum_range_zero] at ds
  have hK : D.kM / 2 ^ 20 ≤ 2 * D.kM / 2 ^ 20 := by
    rw [div_le_div_iff_of_pos_right (by norm_num)]; linarith
  refine ⟨tZ, ?_, ?_, ?_, fun c _ => hzeta c, ?_⟩
  · intro c hc
    have hz := abs_le.mp (hzeta c)
    have hp := h4.1 c hc
    have : (0 : ℚ) < (tZ c : ℚ) / 2 ^ 20 := by linarith
    have h' : (0 : ℚ) < (tZ c : ℚ) := by
      rwa [lt_div_iff₀ (by norm_num), zero_mul] at this
    exact_mod_cast h'
  · intro c
    refine ⟨2 ^ 15 * D.th16.getD c 0 + A * D.u.getD c 0 + B * D.w.getD c 0, ?_⟩
    rw [htZ]; ring
  · have h' : (∑ c ∈ range D.m, (tZ c : ℚ)) = 2 ^ 20 := by
      rw [← sum_div] at hsum
      rwa [div_eq_iff (by norm_num), one_mul] at hsum
    have : ((∑ c ∈ range D.m, tZ c : ℤ) : ℚ) = ((2 ^ 20 : ℤ) : ℚ) := by
      push_cast; exact h'
    exact_mod_cast this
  · intro j hj
    interval_cases j
    · rw [d0, abs_zero]; exact div_nonneg (by linarith) (by norm_num)
    · have e : delta D g (fun c => (tZ c : ℚ) / 2 ^ 20) 1
          = -delta D g (fun c => (tZ c : ℚ) / 2 ^ 20) 2 - delta D g (fun c => (tZ c : ℚ) / 2 ^ 20) 3 := by
        linarith
      rw [e]
      have := abs_sub (-delta D g (fun c => (tZ c : ℚ) / 2 ^ 20) 2) (delta D g (fun c => (tZ c : ℚ) / 2 ^ 20) 3)
      rw [abs_neg] at this
      have e2 : 2 * D.kM / 2 ^ 20 = D.kM / 2 ^ 20 + D.kM / 2 ^ 20 := by ring
      linarith
    · exact d2.trans hK
    · exact d3.trans hK

/-! ### Step 3 -/

/-- Step 3 of Theorem 7.2: the real pairing is non-negative (uses (N5)). -/
theorem xh_nonneg (h4 : D.N4) (h5 : D.N5) (hg : ∀ c < D.m, ∀ k < 4, |g c k - 1 / 4| ≤ sEta)
    (θ : ℕ → ℚ) (hθ : ∀ c < D.m, |θ c - D.th0 c| ≤ D.zeta c) (e : ℕ) (he : e < D.nE) :
    0 ≤ xh D g θ e := by
  refine (h5 e he).trans (sum_le_sum fun c hc => ?_)
  have hc' := mem_range.mp hc
  have hz := abs_le.mp (hθ c hc')
  have hp := h4.1 c hc'
  have herr := abs_le.mp (dot_err (D.rho e c) (g c) sEta (hg c hc'))
  have hdot : D.lo e c ≤ dot (D.rho e c) (g c) := by
    rw [dot_split, StepCase.lo]; linarith
  have hθ0 : 0 ≤ θ c := by linarith
  unfold StepCase.lam
  split_ifs with hlo
  · exact (mul_le_mul_of_nonneg_right (by linarith) hlo).trans (mul_le_mul_of_nonneg_left hdot hθ0)
  · rw [not_le] at hlo
    exact (mul_le_mul_of_nonpos_right (by linarith) hlo.le).trans (mul_le_mul_of_nonneg_left hdot hθ0)

/-- `|Yhat| ≥ 1 - 4 eta`. -/
theorem Yt_lower (hg : ∀ c < D.m, ∀ k < 4, |g c k - 1 / 4| ≤ sEta) (θ : ℕ → ℚ)
    (hθ0 : ∀ c < D.m, 0 ≤ θ c) (hsum : ∑ c ∈ range D.m, θ c = 1) : 1 - 4 * sEta ≤ Yt D g θ := by
  have : ∑ c ∈ range D.m, θ c * (1 - 4 * sEta) ≤ Yt D g θ := by
    refine sum_le_sum fun c hc => mul_le_mul_of_nonneg_left ?_ (hθ0 c (mem_range.mp hc))
    have h := hg c (mem_range.mp hc)
    have h0 := abs_le.mp (h 0 (by norm_num))
    have h1 := abs_le.mp (h 1 (by norm_num))
    have h2 := abs_le.mp (h 2 (by norm_num))
    have h3 := abs_le.mp (h 3 (by norm_num))
    simp only [s1, sum_range_succ, sum_range_zero]
    linarith
  rwa [← sum_mul, hsum, one_mul] at this

end

end Cup
