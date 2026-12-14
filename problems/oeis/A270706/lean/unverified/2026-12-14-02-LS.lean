import Exp
namespace A270706
namespace Auxiliary
open Finset Real
open scoped ComplexConjugate
noncomputable abbrev e := A270706.wave

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4da091232d507f7575ebecb3894d51a476cb61a9/proofs/Erdos1109.erdos_1109.variants.konyagin_upper.R1.H1.R1.H2.R1.H2.lean#L15-L16 (via LTS Wiki)
lemma e_zero : e 0 = 1 := by
  simp [e]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4da091232d507f7575ebecb3894d51a476cb61a9/proofs/Erdos1109.erdos_1109.variants.konyagin_upper.R1.H1.R1.H2.R1.H2.lean#L18-L23 (via LTS Wiki)
lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e wave
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4da091232d507f7575ebecb3894d51a476cb61a9/proofs/Erdos1109.erdos_1109.variants.konyagin_upper.R1.H1.R1.H2.R1.H2.lean#L25-L31 (via LTS Wiki)
lemma norm_e (θ : ℝ) : ‖e θ‖ = 1 := by
  unfold e wave
  have h : 2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) = ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4da091232d507f7575ebecb3894d51a476cb61a9/proofs/Erdos1109.erdos_1109.variants.konyagin_upper.R1.H1.R1.H2.R1.H2.lean#L33-L37 (via LTS Wiki)
lemma e_neg (x : ℝ) : e (-x) = conj (e x) := by
  have h1 : e (-x) * e x = 1 := by
    rw [← e_add, neg_add_cancel, e_zero]
  have h2 : conj (e x) * e x = 1 := by simp [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_e]
  grind

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4da091232d507f7575ebecb3894d51a476cb61a9/proofs/Erdos1109.erdos_1109.variants.konyagin_upper.R1.H1.R1.H2.R1.H2.lean#L39-L40 (via LTS Wiki)
lemma e_sub (x y : ℝ) : e (x - y) = e x * conj (e y) := by
  rw [sub_eq_add_neg, e_add, e_neg]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4da091232d507f7575ebecb3894d51a476cb61a9/proofs/Erdos1109.erdos_1109.variants.konyagin_upper.R1.H1.R1.H2.R1.H2.lean#L42-L47 (via LTS Wiki)
lemma e_nat_mul (θ : ℝ) (n : ℕ) : e (θ * n) = (e θ) ^ n := by
  unfold e wave
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4da091232d507f7575ebecb3894d51a476cb61a9/proofs/Erdos1109.erdos_1109.variants.konyagin_upper.R1.H1.R1.H2.R1.H2.lean#L49-L52 (via LTS Wiki)
lemma e_int_add_one (θ : ℝ) : e (θ + 1) = e θ := by
  rw [e_add]
  have h1 : e 1 = 1 := by simp [e, wave]
  grind

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4da091232d507f7575ebecb3894d51a476cb61a9/proofs/Erdos1109.erdos_1109.variants.konyagin_upper.R1.H1.R1.H2.R1.H2.lean#L54-L56 (via LTS Wiki)
lemma e_int_sub_one (θ : ℝ) : e (θ - 1) = e θ := by
  have h := e_int_add_one (θ - 1)
  grind

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4da091232d507f7575ebecb3894d51a476cb61a9/proofs/Erdos1109.erdos_1109.variants.konyagin_upper.R1.H1.R1.H2.R1.H2.lean#L58-L103 (via LTS Wiki)
lemma two_abs_le_norm_e_sub_one {θ : ℝ} (hθ : |θ| ≤ 1 / 2) :
    2 * |θ| ≤ ‖e θ - 1‖ := by
  rcases eq_or_lt_of_le (abs_nonneg θ) with h0 | hpos
  · have hz : θ = 0 := abs_eq_zero.mp h0.symm
    simp [hz]
  by_cases hq : |θ| ≤ 1 / 4
  · have hy_pos : 0 < 2 * Real.pi * |θ| := by positivity
    have hy_lt2 : 2 * Real.pi * |θ| < 2 := by nlinarith [Real.pi_lt_four]
    have hsin_pos : 2 * |θ| ≤ Real.sin (2 * Real.pi * |θ|) := by
      have hcube := Real.sin_gt_sub_cube hy_pos
      have hsq : (2 * Real.pi * |θ|) ^ 2 ≤ 4 := by nlinarith
      have hpi3 : 3 < Real.pi := Real.pi_gt_three
      nlinarith
    have him : |(e θ - 1).im| = Real.sin (2 * Real.pi * |θ|) := by
      unfold e wave
      have h : 2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) = ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [h, Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.one_im, sub_zero]
      rcases le_or_gt 0 θ with hnn | hneg
      · grind
      · have hneg' : |θ| = -θ := abs_of_neg hneg
        have harg : 2 * Real.pi * θ = -(2 * Real.pi * |θ|) := by rw [hneg']; ring
        rw [harg, Real.sin_neg, abs_neg, abs_of_nonneg (by linarith [hsin_pos, abs_nonneg θ])]
    calc 2 * |θ| ≤ Real.sin (2 * Real.pi * |θ|) := hsin_pos
      _ = |(e θ - 1).im| := him.symm
      _ ≤ ‖e θ - 1‖ := Complex.abs_im_le_norm _
  · push Not at hq
    have hlo : Real.pi / 2 ≤ 2 * Real.pi * |θ| := by nlinarith [Real.pi_pos]
    have hhi : 2 * Real.pi * |θ| ≤ Real.pi := by nlinarith
    have hcos_abs : Real.cos (2 * Real.pi * |θ|) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hlo (by linarith [Real.pi_pos])
    have hcos_eq : Real.cos (2 * Real.pi * θ) = Real.cos (2 * Real.pi * |θ|) := by
      rcases le_or_gt 0 θ with hnn | hneg
      · rw [abs_of_nonneg hnn]
      · rw [abs_of_neg hneg, mul_neg, Real.cos_neg]
    have hre : (e θ - 1).re = Real.cos (2 * Real.pi * θ) - 1 := by
      unfold e wave
      have h : 2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) = ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [h, Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.one_re]
    have habs_re : 1 ≤ |(e θ - 1).re| := by grind
    calc 2 * |θ| ≤ 1 := by linarith
      _ ≤ |(e θ - 1).re| := habs_re
      _ ≤ ‖e θ - 1‖ := Complex.abs_re_le_norm _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4da091232d507f7575ebecb3894d51a476cb61a9/proofs/Erdos1109.erdos_1109.variants.konyagin_upper.R1.H1.R1.H2.R1.H2.lean#L105-L125 (via LTS Wiki)
lemma fejer_bound (H : ℕ) {θ : ℝ} (hpos : 0 < |θ|) (hhi : |θ| ≤ 1 / 2) :
    ‖∑ h ∈ range H, (e θ) ^ h‖ ^ 2 ≤ 1 / θ ^ 2 := by
  have hmul : (∑ h ∈ range H, (e θ) ^ h) * (e θ - 1) = (e θ) ^ H - 1 := geom_sum_mul (e θ) H
  have htop : ‖(e θ) ^ H - 1‖ ≤ 2 := by
    calc ‖(e θ) ^ H - 1‖ ≤ ‖(e θ) ^ H‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖e θ‖ ^ H + 1 := by simp
      _ = 2 := by rw [norm_e, one_pow]; norm_num
  have hbot : 2 * |θ| ≤ ‖e θ - 1‖ := two_abs_le_norm_e_sub_one hhi
  have hprod : ‖∑ h ∈ range H, (e θ) ^ h‖ * (2 * |θ|) ≤ 2 := by
    calc ‖∑ h ∈ range H, (e θ) ^ h‖ * (2 * |θ|)
        ≤ ‖∑ h ∈ range H, (e θ) ^ h‖ * ‖e θ - 1‖ :=
          mul_le_mul_of_nonneg_left hbot (norm_nonneg _)
      _ = ‖(∑ h ∈ range H, (e θ) ^ h) * (e θ - 1)‖ := (norm_mul _ _).symm
      _ = ‖(e θ) ^ H - 1‖ := by rw [hmul]
      _ ≤ 2 := htop
  have hle : ‖∑ h ∈ range H, (e θ) ^ h‖ ≤ 1 / |θ| := by
    rw [le_div_iff₀ hpos]
    grind
  have hsq : ‖∑ h ∈ range H, (e θ) ^ h‖ ^ 2 ≤ (1 / |θ|) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hle 2
  simpa [div_pow, sq_abs] using hsq

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4da091232d507f7575ebecb3894d51a476cb61a9/proofs/Erdos1109.erdos_1109.variants.konyagin_upper.R1.H1.R1.H2.R1.H2.lean#L127-L150 (via LTS Wiki)
lemma sum_inv_sq_le_two (N : ℕ) :
    ∑ m ∈ Icc 1 N, (1 : ℝ) / ((m : ℝ) ^ 2) ≤ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have aux : ∀ k : ℕ, ∑ m ∈ Icc 1 (k + 1), (1 : ℝ) / ((m : ℝ) ^ 2) ≤ 2 - 1 / ((k : ℝ) + 1) := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      have hsplit : Icc 1 (k + 2) = insert (k + 2) (Icc 1 (k + 1)) := by grind
      rw [hsplit, sum_insert (by simp)]
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hstep : (1 : ℝ) / (((k + 2 : ℕ) : ℝ) ^ 2) ≤ 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) := by
        push_cast
        rw [div_sub_div _ _ hk1.ne' hk2.ne', div_le_div_iff₀ (by positivity) (by positivity)]
        grind
      have hcast : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
      rw [hcast]
      linarith
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  have hk := aux k
  have hpos : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
  linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4da091232d507f7575ebecb3894d51a476cb61a9/proofs/Erdos1109.erdos_1109.variants.konyagin_upper.R1.H1.R1.H2.R1.H2.lean#L152-L185 (via LTS Wiki)
lemma ray_sum_le {ι : Type*} [DecidableEq ι] (U : Finset ι) (N : ℕ) (y : ι → ℝ)
    (hlo : ∀ x ∈ U, 1 ≤ y x) (hhi : ∀ x ∈ U, y x ≤ N)
    (hsep : ∀ x ∈ U, ∀ z ∈ U, x ≠ z → 1 ≤ |y x - y z|) :
    ∑ x ∈ U, (1 : ℝ) / (y x) ^ 2 ≤ 2 := by
  let m : ι → ℕ := fun x => ⌊y x⌋₊
  have hm_mem : ∀ x ∈ U, m x ∈ Icc 1 N := by
    intro x hx
    rw [mem_Icc]
    refine ⟨(Nat.le_floor_iff (by linarith [hlo x hx])).mpr (by simpa using hlo x hx), ?_⟩
    exact Nat.floor_le_of_le (hhi x hx)
  have hm_inj : Set.InjOn m (U : Set ι) := by
    intro x hx z hz heq
    by_contra hne
    have hxU : x ∈ U := mem_coe.mp hx
    have hzU : z ∈ U := mem_coe.mp hz
    have hx_lo : (m x : ℝ) ≤ y x := Nat.floor_le (by linarith [hlo x hxU])
    have hx_hi : y x < (m x : ℝ) + 1 := Nat.lt_floor_add_one (y x)
    have hz_lo : (m z : ℝ) ≤ y z := Nat.floor_le (by linarith [hlo z hzU])
    have hz_hi : y z < (m z : ℝ) + 1 := Nat.lt_floor_add_one (y z)
    grind
  have hterm : ∀ x ∈ U, (1 : ℝ) / (y x) ^ 2 ≤ (1 : ℝ) / ((m x : ℝ) ^ 2) := by
    intro x hx
    have hm1 : 1 ≤ m x := (mem_Icc.mp (hm_mem x hx)).1
    have hm_pos : (0 : ℝ) < (m x : ℝ) := by exact_mod_cast hm1
    have hm_le : (m x : ℝ) ≤ y x := Nat.floor_le (by linarith [hlo x hx])
    exact one_div_le_one_div_of_le (sq_pos_of_pos hm_pos) (pow_le_pow_left₀ hm_pos.le hm_le 2)
  calc ∑ x ∈ U, (1 : ℝ) / (y x) ^ 2
      ≤ ∑ x ∈ U, (1 : ℝ) / ((m x : ℝ) ^ 2) := sum_le_sum hterm
    _ = ∑ n ∈ U.image m, (1 : ℝ) / ((n : ℝ) ^ 2) :=
          (sum_image (f := fun n : ℕ => (1 : ℝ) / ((n : ℝ) ^ 2)) hm_inj).symm
    _ ≤ ∑ n ∈ Icc 1 N, (1 : ℝ) / ((n : ℝ) ^ 2) := by
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
        grind
    _ ≤ 2 := sum_inv_sq_le_two N

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4da091232d507f7575ebecb3894d51a476cb61a9/proofs/Erdos1109.erdos_1109.variants.konyagin_upper.R1.H1.R1.H2.R1.H2.lean#L187-L293 (via LTS Wiki)
lemma row_kernel_sum {ι : Type*} [DecidableEq ι] (J : Finset ι) (N : ℕ) (hN : 0 < N)
    (α : ι → ℝ)
    (h01 : ∀ x ∈ J, 0 < α x ∧ α x < 1)
    (hsep : ∀ x ∈ J, ∀ y ∈ J, x ≠ y → 1 / (N : ℝ) ≤ |α x - α y| ∧ 1 / (N : ℝ) ≤ 1 - |α x - α y|)
    {j : ι} (hj : j ∈ J) :
    ∑ k ∈ J, ‖∑ h ∈ range (2 * N), (e (α k - α j)) ^ h‖ ^ 2 ≤ 8 * (N : ℝ) ^ 2 := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  let β : ι → ℝ := fun k =>
    if α k - α j > 1 / 2 then α k - 1
    else if α j - α k > 1 / 2 then α k + 1
    else α k
  have hβj : β j = α j := by grind
  have hβ_eq_e : ∀ k, e (β k - α j) = e (α k - α j) := by
    intro k
    dsimp only [β]
    split_ifs with h1 h2
    · rw [show α k - 1 - α j = (α k - α j) - 1 by ring, e_int_sub_one]
    · rw [show α k + 1 - α j = (α k - α j) + 1 by ring, e_int_add_one]
    · rfl
  have hβ_half : ∀ k ∈ J, |β k - α j| ≤ 1 / 2 := by grind
  have hβ_cases : ∀ w, (β w = α w - 1 ∧ 1 / 2 < α w - α j) ∨
      (β w = α w + 1 ∧ 1 / 2 < α j - α w) ∨
      (β w = α w ∧ α w - α j ≤ 1 / 2 ∧ α j - α w ≤ 1 / 2) := by
    intro w
    dsimp only [β]
    split_ifs with h1 h2
    · exact Or.inl ⟨rfl, h1⟩
    · grind
    · grind
  have hβ_sep : ∀ x ∈ J, ∀ z ∈ J, x ≠ z → 1 / (N : ℝ) ≤ |β x - β z| := by grind
  let K : ι → ℝ := fun k => ‖∑ h ∈ range (2 * N), (e (α k - α j)) ^ h‖ ^ 2
  rw [← add_sum_erase J K hj]
  have hdiag : K j = 4 * (N : ℝ) ^ 2 := by
    have hsum : ∑ _h ∈ range (2 * N), (e (α j - α j)) ^ _h = ((2 * N : ℕ) : ℂ) := by
      simp
    dsimp only [K]
    rw [hsum, Complex.norm_natCast]
    grind
  let U := (J.erase j).filter (fun k => α j < β k)
  let L := (J.erase j).filter (fun k => β k ≤ α j)
  have hpart : ∑ k ∈ J.erase j, K k = (∑ k ∈ U, K k) + (∑ k ∈ L, K k) := by
    have h := sum_filter_add_sum_filter_not (J.erase j) (fun k => α j < β k) K
    simpa [U, L, not_lt] using h.symm
  have hK_le : ∀ k ∈ J.erase j, K k ≤ (N : ℝ) ^ 2 * ((1 : ℝ) / ((N : ℝ) * |β k - α j|) ^ 2) := by
    intro k hk
    obtain ⟨hk_ne, hkJ⟩ := mem_erase.mp hk
    have hsep_kj : 1 / (N : ℝ) ≤ |β k - α j| := by grind
    have hpos : 0 < |β k - α j| := lt_of_lt_of_le (by positivity) hsep_kj
    have hfb := fejer_bound (2 * N) hpos (hβ_half k hkJ)
    dsimp only [K]
    simp_rw [← hβ_eq_e k]
    refine hfb.trans_eq ?_
    grind
  have hU_sum : ∑ k ∈ U, K k ≤ 2 * (N : ℝ) ^ 2 := by
    have h1 : ∑ k ∈ U, K k ≤ (N : ℝ) ^ 2 * ∑ k ∈ U, (1 : ℝ) / ((N : ℝ) * (β k - α j)) ^ 2 := by
      rw [mul_sum]
      refine sum_le_sum fun k hk => ?_
      grind
    have hray : ∑ k ∈ U, (1 : ℝ) / ((N : ℝ) * (β k - α j)) ^ 2 ≤ 2 := by
      refine ray_sum_le U N (fun k => (N : ℝ) * (β k - α j)) ?_ ?_ ?_
      · intro k hk
        obtain ⟨hkE, hk_gt⟩ := mem_filter.mp hk
        obtain ⟨hk_ne, hkJ⟩ := mem_erase.mp hkE
        have h := hβ_sep k hkJ j hj hk_ne
        rw [hβj, abs_of_pos (sub_pos.mpr hk_gt)] at h
        linarith [(div_le_iff₀ hN_pos).mp h]
      · intro k hk
        obtain ⟨hkE, _⟩ := mem_filter.mp hk
        have hh := (abs_le.mp (hβ_half k (mem_erase.mp hkE).2)).2
        nlinarith
      · intro x hx z hz hne
        have hxJ := (mem_erase.mp (mem_filter.mp hx).1).2
        have hzJ := (mem_erase.mp (mem_filter.mp hz).1).2
        have h := hβ_sep x hxJ z hzJ hne
        have hmul : (N : ℝ) * (β x - α j) - (N : ℝ) * (β z - α j) = (N : ℝ) * (β x - β z) := by ring
        rw [hmul, abs_mul, abs_of_pos hN_pos]
        linarith [(div_le_iff₀ hN_pos).mp h]
    nlinarith
  have hL_sum : ∑ k ∈ L, K k ≤ 2 * (N : ℝ) ^ 2 := by
    have h1 : ∑ k ∈ L, K k ≤ (N : ℝ) ^ 2 * ∑ k ∈ L, (1 : ℝ) / ((N : ℝ) * (α j - β k)) ^ 2 := by
      rw [mul_sum]
      refine sum_le_sum fun k hk => ?_
      grind
    have hray : ∑ k ∈ L, (1 : ℝ) / ((N : ℝ) * (α j - β k)) ^ 2 ≤ 2 := by
      refine ray_sum_le L N (fun k => (N : ℝ) * (α j - β k)) ?_ ?_ ?_
      · intro k hk
        obtain ⟨hkE, hk_le⟩ := mem_filter.mp hk
        obtain ⟨hk_ne, hkJ⟩ := mem_erase.mp hkE
        have h := hβ_sep k hkJ j hj hk_ne
        rw [hβj] at h
        have habs : |β k - α j| = α j - β k := by grind
        rw [habs] at h
        linarith [(div_le_iff₀ hN_pos).mp h]
      · intro k hk
        obtain ⟨hkE, _⟩ := mem_filter.mp hk
        have hh := (abs_le.mp (hβ_half k (mem_erase.mp hkE).2)).1
        nlinarith
      · intro x hx z hz hne
        have hxJ := (mem_erase.mp (mem_filter.mp hx).1).2
        have hzJ := (mem_erase.mp (mem_filter.mp hz).1).2
        have h := hβ_sep x hxJ z hzJ hne
        have hmul : (N : ℝ) * (α j - β x) - (N : ℝ) * (α j - β z) = -((N : ℝ) * (β x - β z)) := by ring
        rw [hmul, abs_neg, abs_mul, abs_of_pos hN_pos]
        linarith [(div_le_iff₀ hN_pos).mp h]
    nlinarith
  rw [hdiag, hpart]
  linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4da091232d507f7575ebecb3894d51a476cb61a9/proofs/Erdos1109.erdos_1109.variants.konyagin_upper.R1.H1.R1.H2.R1.H2.lean#L295-L464 (via LTS Wiki)
lemma general_large_sieve {ι : Type*} [DecidableEq ι] (J : Finset ι)
    (N : ℕ) (hN : 0 < N) (A : Finset ℕ) (hA : A ⊆ Icc 1 N)
    (α : ι → ℝ)
    (h01 : ∀ x ∈ J, 0 < α x ∧ α x < 1)
    (hsep : ∀ x ∈ J, ∀ y ∈ J, x ≠ y → 1 / (N : ℝ) ≤ |α x - α y| ∧ 1 / (N : ℝ) ≤ 1 - |α x - α y|) :
    ∑ j ∈ J, ‖∑ a ∈ A, e (α j * a)‖ ^ 2 ≤ 8 * (N : ℝ) * A.card := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  let v : ι → ℂ := fun j => ∑ a ∈ A, e (α j * a)
  let S : ℝ := ∑ j ∈ J, ‖v j‖ ^ 2
  change S ≤ 8 * (N : ℝ) * A.card
  by_cases hS0 : S ≤ 0
  · nlinarith
  push Not at hS0
  let g : ℕ → ℂ := fun a => ∑ j ∈ J, conj (v j) * e (α j * a)
  have hS_complex : ((S : ℝ) : ℂ) = ∑ a ∈ A, g a := by
    dsimp only [S, g]
    push_cast
    have hv : ∀ j ∈ J, (‖v j‖ : ℂ) ^ 2 = conj (v j) * v j := by simp [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [sum_congr rfl hv]
    simp only [v, mul_sum]
    exact sum_comm
  have hS_le_sum : S ≤ ∑ a ∈ A, ‖g a‖ := by
    have h1 : S = ‖((S : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg hS0.le]
    rw [h1, hS_complex]
    exact norm_sum_le A g
  have hcs : (∑ a ∈ A, ‖g a‖) ^ 2 ≤ (A.card : ℝ) * ∑ a ∈ A, ‖g a‖ ^ 2 := by
    have h0 : 0 ≤ ∑ a ∈ A, ∑ b ∈ A, (‖g a‖ - ‖g b‖) ^ 2 :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∑ a ∈ A, ∑ b ∈ A, (‖g a‖ - ‖g b‖) ^ 2 =
        2 * (A.card : ℝ) * (∑ a ∈ A, ‖g a‖ ^ 2) - 2 * (∑ a ∈ A, ‖g a‖) ^ 2 := by
      simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul,
        ← mul_sum, ← sum_mul]
      ring
    grind
  have hA_le_Icc : ∑ a ∈ A, ‖g a‖ ^ 2 ≤ ∑ a ∈ Icc 1 N, ‖g a‖ ^ 2 :=
    sum_le_sum_of_subset_of_nonneg hA fun _ _ _ => sq_nonneg _
  let G : ℕ × ℕ → ℝ := fun p =>
    ‖∑ j ∈ J, conj (v j) * e (α j * p.1) * conj (e (α j * p.2))‖ ^ 2
  have hfiber : (N : ℝ) * ∑ a ∈ Icc 1 N, ‖g a‖ ^ 2 ≤
      ∑ p ∈ range (2 * N) ×ˢ range (2 * N), G p := by
    let Q : Finset (ℕ × ℕ) := Icc 1 N ×ˢ range N
    let φ : ℕ × ℕ → ℕ × ℕ := fun q => (q.2 + q.1, q.2)
    have hφ_inj : Set.InjOn φ (Q : Set (ℕ × ℕ)) := by aesop
    have hφ_sub : Q.image φ ⊆ range (2 * N) ×ˢ range (2 * N) := by grind
    have hG_φ : ∀ q ∈ Q, G (φ q) = ‖g q.1‖ ^ 2 := by
      rintro ⟨a, b⟩ _
      dsimp only [G, φ, g]
      congr 2
      refine sum_congr rfl fun j _ => ?_
      have hadd : e (α j * ((b + a : ℕ) : ℝ)) * conj (e (α j * b)) = e (α j * a) := by
        have h1 : α j * ((b + a : ℕ) : ℝ) = α j * a + α j * b := by push_cast; ring
        rw [h1, ← e_sub, add_sub_cancel_right]
      grind
    calc (N : ℝ) * ∑ a ∈ Icc 1 N, ‖g a‖ ^ 2
        = ∑ a ∈ Icc 1 N, ∑ _b ∈ range N, ‖g a‖ ^ 2 := by
            simp [sum_const, nsmul_eq_mul, mul_sum]
      _ = ∑ q ∈ Q, ‖g q.1‖ ^ 2 := by simp [Q, sum_product]
      _ = ∑ q ∈ Q, G (φ q) := sum_congr rfl fun q hq => (hG_φ q hq).symm
      _ = ∑ p ∈ Q.image φ, G p := (sum_image hφ_inj).symm
      _ ≤ ∑ p ∈ range (2 * N) ×ˢ range (2 * N), G p :=
          sum_le_sum_of_subset_of_nonneg hφ_sub fun _ _ _ => sq_nonneg _
  let K : ι → ι → ℝ := fun j k => ‖∑ h ∈ range (2 * N), (e (α k - α j)) ^ h‖ ^ 2
  have hK_symm : ∀ j k, K j k = K k j := by
    intro j k
    dsimp only [K]
    have hconj : ∑ h ∈ range (2 * N), (e (α j - α k)) ^ h =
        conj (∑ h ∈ range (2 * N), (e (α k - α j)) ^ h) := by
      rw [map_sum]
      refine sum_congr rfl fun h _ => ?_
      rw [map_pow, ← e_neg, neg_sub]
    rw [hconj, RCLike.norm_conj]
  have hdouble_expand : ∑ p ∈ range (2 * N) ×ˢ range (2 * N), G p ≤
      ∑ j ∈ J, ∑ k ∈ J, ‖v j‖ * ‖v k‖ * K j k := by
    have hG_re : ∀ p : ℕ × ℕ, G p =
        (∑ j ∈ J, ∑ k ∈ J, v j * conj (v k) *
          (e (α k - α j)) ^ p.1 * conj ((e (α k - α j)) ^ p.2)).re := by
      intro p
      dsimp only [G]
      have hnorm : ∀ z : ℂ, ‖z‖ ^ 2 = (conj z * z).re := by grind [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      rw [hnorm]
      congr 1
      rw [map_sum, sum_mul]
      refine sum_congr rfl fun j _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
      have h1 : ∀ m : ℕ, conj (e (α j * m)) * e (α k * m) = (e (α k - α j)) ^ m := by
        intro m
        rw [← e_nat_mul, mul_comm (conj _), ← e_sub]
        ring
      have h2 : e (α j * p.2) * conj (e (α k * p.2)) = conj ((e (α k - α j)) ^ p.2) := by grind [RingHomCompTriple.comp_apply, RingHom.id_apply]
      calc v j * conj (e (α j * p.1)) * e (α j * p.2) *
            (conj (v k) * e (α k * p.1) * conj (e (α k * p.2)))
          = v j * conj (v k) * (conj (e (α j * p.1)) * e (α k * p.1)) *
              (e (α j * p.2) * conj (e (α k * p.2))) := by ring
        _ = v j * conj (v k) * (e (α k - α j)) ^ p.1 * conj ((e (α k - α j)) ^ p.2) := by grind
    simp_rw [hG_re]
    rw [sum_product]
    simp_rw [← Complex.re_sum]
    have hswap : (∑ h₁ ∈ range (2 * N), ∑ h₂ ∈ range (2 * N),
        ∑ j ∈ J, ∑ k ∈ J, v j * conj (v k) *
          (e (α k - α j)) ^ h₁ * conj ((e (α k - α j)) ^ h₂)) =
        ∑ j ∈ J, ∑ k ∈ J, v j * conj (v k) * ((K j k : ℝ) : ℂ) := by
      rw [sum_comm]
      conv_lhs =>
        arg 2
        ext h₂
        rw [sum_comm]
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      conv_lhs =>
        arg 2
        ext h₂
        rw [sum_comm]
      rw [sum_comm]
      refine sum_congr rfl fun k _ => ?_
      rw [sum_comm]
      have hprod : ∀ (c z : ℂ),
          (∑ h₁ ∈ range (2 * N), ∑ h₂ ∈ range (2 * N), c * z ^ h₁ * conj (z ^ h₂)) =
          c * ((∑ h₁ ∈ range (2 * N), z ^ h₁) * conj (∑ h₂ ∈ range (2 * N), z ^ h₂)) := by
        intro c z
        rw [map_sum, sum_mul, mul_sum]
        refine sum_congr rfl fun h₁ _ => ?_
        rw [mul_sum, mul_sum]
        exact sum_congr rfl fun h₂ _ => by ring
      rw [hprod (v j * conj (v k)) (e (α k - α j))]
      congr 1
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hswap, Complex.re_sum]
    refine sum_le_sum fun j _ => ?_
    rw [Complex.re_sum]
    refine sum_le_sum fun k _ => ?_
    calc (v j * conj (v k) * (K j k : ℂ)).re
        ≤ ‖v j * conj (v k) * (K j k : ℂ)‖ := Complex.re_le_norm _
      _ = ‖v j‖ * ‖v k‖ * K j k := by
          rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real,
            Real.norm_of_nonneg (sq_nonneg _)]
  have hschur : ∑ j ∈ J, ∑ k ∈ J, ‖v j‖ * ‖v k‖ * K j k ≤ 8 * (N : ℝ) ^ 2 * S := by
    have h2 : 2 * ∑ j ∈ J, ∑ k ∈ J, ‖v j‖ * ‖v k‖ * K j k ≤
        ∑ j ∈ J, ∑ k ∈ J, (‖v j‖ ^ 2 + ‖v k‖ ^ 2) * K j k := by
      rw [mul_sum]
      refine sum_le_sum fun j _ => ?_
      rw [mul_sum]
      refine sum_le_sum fun k _ => ?_
      have hnn : 0 ≤ K j k := sq_nonneg _
      have hab : 2 * (‖v j‖ * ‖v k‖) ≤ ‖v j‖ ^ 2 + ‖v k‖ ^ 2 := by
        nlinarith [sq_nonneg (‖v j‖ - ‖v k‖)]
      nlinarith
    have hsymm_sum : ∑ j ∈ J, ∑ k ∈ J, ‖v k‖ ^ 2 * K j k =
        ∑ j ∈ J, ∑ k ∈ J, ‖v j‖ ^ 2 * K j k := by
      rw [sum_comm]
      refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
      rw [hK_symm]
    have hsplit_sum : ∑ j ∈ J, ∑ k ∈ J, (‖v j‖ ^ 2 + ‖v k‖ ^ 2) * K j k =
        2 * ∑ j ∈ J, ‖v j‖ ^ 2 * (∑ k ∈ J, K j k) := by
      simp only [add_mul, sum_add_distrib]
      rw [hsymm_sum]
      simp only [← mul_sum]
      ring
    have hrow : ∑ j ∈ J, ‖v j‖ ^ 2 * (∑ k ∈ J, K j k) ≤ 8 * (N : ℝ) ^ 2 * S := by
      dsimp only [S]
      rw [mul_sum]
      refine sum_le_sum fun j hj => ?_
      have hr := row_kernel_sum J N hN α h01 hsep hj
      nlinarith
    grind
  have hchain2 : ∑ a ∈ Icc 1 N, ‖g a‖ ^ 2 ≤ 8 * (N : ℝ) * S := by
    nlinarith
  nlinarith
end Auxiliary
end A270706
