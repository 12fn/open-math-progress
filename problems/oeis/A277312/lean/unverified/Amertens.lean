import Awindow
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c660daf760d1c8aed5f8ff31efbf604df996df5e/proofs/Erdos980.erdos_980.variants.erdos_two.R1.H2.lean#L2130-L2841
namespace Erdos980Mertens

open Finset Filter ArithmeticFunction
open scoped BigOperators Classical Topology

section ChebyshevDyadic

private lemma dyadic_prime_block_le (k : ℕ) :
    ∑ p ∈ (Nat.primesBelow (2 ^ (k + 1))).filter (fun p => 2 ^ k ≤ p),
      Real.log (p : ℝ) / (p : ℝ) ≤ 3 := by
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hle : ∑ p ∈ (Nat.primesBelow (2 ^ (k + 1))).filter (fun p => 2 ^ k ≤ p),
      Real.log (p : ℝ) / (p : ℝ) ≤
      (∑ p ∈ (Nat.primesBelow (2 ^ (k + 1))).filter (fun p => 2 ^ k ≤ p),
        Real.log (p : ℝ)) / (2 : ℝ) ^ k := by
    rw [sum_div]
    refine sum_le_sum fun p hp => ?_
    have h2kp : (2 : ℝ) ^ k ≤ (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2
    have hprime : p.Prime := Nat.prime_of_mem_primesBelow (mem_filter.mp hp).1
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hprime.one_lt.le)
    exact div_le_div_of_nonneg_left hlog_nn h2k_pos h2kp
  have hsub : (Nat.primesBelow (2 ^ (k + 1))).filter (fun p => 2 ^ k ≤ p) ⊆
      (Ioc 0 (2 ^ (k + 1))).filter Nat.Prime := by
    intro p hp
    have hm := Nat.mem_primesBelow.mp (mem_filter.mp hp).1
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hm.2.pos, hm.1.le⟩, hm.2⟩
  have hth : ∑ p ∈ (Nat.primesBelow (2 ^ (k + 1))).filter (fun p => 2 ^ k ≤ p),
      Real.log (p : ℝ) ≤ Chebyshev.theta ((2 ^ (k + 1) : ℕ) : ℝ) := by
    rw [Chebyshev.theta, Nat.floor_natCast]
    exact sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
      Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_lt.le)
  have hbd := Chebyshev.theta_le_log4_mul_x (show (0 : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) by positivity)
  have hlog4 : Real.log 4 ≤ 3 / 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    linarith [Real.log_two_lt_d9]
  calc ∑ p ∈ (Nat.primesBelow (2 ^ (k + 1))).filter (fun p => 2 ^ k ≤ p),
        Real.log (p : ℝ) / (p : ℝ)
      ≤ Chebyshev.theta ((2 ^ (k + 1) : ℕ) : ℝ) / (2 : ℝ) ^ k :=
        hle.trans (div_le_div_of_nonneg_right hth h2k_pos.le)
    _ ≤ (Real.log 4 * ((2 ^ (k + 1) : ℕ) : ℝ)) / (2 : ℝ) ^ k :=
        div_le_div_of_nonneg_right hbd h2k_pos.le
    _ = 2 * Real.log 4 := by
        push_cast; rw [pow_succ]; field_simp [h2k_pos.ne']
    _ ≤ 3 := by linarith

/-- Elementary dyadic Chebyshev bound: `∑_{p ≤ U} log p / p ≤ 6 * log U + 3` for `U ≥ 1`. -/
theorem sum_prime_log_div_le {U : ℝ} (hU : 1 ≤ U) :
    ∑ p ∈ Nat.primesBelow (⌊U⌋₊ + 1), Real.log (p : ℝ) / (p : ℝ) ≤ 6 * Real.log U + 3 := by
  let K : ℕ := ⌊Real.log U / Real.log 2⌋₊ + 1
  have hU_lt : U < (2 : ℝ) ^ K := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlt : Real.log U / Real.log 2 < (K : ℝ) := by
      dsimp [K]; push_cast; exact Nat.lt_floor_add_one _
    have h1 : Real.log U < (K : ℝ) * Real.log 2 := (div_lt_iff₀ hlog2).mp hlt
    rw [← Real.log_pow] at h1
    exact (Real.log_lt_log_iff (by linarith) (by positivity)).mp h1
  have hfl_lt : ⌊U⌋₊ < 2 ^ K := by
    have : (⌊U⌋₊ : ℝ) < (2 : ℝ) ^ K := (Nat.floor_le (by linarith)).trans_lt hU_lt
    exact_mod_cast this
  have hdisj : Set.PairwiseDisjoint (range K : Set ℕ)
      (fun k => (Nat.primesBelow (2 ^ (k + 1))).filter (fun p => 2 ^ k ≤ p)) := by
    intro k1 _ k2 _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := Nat.mem_primesBelow.mp (mem_filter.mp hp1).1
    have h1' := (mem_filter.mp hp1).2
    have h2 := Nat.mem_primesBelow.mp (mem_filter.mp hp2).1
    have h2' := (mem_filter.mp hp2).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : 2 ^ (k1 + 1) ≤ 2 ^ k2 := Nat.pow_le_pow_right (by decide) hlt
      omega
    · have : 2 ^ (k2 + 1) ≤ 2 ^ k1 := Nat.pow_le_pow_right (by decide) hgt
      omega
  have hcover : Nat.primesBelow (⌊U⌋₊ + 1) ⊆
      (range K).biUnion (fun k => (Nat.primesBelow (2 ^ (k + 1))).filter (fun p => 2 ^ k ≤ p)) := by
    intro p hp
    obtain ⟨hplt, hpr⟩ := Nat.mem_primesBelow.mp hp
    have hp_lt_2K : p < 2 ^ K := by omega
    have hlog_lt : Nat.log 2 p < K := Nat.log_lt_of_lt_pow hpr.ne_zero hp_lt_2K
    refine mem_biUnion.mpr ⟨Nat.log 2 p, mem_range.mpr hlog_lt, mem_filter.mpr
      ⟨Nat.mem_primesBelow.mpr ⟨Nat.lt_pow_succ_log_self (by decide) p, hpr⟩,
       Nat.pow_log_le_self 2 hpr.ne_zero⟩⟩
  have hsum_le : ∑ p ∈ Nat.primesBelow (⌊U⌋₊ + 1), Real.log (p : ℝ) / (p : ℝ) ≤
      ∑ k ∈ range K, ∑ p ∈ (Nat.primesBelow (2 ^ (k + 1))).filter (fun p => 2 ^ k ≤ p),
        Real.log (p : ℝ) / (p : ℝ) := by
    rw [← sum_biUnion hdisj]
    exact sum_le_sum_of_subset_of_nonneg hcover fun p hp _ => by
      obtain ⟨_, _, hpf⟩ := mem_biUnion.mp hp
      have hpr := Nat.prime_of_mem_primesBelow (mem_filter.mp hpf).1
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)) (Nat.cast_nonneg _)
  calc ∑ p ∈ Nat.primesBelow (⌊U⌋₊ + 1), Real.log (p : ℝ) / (p : ℝ)
      ≤ ∑ _k ∈ range K, (3 : ℝ) := hsum_le.trans (sum_le_sum fun k _ => dyadic_prime_block_le k)
    _ = 3 * (K : ℝ) := by simp [mul_comm]
    _ ≤ 3 * (Real.log U / Real.log 2 + 1) := by
        gcongr
        dsimp [K]; push_cast
        have hfl := Nat.floor_le (show 0 ≤ Real.log U / Real.log 2 from
          div_nonneg (Real.log_nonneg hU) (Real.log_pos (by norm_num)).le)
        linarith
    _ ≤ 6 * Real.log U + 3 := by
        have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
        have hdiv : Real.log U / Real.log 2 ≤ 2 * Real.log U := by
          rw [div_le_iff₀ (by linarith)]
          nlinarith [Real.log_nonneg hU]
        linarith

/-- Elementary bound on `∑_{p ∈ F} log p / p^σ ≤ 12 / (σ - 1)` for `1 < σ ≤ 2` and prime `F`. -/
lemma sum_prime_log_div_rpow_le {σ : ℝ} (hσ1 : 1 < σ) (hσ2 : σ ≤ 2) (F : Finset ℕ)
    (hF : ∀ p ∈ F, p.Prime) :
    ∑ p ∈ F, Real.log (p : ℝ) / (p : ℝ) ^ σ ≤ 12 / (σ - 1) := by
  let M : ℕ := F.sup id + 1
  let K : ℕ := Nat.log 2 M + 1
  have hM_lt : M < 2 ^ K := Nat.lt_pow_succ_log_self (by decide) M
  have hF_sub : F ⊆
      (range K).biUnion (fun k => (Nat.primesBelow (2 ^ (k + 1))).filter (fun p => 2 ^ k ≤ p)) := by
    intro q hqF
    have hqpr : q.Prime := hF q hqF
    have hq_le : q < M := Nat.lt_succ_of_le (le_sup (f := id) hqF)
    have hq_lt : q < 2 ^ K := hq_le.trans hM_lt
    have hlog_lt : Nat.log 2 q < K := Nat.log_lt_of_lt_pow hqpr.ne_zero hq_lt
    refine mem_biUnion.mpr ⟨Nat.log 2 q, mem_range.mpr hlog_lt, mem_filter.mpr
      ⟨Nat.mem_primesBelow.mpr ⟨Nat.lt_pow_succ_log_self (by decide) q, hqpr⟩,
       Nat.pow_log_le_self 2 hqpr.ne_zero⟩⟩
  have hdisj : Set.PairwiseDisjoint (range K : Set ℕ)
      (fun k => (Nat.primesBelow (2 ^ (k + 1))).filter (fun p => 2 ^ k ≤ p)) := by
    intro k1 _ k2 _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := Nat.mem_primesBelow.mp (mem_filter.mp hp1).1
    have h1' := (mem_filter.mp hp1).2
    have h2 := Nat.mem_primesBelow.mp (mem_filter.mp hp2).1
    have h2' := (mem_filter.mp hp2).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : 2 ^ (k1 + 1) ≤ 2 ^ k2 := Nat.pow_le_pow_right (by decide) hlt
      omega
    · have : 2 ^ (k2 + 1) ≤ 2 ^ k1 := Nat.pow_le_pow_right (by decide) hgt
      omega
  have hblock (k : ℕ) :
      ∑ p ∈ (Nat.primesBelow (2 ^ (k + 1))).filter (fun p => 2 ^ k ≤ p),
        Real.log (p : ℝ) / (p : ℝ) ^ σ ≤ 3 * ((2 : ℝ) ^ (1 - σ)) ^ k := by
    have hsplit : ∀ p ∈ (Nat.primesBelow (2 ^ (k + 1))).filter (fun p => 2 ^ k ≤ p),
        Real.log (p : ℝ) / (p : ℝ) ^ σ ≤
          (Real.log (p : ℝ) / (p : ℝ)) * ((2 : ℝ) ^ (1 - σ)) ^ k := by
      intro p hp
      have hpr := Nat.prime_of_mem_primesBelow (mem_filter.mp hp).1
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hpr.pos
      have h2k_le : (2 : ℝ) ^ k ≤ (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2
      have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)
      have hrpow : (p : ℝ) ^ (1 - σ) ≤ ((2 : ℝ) ^ (1 - σ)) ^ k := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm,
          Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_nonpos (by positivity) h2k_le (by linarith)
      have heq : Real.log (p : ℝ) / (p : ℝ) ^ σ = (Real.log (p : ℝ) / (p : ℝ)) * (p : ℝ) ^ (1 - σ) := by
        rw [Real.rpow_sub hp_pos, Real.rpow_one]
        field_simp [hp_pos.ne', (Real.rpow_pos_of_pos hp_pos σ).ne']
      rw [heq]
      exact mul_le_mul_of_nonneg_left hrpow (div_nonneg hlog_nn hp_pos.le)
    calc ∑ p ∈ (Nat.primesBelow (2 ^ (k + 1))).filter (fun p => 2 ^ k ≤ p),
          Real.log (p : ℝ) / (p : ℝ) ^ σ
        ≤ ∑ p ∈ (Nat.primesBelow (2 ^ (k + 1))).filter (fun p => 2 ^ k ≤ p),
            (Real.log (p : ℝ) / (p : ℝ)) * ((2 : ℝ) ^ (1 - σ)) ^ k := sum_le_sum hsplit
      _ = (∑ p ∈ (Nat.primesBelow (2 ^ (k + 1))).filter (fun p => 2 ^ k ≤ p),
            Real.log (p : ℝ) / (p : ℝ)) * ((2 : ℝ) ^ (1 - σ)) ^ k := (sum_mul ..).symm
      _ ≤ 3 * ((2 : ℝ) ^ (1 - σ)) ^ k :=
          mul_le_mul_of_nonneg_right (dyadic_prime_block_le k) (by positivity)
  have hr_lt1 : (2 : ℝ) ^ (1 - σ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hr_nn : 0 ≤ (2 : ℝ) ^ (1 - σ) := by positivity
  have hgeom : ∑ k ∈ range K, ((2 : ℝ) ^ (1 - σ)) ^ k ≤ 1 / (1 - (2 : ℝ) ^ (1 - σ)) := by
    rw [geom_sum_eq hr_lt1.ne]
    have hden_pos : 0 < 1 - (2 : ℝ) ^ (1 - σ) := by linarith
    rw [show (((2 : ℝ) ^ (1 - σ)) ^ K - 1) / ((2 : ℝ) ^ (1 - σ) - 1) =
        (1 - ((2 : ℝ) ^ (1 - σ)) ^ K) / (1 - (2 : ℝ) ^ (1 - σ)) by
      field_simp [hden_pos.ne', (show (2 : ℝ) ^ (1 - σ) - 1 ≠ 0 by linarith)]; ring]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_nn K]) hden_pos.le
  have hden_lb : (σ - 1) / 4 ≤ 1 - (2 : ℝ) ^ (1 - σ) := by
    have heq : (2 : ℝ) ^ (1 - σ) = Real.exp (-((σ - 1) * Real.log 2)) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    rw [heq]
    set t := (σ - 1) * Real.log 2
    have ht_pos : 0 < t := mul_pos (by linarith) (Real.log_pos (by norm_num))
    have ht_le1 : t ≤ 1 := by
      dsimp [t]; nlinarith [Real.log_two_lt_d9]
    have hexp_le : Real.exp (-t) ≤ 1 - t / 2 := by
      have h1 : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
      rw [Real.exp_neg]
      have hexp_pos : 0 < Real.exp t := Real.exp_pos t
      rw [inv_le_comm₀ hexp_pos (by linarith)]
      have h2 : (1 - t / 2) * (1 + t) = 1 + t / 2 - t ^ 2 / 2 := by ring
      have h3 : 1 ≤ (1 - t / 2) * (1 + t) := by nlinarith
      have h4 : (1 - t / 2)⁻¹ ≤ 1 + t := (inv_le_iff_one_le_mul₀' (by linarith)).mpr h3
      exact h4.trans h1
    have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have ht_ge : (σ - 1) / 2 ≤ t := by dsimp [t]; nlinarith
    linarith
  calc ∑ p ∈ F, Real.log (p : ℝ) / (p : ℝ) ^ σ
      ≤ ∑ p ∈ (range K).biUnion (fun k =>
            (Nat.primesBelow (2 ^ (k + 1))).filter (fun p => 2 ^ k ≤ p)),
            Real.log (p : ℝ) / (p : ℝ) ^ σ :=
        sum_le_sum_of_subset_of_nonneg hF_sub fun p hp _ => by
          obtain ⟨_, _, hpf⟩ := mem_biUnion.mp hp
          have hpr := Nat.prime_of_mem_primesBelow (mem_filter.mp hpf).1
          exact div_nonneg (Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)) (by positivity)
    _ = ∑ k ∈ range K, ∑ p ∈ (Nat.primesBelow (2 ^ (k + 1))).filter (fun p => 2 ^ k ≤ p),
          Real.log (p : ℝ) / (p : ℝ) ^ σ := sum_biUnion hdisj
    _ ≤ ∑ k ∈ range K, 3 * ((2 : ℝ) ^ (1 - σ)) ^ k := sum_le_sum fun k _ => hblock k
    _ = 3 * ∑ k ∈ range K, ((2 : ℝ) ^ (1 - σ)) ^ k := (mul_sum ..).symm
    _ ≤ 3 * (1 / (1 - (2 : ℝ) ^ (1 - σ))) := mul_le_mul_of_nonneg_left hgeom (by norm_num)
    _ ≤ 3 * (1 / ((σ - 1) / 4)) := by gcongr
    _ = 12 / (σ - 1) := by field_simp [(show σ - 1 ≠ 0 by linarith)]; ring

end ChebyshevDyadic

section MertensAP

/-- Elementary lower bound `1 / (σ - 1) ≤ ‖riemannZeta σ‖` for `1 < σ`. -/
lemma riemannZeta_norm_ge {σ : ℝ} (hσ : 1 < σ) :
    1 / (σ - 1) ≤ ‖riemannZeta (σ : ℂ)‖ := by
  have hre : 1 < (σ : ℂ).re := by simpa using hσ
  rw [← LSeries_one_eq_riemannZeta hre]
  have hsum : Summable (fun n : ℕ => ((n : ℝ) ^ (-σ))) := by
    have h := Real.summable_nat_rpow_inv.mpr hσ
    refine h.congr fun n => ?_
    rw [Real.rpow_neg (Nat.cast_nonneg n)]
  let f : ℕ → ℝ := fun n => if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ)
  have hL_eq : LSeries (1 : ℕ → ℂ) (σ : ℂ) = ((∑' n : ℕ, f n : ℝ) : ℂ) := by
    rw [LSeries, Complex.ofReal_tsum]
    congr 1; ext n
    by_cases hn : n = 0
    · simp [f, hn]
    · simp only [LSeries.term_of_ne_zero hn, Pi.one_apply, f, hn, ↓reduceIte, one_div]
      rw [Real.rpow_neg (Nat.cast_nonneg n), Complex.ofReal_inv, Complex.ofReal_cpow (Nat.cast_nonneg n),
        Complex.ofReal_natCast]
  have hnn : 0 ≤ ∑' n : ℕ, f n :=
    tsum_nonneg fun n => by dsimp [f]; split_ifs <;> positivity
  rw [hL_eq, Complex.norm_real, Real.norm_of_nonneg hnn]
  change 1 / (σ - 1) ≤ ∑' n : ℕ, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ)
  have hsum_ite : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ)) :=
    Summable.of_nonneg_of_le
      (fun n => by split_ifs <;> first | exact le_rfl | exact Real.rpow_nonneg (Nat.cast_nonneg n) _)
      (fun n => by split_ifs <;> first | exact le_rfl | exact Real.rpow_nonneg (Nat.cast_nonneg n) _)
      hsum
  -- Compare finite partial sums with integral `∫_1^(M+1) t^(-σ) dt`
  have hfin : ∀ M : ℕ, 1 ≤ M →
      (1 - ((M + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) ≤
        ∑' n : ℕ, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ) := by
    intro M hM
    have hpart : (1 - ((M + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) ≤
        ∑ n ∈ Icc 1 M, (n : ℝ) ^ (-σ) := by
      have hstep : ∀ n ∈ Icc 1 M,
          ((n : ℝ) ^ (1 - σ) - ((n + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) ≤ (n : ℝ) ^ (-σ) := by
        intro n hn
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
        have hpos : (0 : ℝ) < n := by linarith
        have hderiv : ∀ t ∈ Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ),
            HasDerivAt (fun x : ℝ => x ^ (1 - σ) / (1 - σ)) (t ^ (-σ)) t := by
          intro t ht
          have htpos : 0 < t := lt_of_lt_of_le hpos ht.1
          have h1 := (Real.hasDerivAt_rpow_const (Or.inl htpos.ne') (p := 1 - σ)).div_const (1 - σ)
          have hne : (1 : ℝ) - σ ≠ 0 := by linarith
          have hval : (1 - σ) * t ^ (1 - σ - 1) / (1 - σ) = t ^ (-σ) := by
            rw [show 1 - σ - 1 = -σ by ring]; field_simp [hne]
          exact hval ▸ h1
        have hmvt := exists_hasDerivAt_eq_slope (fun x : ℝ => x ^ (1 - σ) / (1 - σ))
          (fun x : ℝ => x ^ (-σ)) (show (n : ℝ) < ((n + 1 : ℕ) : ℝ) by push_cast; linarith)
          (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
          (fun t ht => hderiv t (Set.Ioo_subset_Icc_self ht))
        obtain ⟨c, hc, hceq⟩ := hmvt
        have hdiff : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
        rw [hdiff, div_one] at hceq
        have hce : ((n : ℝ) ^ (1 - σ) - ((n + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) = c ^ (-σ) := by
          rw [hceq]
          have hne : σ - 1 ≠ 0 := by linarith
          have hne' : 1 - σ ≠ 0 := by linarith
          field_simp [hne, hne']; ring
        rw [hce]
        exact Real.rpow_le_rpow_of_nonpos hpos hc.1.le (by linarith)
      have htel : ∑ n ∈ Icc 1 M, ((n : ℝ) ^ (1 - σ) - ((n + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) =
          (1 - ((M + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) := by
        rw [← sum_div]
        congr 1
        clear hstep
        induction M, hM using Nat.le_induction with
        | base => simp; norm_num
        | succ k hk ih =>
          rw [show Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) by
            ext m; simp only [mem_Icc, mem_insert]; omega]
          rw [sum_insert (by simp), ih]; ring
      rw [← htel]
      exact sum_le_sum hstep
    calc (1 - ((M + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1)
        ≤ ∑ n ∈ Icc 1 M, (n : ℝ) ^ (-σ) := hpart
      _ = ∑ n ∈ Icc 1 M, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ) := by
          refine sum_congr rfl fun n hn => ?_
          have hn0 : n ≠ 0 := by rw [mem_Icc] at hn; omega
          simp [hn0]
      _ ≤ ∑' n : ℕ, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ) :=
          hsum_ite.sum_le_tsum (Icc 1 M) fun n _ => by
            split_ifs <;> first | exact le_rfl | exact Real.rpow_nonneg (Nat.cast_nonneg n) _
  have htend : Tendsto (fun M : ℕ => (1 - ((M + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1)) atTop
      (𝓝 (1 / (σ - 1))) := by
    have hpow : Tendsto (fun M : ℕ => ((M + 1 : ℕ) : ℝ) ^ (1 - σ)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (show 0 < σ - 1 by linarith)).comp
        (by
          have : Tendsto (fun M : ℕ => ((M + 1 : ℕ) : ℝ)) atTop atTop :=
            tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
          exact this) |> fun h => by
            convert h using 1; ext M; congr 1; ring
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub hpow
    rw [sub_zero] at h1
    exact h1.div_const (σ - 1)
  exact le_of_tendsto htend (eventually_atTop.mpr ⟨1, hfin⟩)

theorem principal_lb {l : ℕ} (hl : l.Prime) [NeZero l] :
    ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
      Real.log (1 / (σ - 1)) - Real.log 2 ≤ Real.log ‖LSeries (fun n : ℕ => (1 : DirichletCharacter ℂ l) n) (σ : ℂ)‖ := by
    intro σ hσ1 _hσ2
    have hre : 1 < (σ : ℂ).re := by simpa using hσ1
    have hchg := DirichletCharacter.LSeries_changeLevel (one_dvd l) (1 : DirichletCharacter ℂ 1) hre
    have h1eq : DirichletCharacter.changeLevel (one_dvd l) (1 : DirichletCharacter ℂ 1) =
        (1 : DirichletCharacter ℂ l) := map_one _
    rw [h1eq, hl.primeFactors, prod_singleton] at hchg
    have hL1 : LSeries (fun n : ℕ => (1 : DirichletCharacter ℂ 1) n) (σ : ℂ) = riemannZeta (σ : ℂ) := by
      rw [← LSeries_one_eq_riemannZeta hre]
      congr 1; ext n
      simp [MulChar.one_apply (isUnit_of_subsingleton _)]
    have h1l : (1 : DirichletCharacter ℂ 1) (l : ZMod 1) = 1 :=
      MulChar.one_apply (isUnit_of_subsingleton _)
    rw [hL1, h1l, one_mul] at hchg
    have hfac_lb : (1 / 2 : ℝ) ≤ ‖(1 : ℂ) - (l : ℂ) ^ (-(σ : ℂ))‖ := by
      have hl2 : (2 : ℝ) ≤ l := by exact_mod_cast hl.two_le
      have hnorm : ‖(l : ℂ) ^ (-(σ : ℂ))‖ ≤ 1 / 2 := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg,
          ← Complex.ofReal_cpow (Nat.cast_nonneg l), Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
        rw [Real.rpow_neg (Nat.cast_nonneg l)]
        calc ((l : ℝ) ^ σ)⁻¹ ≤ ((2 : ℝ) ^ σ)⁻¹ := by gcongr
          _ ≤ ((2 : ℝ) ^ (1 : ℝ))⁻¹ := by gcongr; norm_num
          _ = 1 / 2 := by norm_num
      have htri := norm_sub_norm_le (1 : ℂ) ((l : ℂ) ^ (-(σ : ℂ)))
      rw [norm_one] at htri
      linarith
    have hzeta := riemannZeta_norm_ge hσ1
    have hprod_lb : (1 / (σ - 1)) / 2 ≤ ‖LSeries (fun n : ℕ => (1 : DirichletCharacter ℂ l) n) (σ : ℂ)‖ := by
      rw [hchg, norm_mul]
      have h := mul_le_mul hzeta hfac_lb (by norm_num) (norm_nonneg _)
      linarith
    have hpos : 0 < (1 / (σ - 1)) / 2 := by
      have : 0 < σ - 1 := by linarith
      positivity
    calc Real.log (1 / (σ - 1)) - Real.log 2
        = Real.log ((1 / (σ - 1)) / 2) := (Real.log_div (by positivity) (by norm_num)).symm
      _ ≤ Real.log ‖LSeries (fun n : ℕ => (1 : DirichletCharacter ℂ l) n) (σ : ℂ)‖ := Real.log_le_log hpos hprod_lb

set_option maxHeartbeats 800000 in
theorem mertens_of_estimate {l : ℕ} (hl : l.Prime) [NeZero l]
    (C_char U : ℝ) (hU : 3 ≤ U)
    (hest : ∀ σ : ℝ, 1 < σ → σ ≤ 2 → σ = 1 + 1 / Real.log U →
      Real.log (1 / (σ - 1)) - C_char ≤
        ∑ χ : DirichletCharacter ℂ l, Real.log ‖LSeries (fun n : ℕ => χ n) (σ : ℂ)‖) :
      (1 / ((l - 1 : ℕ) : ℝ)) * Real.log (Real.log U) - (C_char / ((l - 1 : ℕ) : ℝ) + 14) ≤
        ∑ p ∈ (Nat.primesBelow (⌊U⌋₊ + 1)).filter (fun p => p % l = 1), (1 : ℝ) / (p : ℝ) := by
  have hl_tot : l.totient = l - 1 := Nat.totient_prime hl
  have hd_pos : (0 : ℝ) < ((l - 1 : ℕ) : ℝ) := by
    have := hl.two_le; exact_mod_cast (by omega : 0 < l - 1)
  -- Step 3: Relate `∑_χ log ‖LSeries χ σ‖` to `∑_{p ≡ 1 (mod l)} 1 / p^σ`
  have hprime_tsum_lb : ∀ σ : ℝ, 1 < σ → σ ≤ 2 → σ = 1 + 1 / Real.log U →
      (1 / ((l - 1 : ℕ) : ℝ)) * Real.log (1 / (σ - 1)) - (C_char / ((l - 1 : ℕ) : ℝ) + 2) ≤
        ∑' p : ℕ, if p.Prime ∧ p % l = 1 then (p : ℝ) ^ (-σ) else 0 := by
    intro σ hσ1 hσ2 hσe
    have hre : 1 < (σ : ℂ).re := by simpa using hσ1
    -- For each `χ`, `Real.log ‖LSeries χ σ‖ = (LSeries (fun n => χ n * Λ n / log n) σ).re`
    have hlog_eq (χ : DirichletCharacter ℂ l) :
        Real.log ‖LSeries (fun n : ℕ => χ n) (σ : ℂ)‖ =
          (LSeries (fun n : ℕ => χ n * (Λ n : ℂ) / (Real.log n : ℂ)) (σ : ℂ)).re := by
      rw [← DirichletCharacter.LSeries_eq_exp_LSeries χ hre, Complex.norm_exp, Real.log_exp]
    have hsumm_term (χ : DirichletCharacter ℂ l) :
        Summable (fun n : ℕ => LSeries.term (fun n : ℕ => χ n * (Λ n : ℂ) / (Real.log n : ℂ)) (σ : ℂ) n) := by
      have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) := by
        have h := Real.summable_nat_rpow_inv.mpr hσ1
        exact h.congr fun n => by rw [Real.rpow_neg (Nat.cast_nonneg n)]
      refine Summable.of_norm_bounded (g := fun n : ℕ => (n : ℝ) ^ (-σ)) h1 fun n => ?_
      by_cases hn : n = 0
      · simp [hn]; exact Real.rpow_nonneg le_rfl _
      · by_cases hn1 : n = 1
        · simp [hn1]
        · simp only [LSeries.term_of_ne_zero hn, norm_div, norm_mul, Complex.norm_real,
            Real.norm_eq_abs]
          have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
          have hΛ_le : |Λ n| ≤ Real.log (n : ℝ) := by
            rw [abs_of_nonneg vonMangoldt_nonneg]; exact vonMangoldt_le_log
          have hdiv_le : ‖χ n‖ * |Λ n| / |Real.log (n : ℝ)| ≤ 1 := by
            rw [abs_of_pos hlog_pos, div_le_one hlog_pos]
            calc ‖χ n‖ * |Λ n| ≤ 1 * Real.log (n : ℝ) :=
                  mul_le_mul (χ.norm_le_one _) hΛ_le (abs_nonneg _) zero_le_one
              _ = Real.log (n : ℝ) := one_mul _
          have hden : ‖(n : ℂ) ^ (σ : ℂ)‖ = (n : ℝ) ^ σ := by
            rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow (Nat.cast_nonneg n),
              Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          rw [hden, Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]
          calc ‖χ n‖ * |Λ n| / |Real.log (n : ℝ)| * ((n : ℝ) ^ σ)⁻¹
              ≤ 1 * ((n : ℝ) ^ σ)⁻¹ := mul_le_mul_of_nonneg_right hdiv_le (by positivity)
            _ = ((n : ℝ) ^ σ)⁻¹ := one_mul _
    -- Sum over `χ`
    have hsum_orth :
        ∑ χ : DirichletCharacter ℂ l, Real.log ‖LSeries (fun n : ℕ => χ n) (σ : ℂ)‖ =
          ((l - 1 : ℕ) : ℝ) * ∑' n : ℕ,
            if n % l = 1 then (Λ n / Real.log (n : ℝ)) * (n : ℝ) ^ (-σ) else 0 := by
      simp_rw [hlog_eq, LSeries]
      rw [← Complex.re_sum, ← Summable.tsum_finsetSum (fun χ _ => hsumm_term χ)]
      have hinner (n : ℕ) :
          ∑ χ : DirichletCharacter ℂ l,
            LSeries.term (fun m : ℕ => χ m * (Λ m : ℂ) / (Real.log m : ℂ)) (σ : ℂ) n =
          ((((l - 1 : ℕ) : ℝ) * (if n % l = 1 then (Λ n / Real.log (n : ℝ)) * (n : ℝ) ^ (-σ) else 0) : ℝ) : ℂ) := by
        by_cases hn : n = 0
        · simp [hn]
        · simp only [LSeries.term_of_ne_zero hn]
          have hpull : ∑ χ : DirichletCharacter ℂ l,
              (χ n * (Λ n : ℂ) / (Real.log n : ℂ)) / (n : ℂ) ^ (σ : ℂ) =
              (∑ χ : DirichletCharacter ℂ l, χ n) *
                (((Λ n : ℂ) / (Real.log n : ℂ)) / (n : ℂ) ^ (σ : ℂ)) := by
            rw [sum_mul]; refine sum_congr rfl fun χ _ => by ring
          rw [hpull, DirichletCharacter.sum_characters_eq ℂ (n : ZMod l), hl_tot]
          have hmod_iff : (n : ZMod l) = 1 ↔ n % l = 1 := by
            rw [show (1 : ZMod l) = ((1 : ℕ) : ZMod l) by simp, ZMod.natCast_eq_natCast_iff',
              Nat.mod_eq_of_lt hl.one_lt]
          by_cases hm : n % l = 1
          · rw [if_pos (hmod_iff.mpr hm), if_pos hm]
            rw [← Complex.ofReal_natCast (n := n), ← Complex.ofReal_cpow (Nat.cast_nonneg n),
              Real.rpow_neg (Nat.cast_nonneg n)]
            push_cast
            ring
          · rw [if_neg (mt hmod_iff.mp hm), if_neg hm]; simp
      simp_rw [hinner]
      rw [← Complex.ofReal_tsum, Complex.ofReal_re, tsum_mul_left]
    -- Split `n` into primes and prime powers `p^k` (`k ≥ 2`)
    have hsplit_pp :
        (∑' n : ℕ, if n % l = 1 then (Λ n / Real.log (n : ℝ)) * (n : ℝ) ^ (-σ) else 0) ≤
          (∑' p : ℕ, if p.Prime ∧ p % l = 1 then (p : ℝ) ^ (-σ) else 0) + 2 := by
      have hf_summ : Summable (fun n : ℕ =>
          if n % l = 1 then (Λ n / Real.log (n : ℝ)) * (n : ℝ) ^ (-σ) else 0) := by
        have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) := by
          have h := Real.summable_nat_rpow_inv.mpr hσ1
          exact h.congr fun n => by rw [Real.rpow_neg (Nat.cast_nonneg n)]
        refine Summable.of_nonneg_of_le (fun n => by
          split_ifs
          · by_cases hn : n ≤ 1
            · interval_cases n <;> simp
            · exact mul_nonneg (div_nonneg vonMangoldt_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))) (by positivity)
          · exact le_rfl) (fun n => ?_) h1
        split_ifs
        · by_cases hn : n ≤ 1
          · interval_cases n
            · simp; positivity
            · simp
          · have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
            calc (Λ n / Real.log (n : ℝ)) * (n : ℝ) ^ (-σ)
                ≤ 1 * (n : ℝ) ^ (-σ) := mul_le_mul_of_nonneg_right
                    ((div_le_one hlog_pos).mpr vonMangoldt_le_log) (by positivity)
              _ = (n : ℝ) ^ (-σ) := one_mul _
        · positivity
      have hp_summ : Summable (fun p : ℕ =>
          if p.Prime ∧ p % l = 1 then (p : ℝ) ^ (-σ) else 0) := by
        have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) := by
          have h := Real.summable_nat_rpow_inv.mpr hσ1
          exact h.congr fun n => by rw [Real.rpow_neg (Nat.cast_nonneg n)]
        exact Summable.of_nonneg_of_le
          (fun p => by split_ifs <;> first | exact le_rfl | exact Real.rpow_nonneg (Nat.cast_nonneg p) _)
          (fun p => by split_ifs <;> first | exact le_rfl | exact Real.rpow_nonneg (Nat.cast_nonneg p) _) h1
      -- Bound every finite sum over `n ∈ range N` by prime part + non-prime-power tail `≤ 2`
      apply hf_summ.tsum_le_of_sum_range_le
      intro N
      let S1 := (range N).filter Nat.Prime
      let S2 := (range N).filter (fun n => ¬ n.Prime)
      have hpart : (∑ n ∈ range N, if n % l = 1 then (Λ n / Real.log (n : ℝ)) * (n : ℝ) ^ (-σ) else 0) =
          (∑ n ∈ S1, if n % l = 1 then (Λ n / Real.log (n : ℝ)) * (n : ℝ) ^ (-σ) else 0) +
          (∑ n ∈ S2, if n % l = 1 then (Λ n / Real.log (n : ℝ)) * (n : ℝ) ^ (-σ) else 0) :=
        (sum_filter_add_sum_filter_not (range N) Nat.Prime _).symm
      rw [hpart]
      apply add_le_add
      · -- Prime terms `n ∈ S1`
        have h1 : ∑ n ∈ S1, (if n % l = 1 then (Λ n / Real.log (n : ℝ)) * (n : ℝ) ^ (-σ) else 0) =
            ∑ p ∈ S1, if p.Prime ∧ p % l = 1 then (p : ℝ) ^ (-σ) else 0 := by
          refine sum_congr rfl fun n hn => ?_
          have hnpr : n.Prime := (mem_filter.mp hn).2
          have hlog_ne : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hnpr.one_lt)).ne'
          by_cases hm : n % l = 1
          · rw [if_pos hm, if_pos ⟨hnpr, hm⟩, vonMangoldt_apply_prime hnpr, div_self hlog_ne, one_mul]
          · rw [if_neg hm, if_neg (by tauto)]
        rw [h1]
        exact hp_summ.sum_le_tsum S1 fun p _ => by split_ifs <;> positivity
      · -- Non-prime prime powers `p^k` (`k ≥ 2`)
        have hpp_le : ∀ n ∈ S2,
            (if n % l = 1 then (Λ n / Real.log (n : ℝ)) * (n : ℝ) ^ (-σ) else 0) ≤
              if IsPrimePow n ∧ ¬ n.Prime then (n : ℝ) ^ (-(1 : ℝ)) else 0 := by
          intro n hn
          have hnp : ¬ n.Prime := (mem_filter.mp hn).2
          by_cases hpp : IsPrimePow n
          · simp only [hpp, hnp, not_false_eq_true, and_self, ↓reduceIte]
            split_ifs
            · have hn2 : 2 ≤ n := hpp.two_le
              have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
              calc (Λ n / Real.log (n : ℝ)) * (n : ℝ) ^ (-σ)
                  ≤ 1 * (n : ℝ) ^ (-σ) := mul_le_mul_of_nonneg_right
                      ((div_le_one hlog_pos).mpr vonMangoldt_le_log) (by positivity)
                _ = (n : ℝ) ^ (-σ) := one_mul _
                _ ≤ (n : ℝ) ^ (-(1 : ℝ)) :=
                    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith)
            · positivity
          · simp only [hpp, false_and, ↓reduceIte]
            split_ifs
            · rw [vonMangoldt_eq_zero_iff.mpr hpp]; simp
            · exact le_rfl
        have hS2_le : ∑ n ∈ S2, (if IsPrimePow n ∧ ¬ n.Prime then (n : ℝ) ^ (-(1 : ℝ)) else 0) ≤ 2 := by
          -- Every non-prime prime power `n < N` is `p ^ (k + 2)` with `p < N`, `k < N`
          have hsub : S2.filter (fun n => IsPrimePow n ∧ ¬ n.Prime) ⊆
              ((Nat.primesBelow N) ×ˢ (range N)).image (fun pk : ℕ × ℕ => pk.1 ^ (pk.2 + 2)) := by
            intro n hn
            obtain ⟨hnS2, hpp, hnp⟩ := mem_filter.mp hn
            have hnN : n < N := mem_range.mp (mem_filter.mp hnS2).1
            rw [isPrimePow_nat_iff] at hpp
            obtain ⟨p, k, hp, hk, rfl⟩ := hpp
            have hk2 : 2 ≤ k := by
              by_contra! hlt
              have hk1 : k = 1 := by omega
              subst hk1; exact hnp (by simpa using hp)
            refine mem_image.mpr ⟨(p, k - 2), mem_product.mpr ⟨Nat.mem_primesBelow.mpr ⟨?_, hp⟩,
              mem_range.mpr ?_⟩, by congr 1; omega⟩
            · exact lt_of_le_of_lt (Nat.le_self_pow (by omega) p) hnN
            · have h2k : k < 2 ^ k := Nat.lt_two_pow_self
              have hpk : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
              omega
          rw [← sum_filter]
          calc ∑ n ∈ S2.filter (fun n => IsPrimePow n ∧ ¬ n.Prime), (n : ℝ) ^ (-(1 : ℝ))
              ≤ ∑ n ∈ ((Nat.primesBelow N) ×ˢ (range N)).image (fun pk : ℕ × ℕ => pk.1 ^ (pk.2 + 2)),
                  (n : ℝ) ^ (-(1 : ℝ)) :=
                sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
            _ ≤ ∑ pk ∈ (Nat.primesBelow N) ×ˢ (range N),
                  (((pk.1 ^ (pk.2 + 2) : ℕ) : ℝ) ^ (-(1 : ℝ))) :=
                sum_image_le_of_nonneg (f := fun n : ℕ => (n : ℝ) ^ (-(1 : ℝ))) fun _ _ => by positivity
            _ = ∑ p ∈ Nat.primesBelow N, ∑ k ∈ range N, ((p : ℝ)⁻¹ ^ (k + 2)) := by
                rw [sum_product]
                refine sum_congr rfl fun p _ => sum_congr rfl fun k _ => ?_
                rw [Real.rpow_neg_one, Nat.cast_pow, inv_pow]
            _ ≤ ∑ p ∈ Nat.primesBelow N, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
                refine sum_le_sum fun p hp => ?_
                have hpr := Nat.prime_of_mem_primesBelow hp
                have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
                have hp_inv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
                have hshift : ∑ k ∈ range N, ((p : ℝ)⁻¹) ^ (k + 2) =
                    ((p : ℝ)⁻¹) ^ 2 * ∑ k ∈ range N, ((p : ℝ)⁻¹) ^ k := by
                  rw [mul_sum]; refine sum_congr rfl fun k _ => by rw [pow_add]; ring
                rw [hshift, geom_sum_eq hp_inv_lt.ne]
                have h1 : (1 - ((p : ℝ)⁻¹) ^ N) / (1 - (p : ℝ)⁻¹) ≤ 1 / (1 - (p : ℝ)⁻¹) :=
                  div_le_div_of_nonneg_right (by linarith [pow_nonneg (inv_nonneg.mpr (by linarith : (0 : ℝ) ≤ p)) N])
                    (by linarith)
                have h2 : (((p : ℝ)⁻¹) ^ N - 1) / ((p : ℝ)⁻¹ - 1) =
                    (1 - ((p : ℝ)⁻¹) ^ N) / (1 - (p : ℝ)⁻¹) := by
                  rw [← neg_div_neg_eq]; congr 1 <;> ring
                rw [h2]
                calc ((p : ℝ)⁻¹) ^ 2 * ((1 - ((p : ℝ)⁻¹) ^ N) / (1 - (p : ℝ)⁻¹))
                    ≤ ((p : ℝ)⁻¹) ^ 2 * (1 / (1 - (p : ℝ)⁻¹)) :=
                      mul_le_mul_of_nonneg_left h1 (by positivity)
                  _ = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
                      field_simp [(show (p : ℝ) ≠ 0 by linarith), (show (p : ℝ) - 1 ≠ 0 by linarith)]
            _ ≤ ∑ m ∈ Icc 2 (N + 2), (1 : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) := by
                apply sum_le_sum_of_subset_of_nonneg
                · intro p hp
                  obtain ⟨hpN, hpr⟩ := Nat.mem_primesBelow.mp hp
                  exact mem_Icc.mpr ⟨hpr.two_le, by omega⟩
                · intro m hm _
                  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast (mem_Icc.mp hm).1
                  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
                  positivity
            _ ≤ 2 := by
                have htel : ∀ M : ℕ, 2 ≤ M →
                    ∑ m ∈ Icc 2 M, (1 : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) = 1 - 1 / (M : ℝ) := by
                  intro M hM
                  induction M, hM using Nat.le_induction with
                  | base => norm_num
                  | succ k hk ih =>
                    rw [show Icc 2 (k + 1) = insert (k + 1) (Icc 2 k) by
                      ext m; simp only [mem_Icc, mem_insert]; omega]
                    rw [sum_insert (by simp), ih]
                    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
                    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
                    push_cast; field_simp [hk0, hk1]; ring
                rw [htel (N + 2) (by omega)]
                have : (0 : ℝ) ≤ 1 / ((N + 2 : ℕ) : ℝ) := by positivity
                linarith
        exact (sum_le_sum hpp_le).trans hS2_le
    have h1 := hest σ hσ1 hσ2 hσe
    rw [hsum_orth] at h1
    have h2 : (Real.log (1 / (σ - 1)) - C_char) / ((l - 1 : ℕ) : ℝ) ≤
        ∑' n : ℕ, if n % l = 1 then (Λ n / Real.log (n : ℝ)) * (n : ℝ) ^ (-σ) else 0 :=
      (div_le_iff₀' hd_pos).mpr h1
    have h3 : (Real.log (1 / (σ - 1)) - C_char) / ((l - 1 : ℕ) : ℝ) =
        (1 / ((l - 1 : ℕ) : ℝ)) * Real.log (1 / (σ - 1)) - C_char / ((l - 1 : ℕ) : ℝ) := by ring
    linarith [h2, h3, hsplit_pp]
  have hlogU_gt1 : 1 < Real.log U := by
    have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (he.trans_le hU)
  let σ : ℝ := 1 + 1 / Real.log U
  have hσ1 : 1 < σ := by dsimp [σ]; linarith [show (0 : ℝ) < 1 / Real.log U by positivity]
  have hσ2 : σ ≤ 2 := by
    dsimp [σ]
    have : 1 / Real.log U ≤ 1 := (div_le_one (by linarith)).mpr hlogU_gt1.le
    linarith
  have hσ_sub : 1 / (σ - 1) = Real.log U := by
    dsimp [σ]; field_simp [(by linarith : Real.log U ≠ 0)]; ring
  have hlb := hprime_tsum_lb σ hσ1 hσ2 rfl
  rw [hσ_sub] at hlb
  -- Every finite sum of `1_{p prime, p ≡ 1 (l)} p^{-σ}` is bounded by `∑_{p ≤ U, p ≡ 1(l)} 1/p + 12`
  have hp_summ : Summable (fun p : ℕ =>
      if p.Prime ∧ p % l = 1 then (p : ℝ) ^ (-σ) else 0) := by
    have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) := by
      have h := Real.summable_nat_rpow_inv.mpr hσ1
      exact h.congr fun n => by rw [Real.rpow_neg (Nat.cast_nonneg n)]
    exact Summable.of_nonneg_of_le
      (fun p => by split_ifs <;> first | exact le_rfl | exact Real.rpow_nonneg (Nat.cast_nonneg p) _)
      (fun p => by split_ifs <;> first | exact le_rfl | exact Real.rpow_nonneg (Nat.cast_nonneg p) _) h1
  have htsum_ub : (∑' p : ℕ, if p.Prime ∧ p % l = 1 then (p : ℝ) ^ (-σ) else 0) ≤
      (∑ p ∈ (Nat.primesBelow (⌊U⌋₊ + 1)).filter (fun p => p % l = 1), (1 : ℝ) / (p : ℝ)) + 12 := by
    apply hp_summ.tsum_le_of_sum_range_le
    intro N
    let F := (range N).filter (fun p => p.Prime ∧ p % l = 1)
    have hrew : ∑ p ∈ range N, (if p.Prime ∧ p % l = 1 then (p : ℝ) ^ (-σ) else 0) =
        ∑ p ∈ F, (p : ℝ) ^ (-σ) := (sum_filter _ _).symm
    rw [hrew]
    let F_lo := F.filter (fun p => p ≤ ⌊U⌋₊)
    let F_hi := F.filter (fun p => ¬ p ≤ ⌊U⌋₊)
    rw [← sum_filter_add_sum_filter_not F (fun p => p ≤ ⌊U⌋₊)]
    apply add_le_add
    · -- `p ≤ U`: `p^(-σ) ≤ 1 / p`
      have hle_lo : ∑ p ∈ F_lo, (p : ℝ) ^ (-σ) ≤ ∑ p ∈ F_lo, (1 : ℝ) / (p : ℝ) := by
        refine sum_le_sum fun p hp => ?_
        have hpr : p.Prime := (mem_filter.mp (mem_filter.mp hp).1).2.1
        rw [one_div, ← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hpr.one_lt.le) (by linarith)
      have hsub : F_lo ⊆ (Nat.primesBelow (⌊U⌋₊ + 1)).filter (fun p => p % l = 1) := by
        intro p hp
        obtain ⟨hpF, hple⟩ := mem_filter.mp hp
        obtain ⟨_, hpr, hmod⟩ := mem_filter.mp hpF
        exact mem_filter.mpr ⟨Nat.mem_primesBelow.mpr ⟨Nat.lt_succ_of_le hple, hpr⟩, hmod⟩
      exact hle_lo.trans (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
    · -- `p > U`: `p^(-σ) ≤ (log p / p^σ) / log U`, summed `≤ 12`
      have hhi_pr : ∀ p ∈ F_hi, p.Prime := fun p hp =>
        (mem_filter.mp (mem_filter.mp hp).1).2.1
      have hhi_le : ∀ p ∈ F_hi,
          (p : ℝ) ^ (-σ) ≤ (Real.log (p : ℝ) / (p : ℝ) ^ σ) / Real.log U := by
        intro p hp
        have hgt : U < (p : ℝ) := by
          have h1 : ⌊U⌋₊ < p := by have := (mem_filter.mp hp).2; omega
          exact (Nat.lt_floor_add_one U).trans_le (by exact_mod_cast h1)
        have hlog_ge : Real.log U ≤ Real.log (p : ℝ) := Real.log_le_log (by linarith) hgt.le
        rw [Real.rpow_neg (Nat.cast_nonneg _), ← one_div]
        rw [le_div_iff₀ (by linarith), div_mul_eq_mul_div, one_mul]
        exact div_le_div_of_nonneg_right hlog_ge (by positivity)
      calc ∑ p ∈ F_hi, (p : ℝ) ^ (-σ)
          ≤ ∑ p ∈ F_hi, (Real.log (p : ℝ) / (p : ℝ) ^ σ) / Real.log U := sum_le_sum hhi_le
        _ = (∑ p ∈ F_hi, Real.log (p : ℝ) / (p : ℝ) ^ σ) / Real.log U := (sum_div ..).symm
        _ ≤ (12 / (σ - 1)) / Real.log U :=
            div_le_div_of_nonneg_right (sum_prime_log_div_rpow_le hσ1 hσ2 F_hi hhi_pr) (by linarith)
        _ = 12 := by
            have : σ - 1 = 1 / Real.log U := by dsimp [σ]; ring
            rw [this]; field_simp [(by linarith : Real.log U ≠ 0)]
  linarith

set_option maxHeartbeats 800000 in
/-- Mertens lower bound in the progression `p ≡ 1 (mod l)` for any prime `l`. -/
theorem mertens_ap_lower {l : ℕ} (hl : l.Prime) :
    ∃ C : ℝ, ∀ U : ℝ, 3 ≤ U →
      (1 / ((l - 1 : ℕ) : ℝ)) * Real.log (Real.log U) - C ≤
        ∑ p ∈ (Nat.primesBelow (⌊U⌋₊ + 1)).filter (fun p => p % l = 1), (1 : ℝ) / (p : ℝ) := by
  have : NeZero l := ⟨hl.ne_zero⟩
  have hl_tot : l.totient = l - 1 := Nat.totient_prime hl
  have hd_pos : (0 : ℝ) < ((l - 1 : ℕ) : ℝ) := by
    have := hl.two_le; exact_mod_cast (by omega : 0 < l - 1)
  -- Step 1: Uniform lower bound on `Real.log ‖LSeries χ σ‖` for `1 < σ ≤ 2` and `χ ≠ 1`
  have hchar_lb : ∀ χ : DirichletCharacter ℂ l, χ ≠ 1 →
      ∃ c : ℝ, ∀ σ : ℝ, 1 < σ → σ ≤ 2 → c ≤ Real.log ‖LSeries (fun n : ℕ => χ n) (σ : ℂ)‖ := by
    intro χ hχ
    have hcont : Continuous (fun σ : ℝ => ‖DirichletCharacter.LFunction χ (σ : ℂ)‖) :=
      (DirichletCharacter.differentiable_LFunction hχ).continuous.comp Complex.continuous_ofReal
        |>.norm
    have hcomp : IsCompact (Set.Icc (1 : ℝ) 2) := isCompact_Icc
    have hne : (Set.Icc (1 : ℝ) 2).Nonempty := ⟨1, by norm_num⟩
    obtain ⟨σ₀, hσ₀_mem, hσ₀_min⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
    have hpos : 0 < ‖DirichletCharacter.LFunction χ (σ₀ : ℂ)‖ := by
      rw [norm_pos_iff]
      exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ) (by simpa using hσ₀_mem.1)
    refine ⟨Real.log ‖DirichletCharacter.LFunction χ (σ₀ : ℂ)‖, fun σ hσ1 hσ2 => ?_⟩
    rw [← DirichletCharacter.LFunction_eq_LSeries χ (by simpa using hσ1)]
    exact Real.log_le_log hpos (hσ₀_min ⟨hσ1.le, hσ2⟩)
  have htriv_lb := principal_lb hl
  -- Aggregate lower bound over all characters mod `l`
  choose cχ hcχ using fun χ : {χ : DirichletCharacter ℂ l // χ ≠ 1} => hchar_lb χ.1 χ.2
  let C_char : ℝ := Real.log 2 + ∑ χ : {χ : DirichletCharacter ℂ l // χ ≠ 1}, |cχ χ|
  have hsum_log_lb : ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
      Real.log (1 / (σ - 1)) - C_char ≤
        ∑ χ : DirichletCharacter ℂ l, Real.log ‖LSeries (fun n : ℕ => χ n) (σ : ℂ)‖ := by
    intro σ hσ1 hσ2
    rw [← add_sum_erase _ _ (mem_univ (1 : DirichletCharacter ℂ l))]
    have htriv := htriv_lb σ hσ1 hσ2
    have hrest : -(∑ χ : {χ : DirichletCharacter ℂ l // χ ≠ 1}, |cχ χ|) ≤
        ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ l), Real.log ‖LSeries (fun n : ℕ => χ n) (σ : ℂ)‖ := by
      rw [← sum_neg_distrib]
      have hbij : ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ l), Real.log ‖LSeries (fun n : ℕ => χ n) (σ : ℂ)‖ =
          ∑ χ : {χ : DirichletCharacter ℂ l // χ ≠ 1}, Real.log ‖LSeries (fun n : ℕ => χ.1 n) (σ : ℂ)‖ := by
        symm
        refine Finset.sum_bij (fun χ _ => χ.1) (fun χ _ => mem_erase.mpr ⟨χ.2, mem_univ _⟩)
          (fun a _ b _ h => Subtype.ext h)
          (fun χ hχ => ⟨⟨χ, (mem_erase.mp hχ).1⟩, mem_univ _, rfl⟩) (fun _ _ => rfl)
      rw [hbij]
      exact sum_le_sum fun χ _ => (neg_abs_le (cχ χ)).trans (hcχ χ σ hσ1 hσ2)
    dsimp [C_char]
    linarith
  -- Step 4: Set `σ = 1 + 1 / log U` and bound tail `p > U` via `sum_prime_log_div_rpow_le`
  refine ⟨C_char / ((l - 1 : ℕ) : ℝ) + 14, fun U hU => ?_⟩
  exact mertens_of_estimate hl C_char U hU (fun σ h h' _ => hsum_log_lb σ h h')

end MertensAP
end Erdos980Mertens
