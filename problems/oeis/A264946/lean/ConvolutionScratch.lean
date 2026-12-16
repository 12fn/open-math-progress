import Mathlib
namespace A264946Proof
open PowerSeries Filter Finset
open scoped Topology
noncomputable section

lemma geometric_convolution_limit (b : ℕ → ℝ) (c r : ℝ)
    (hb : Tendsto b atTop (𝓝 c)) (hr : |r| < 1) :
    Tendsto (fun n : ℕ => ∑ k ∈ range (n+1),
      r^k * ((n:ℝ)+1)/((n-k:ℕ)+1) * b (n-k)) atTop (𝓝 (c/(1-r))) := by
  obtain ⟨M,hMpos,hM⟩ := (Metric.isBounded_range_of_tendsto b hb).exists_pos_norm_le
  let F : ℕ → ℕ → ℝ := fun n k =>
    if k ≤ n then r^k * ((n:ℝ)+1)/((n-k:ℕ)+1) * b (n-k) else 0
  have hpoint : ∀ k, Tendsto (fun n => F n k) atTop (𝓝 (r^k*c)) := by
    intro k
    have ht : Tendsto (fun n : ℕ => ((n-k:ℕ):ℝ)+1) atTop atTop :=
      tendsto_atTop_mono (fun n => by dsimp; linarith)
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_sub_atTop_nat k))
    have hratio := (tendsto_const_nhds.div_atTop ht :
      Tendsto (fun n : ℕ => (k:ℝ)/(((n-k:ℕ):ℝ)+1)) atTop (𝓝 0))
    have h := ((hratio.const_add 1).const_mul (r^k)).mul (hb.comp (tendsto_sub_atTop_nat k))
    simp only [add_zero, mul_one] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop k] with n hn
    dsimp [F]
    rw [if_pos hn]
    have hnk : ((n-k:ℕ):ℝ) = (n:ℝ)-k := Nat.cast_sub hn
    rw [hnk]
    have hpos : (n:ℝ)-(k:ℝ)+1 ≠ 0 := by
      have : (k:ℝ) ≤ n := by exact_mod_cast hn
      linarith
    field_simp <;> ring
  have hsum : Summable (fun k : ℕ => M*((k:ℝ)+1)*|r|^k) := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 (show ‖|r|‖ < 1 by simpa using hr)
    have h2 := summable_geometric_of_abs_lt_one (show abs (abs r) < 1 by simpa using hr)
    apply ((h1.add h2).mul_left M).congr
    intro k
    ring
  have hbound : ∀ n k, ‖F n k‖ ≤ M*((k:ℝ)+1)*|r|^k := by
    intro n k
    by_cases hk : k ≤ n
    · have hd : (0:ℝ) < ((n-k:ℕ):ℝ)+1 := by positivity
      have hnke : (n:ℝ)+1 = ((n-k:ℕ):ℝ)+1+(k:ℝ) := by rw [Nat.cast_sub hk]; ring
      have hbnd := hM (b (n-k)) ⟨n-k,rfl⟩
      have hrat : ((n:ℝ)+1)/(((n-k:ℕ):ℝ)+1) ≤ (k:ℝ)+1 := by
        rw [div_le_iff₀ hd, hnke]
        nlinarith [Nat.cast_nonneg (α := ℝ) (n-k)]
      simp only [F, if_pos hk, Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
        abs_of_nonneg (show (0:ℝ) ≤ (n:ℝ)+1 by positivity), abs_of_pos hd]
      rw [Real.norm_eq_abs] at hbnd
      calc
        _ = |r|^k * (((n:ℝ)+1)/(((n-k:ℕ):ℝ)+1)) * |b (n-k)| := by ring
        _ ≤ |r|^k * ((k:ℝ)+1) * M := by gcongr
        _ = _ := by ring
    · simp only [F, if_neg hk, norm_zero]
      positivity
  have ht := tendsto_tsum_of_dominated_convergence hsum hpoint (Eventually.of_forall hbound)
  have hs : (∑' k : ℕ, r^k*c) = c/(1-r) := by
    rw [tsum_mul_right, tsum_geometric_of_abs_lt_one hr]
    ring
  rw [hs] at ht
  apply ht.congr
  intro n
  rw [tsum_eq_sum (s := range (n+1)) (fun k hk => by simp [F, show ¬ k ≤ n by simpa using hk])]
  apply sum_congr rfl
  intro k hk
  simp [F, show k ≤ n by simpa using hk]

lemma normalization_succ {f : ℕ → ℝ} {c : ℝ}
    (h : Tendsto (fun n : ℕ => (n:ℝ)*f n/8^n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => ((n:ℝ)+1)*f n/8^n) atTop (𝓝 c) := by
  have hz := h.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  have hh := h.add hz
  simp only [add_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n:ℝ) ≠ 0 := by positivity
  field_simp <;> ring

lemma normalization_of_succ {f : ℕ → ℝ} {c : ℝ}
    (h : Tendsto (fun n : ℕ => ((n:ℝ)+1)*f n/8^n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => (n:ℝ)*f n/8^n) atTop (𝓝 c) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n => by linarith) (tendsto_natCast_atTop_atTop (R := ℝ))
  have hz := h.div_atTop ht
  have hh := h.sub hz
  simp only [sub_zero] at hh
  apply hh.congr
  intro n
  have hn' : (n:ℝ)+1 ≠ 0 := by positivity
  field_simp <;> ring

lemma coeff_geometric_mul_limit (p : PowerSeries ℝ) (r c : ℝ) (hr : |r| < 8)
    (hp : Tendsto (fun n : ℕ => (n:ℝ)*coeff n p/8^n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => (n:ℝ)*coeff n ((mk (fun k => r^k))*p)/8^n)
      atTop (𝓝 (c/(1-r/8))) := by
  have hr' : |r/8| < 1 := by rw [abs_div]; norm_num; linarith
  have h := geometric_convolution_limit (fun n : ℕ => ((n:ℝ)+1)*coeff n p/8^n) c (r/8)
    (normalization_succ hp) hr'
  apply normalization_of_succ
  apply h.congr
  intro n
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_mk]
  rw [Finset.mul_sum, Finset.sum_div]
  apply sum_congr rfl
  intro k hk
  have hkn : k ≤ n := by simpa using hk
  have hden : ((n-k:ℕ):ℝ)+1 ≠ 0 := by positivity
  have hpow : (8:ℝ)^n = 8^k*8^(n-k) := by rw [← pow_add, Nat.add_sub_of_le hkn]
  rw [div_pow, hpow]
  field_simp <;> ring
end
end A264946Proof
