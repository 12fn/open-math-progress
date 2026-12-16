import Hsplit
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma tall_cut {R : ℕ} (hR : 2 ≤ R) (hr : 1 ≤ Real.log R) :
    ∃ T : ℕ, R ≤ T ∧ (R:ℝ) * Real.log R ≤ T ∧
      totalShare T ≤ Real.log R + 2*Real.log (Real.log R) + 15 := by
  let T := ⌈(R:ℝ)*Real.log R⌉₊
  have hr1 : (1:ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R by omega)
  have hr0 : 0 < (R:ℝ) := by linarith
  have hl : 0 < Real.log R := by linarith
  have ht : (R:ℝ)*Real.log R ≤ T := Nat.le_ceil _
  have hT : R ≤ T := Nat.cast_le (α:=ℝ) |>.mp ((le_mul_of_one_le_right hr0.le hr).trans ht)
  refine ⟨T,hT,ht,(logShare_upper (hR.trans hT)).trans ?_⟩
  have ht1 : (T:ℝ) ≤ 2*R*Real.log R := by
    have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ (R:ℝ)*Real.log R)
    change (T:ℝ) < _ at h
    nlinarith
  have ht0 : 0 < T := by omega
  have hu := Real.log_le_log (by positivity) ht1
  rw [Real.log_mul (by positivity) hl.ne', Real.log_mul (by norm_num) hr0.ne'] at hu
  have hu' : 1 + Real.log T ≤ 4*Real.log R := by
    linarith [Real.log_two_lt_d9,Real.log_le_sub_one_of_pos hl]
  have hh := Real.log_le_log (by linarith [log_nat_nonneg T]) hu'
  rw [Real.log_mul (by norm_num) hl.ne'] at hh
  linarith [Real.log_two_lt_d9,Real.log_le_sub_one_of_pos (show (0:ℝ)<4 by norm_num)]

lemma tenth_mass {R : ℕ} (hR : 2 ≤ R) (hr : 1 ≤ Real.log R) :
    mass (Nat.primesLE (R^10)) ≤ Real.log (Real.log R) + 16 := by
  have he : 2 ≤ R^10 := hR.trans (Nat.le_self_pow (by decide) _)
  refine (prime_mass_upper he).trans ?_
  rw [Nat.cast_pow,Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  have hl : 0 < Real.log R := by linarith
  have hh := Real.log_le_log (by positivity) (by linarith : 1 + 10*Real.log R ≤ 11*Real.log R)
  rw [Real.log_mul (by norm_num) hl.ne'] at hh
  linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<11 by norm_num)]

lemma cut_shares {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ R : ℕ in atTop, ∃ Q T : ℕ, Q ≤ R ∧ R ≤ T ∧ (Q:ℝ)*Real.log R^2 ≤ R ∧
      (R:ℝ)*Real.log R ≤ T ∧ totalShare Q ≤ (1+δ)*Real.log R ∧
      totalShare T - totalShare Q ≤ 2*δ*Real.log R ∧
      mass (Nat.primesLE (R^10)) + 5000 ≤ δ*Real.log R := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [cutoff_moduli hδ,log_slack (half_pos hδ),
    hlog.eventually (eventually_ge_atTop (10050/δ+1)),eventually_ge_atTop 2]
    with R hc hs hr hR
  change 10050/δ+1 ≤ Real.log R at hr
  have hbig : 10050 ≤ δ*Real.log R := by
    have := (div_le_iff₀ hδ).mp (show 10050/δ ≤ Real.log R by linarith); linarith
  have hr1 : 1 ≤ Real.log R := by have := (show 0 < 10050/δ by positivity); linarith
  obtain ⟨Q,hq,hQ,hq2,hL⟩ := hc
  obtain ⟨T,hT,ht,hp⟩ := tall_cut hR hr1
  have hqt := hQ.trans hT
  have hsub : Nat.primesLE Q ⊆ Nat.primesLE T := by
    intro l hl
    obtain ⟨he,hp⟩ := Nat.mem_primesLE.mp hl
    exact Nat.mem_primesLE.mpr ⟨he.trans hqt,hp⟩
  have htq : totalShare Q ≤ totalShare T :=
    sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => logShare_nn _)
  have hlow : (1-δ)*Real.log R ≤ totalShare Q :=
    (hL R le_rfl (by linarith [Nat.cast_nonneg (α:=ℝ) R])).trans
      ((show Real.log Q - 2 ≤ Real.log Q - 1 by linarith).trans (logShare_sum hq))
  have hhigh : totalShare T ≤ (1+δ)*Real.log R := by
    linarith
  refine ⟨Q,T,hQ,hT,hq2,ht,htq.trans hhigh,by linarith,?_⟩
  linarith [tenth_mass hR hr1]
#print axioms cut_shares

end OMA.A277312
