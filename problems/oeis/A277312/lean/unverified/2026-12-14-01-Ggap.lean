import Glight
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


theorem far_regular : ∃ B : ℝ, 0 < B ∧
    Regular fun _ p => ∀ k < p^2, k - carmichael k = p →
      Real.log p - Real.log (k-p:ℕ) ≤ B*Real.log (Real.log p)*Real.log (Real.log (Real.log p)) := by
  obtain ⟨B,hB,h⟩ := tiny_light
  refine ⟨B,hB,_,(skip_light.union h).image gapPrime,?_⟩
  filter_upwards [high_top,cutoff_size,eventually_ge_atTop 1] with
    R hr hsize hR p hp hs Y hY hy hout k hk he
  have h2 := (level_ge R).trans_lt (hr.hV.trans_lt (hr.p_gt hs))
  obtain ⟨hpk,ho,hsq,hn⟩ := witness_shape hp (by omega) hk he
  have hkl := two_lam_lt (by omega) ho hsq hn
  have hx : k ≤ Y := by omega
  have hno : k ∉ skipK R Y ∪ tinyGap B R Y := fun hm => hout (mem_image.mpr ⟨k,hm,he⟩)
  rw [mem_union,not_or] at hno
  have hskip := hno.1
  unfold skipK at hskip
  simp only [mem_union,not_or] at hskip
  have hcard : k.primeFactors.card ≤ 40*R := le_of_not_gt fun ht =>
    hskip.1.1.1.1 (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hx⟩,hsq,ht⟩)
  have hord : Ordinary R Y k :=
    ⟨hR,hsq,ho,hx,hcard,hskip.1.1.1.2,hskip.1.1.2.1,hskip.1.1.2.2⟩
  have hdiv : k ∈ divPool R := mem_divPool.mpr ⟨Y,hy,k,hord,dvd_refl _⟩
  have hgap : Real.log k - Real.log (carmichael k) ≤ B*R*Real.log R :=
    le_of_not_gt (fun ht => hno.2 (mem_filter.mpr ⟨hdiv,hx,ht⟩))
  rw [show k-p = carmichael k by omega]
  have h0 := hp.pos
  have hl := (hsize p hs).1
  have h1 : (1:ℝ) ≤ R := by exact_mod_cast hR
  have hl' := Real.log_le_log (by linarith : 0 < (R:ℝ)) hl
  refine (sub_le_sub (Real.log_le_log (by positivity) (Nat.cast_le.mpr hpk.le)) (le_refl _)).trans (hgap.trans ?_)
  exact mul_le_mul (mul_le_mul_of_nonneg_left hl hB.le) hl' (Real.log_nonneg h1)
    (mul_nonneg hB.le ((Nat.cast_nonneg _).trans hl))

theorem window_regular {ε : ℝ} (he : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ Regular fun _ p => ∀ k < p^2, k - carmichael k = p →
      let L := Real.log (Real.log p)
      (1-ε)*L*Real.log L ≤ Real.log p - Real.log (k-p:ℕ) ∧
      Real.log p - Real.log (k-p:ℕ) ≤ B*L*Real.log L := by
  obtain ⟨B,hB,h⟩ := far_regular
  refine ⟨B,hB,((close_regular he).and h).imp ?_⟩
  exact Eventually.of_forall fun _ _ _ _ hh k hk hkp => ⟨hh.1 k hk hkp,hh.2 k hk hkp⟩
#print axioms window_regular

end OMA.A277312
