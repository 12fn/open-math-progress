import D35
namespace A239428.Classes
open Finset Filter OMA.S_oeis_a239428 A239428.Sift A239428.Residues
open Real (log)
open scoped Classical


theorem class_density (h : ¬ Sift.Runs) :
    ∃ (B : ℕ) (δ η : ℝ), 0 < δ ∧ 0 < η ∧ ∀ q, admissible B q → ∀ᶠ Y : ℕ in scales,
      ∀ M : ℕ, M * log Y^4 ≤ η*↑(Y^100:ℕ) → ∀ r < q,
        δ*↑(Y^100:ℕ) ≤ q * ((bucket (high (Y^100) M) q r).card:ℝ) := by
  obtain ⟨K,c,A,hc,hs⟩ := gates h
  obtain ⟨k,B,hk,hb⟩ := rich_scales (A := A) (K := K) hc (hs.mono fun _ hy => ⟨hy.1,hy.2.1⟩)
  obtain ⟨L,hl,hL⟩ := threshold (K := K) (k := k) hc
  have hf := factor_pos L
  refine ⟨B,c^2*factor L^2/(768*k^2),c^2/(320*k^2),by positivity,by positivity,?_⟩
  intro q hq
  filter_upwards [hs,hb q hq,(eventually_ge_atTop L).filter_mono scales_le,
    (eventually_ge_atTop q).filter_mono scales_le] with Y hy hm hy' hv
  obtain ⟨s,he,ha⟩ := hy
  obtain ⟨R,hr⟩ := choose_avoid s.hs
  have hi : Block (A Y) (Y^100) K L Y k q c R :=
    ⟨s,hl,hy',lt_trans Nat.zero_lt_one hq.1,hq.2.1,hv,hr,he,hL,hk⟩
  intro M hM r h'
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hM
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [class_mass (M := M) hi hc ha h' hm (by linarith only [hM])]

theorem fixed_level {η : ℝ} (he : 0 < η) (M : ℕ) :
    ∀ᶠ Y : ℕ in scales, M * log Y^4 ≤ η*↑(Y^100:ℕ) := by
  obtain ⟨B,hB⟩ := exists_nat_gt (M/η)
  apply Filter.Eventually.filter_mono scales_le
  filter_upwards [eventually_ge_atTop B,eventually_gt_atTop 0] with Y hb hy
  have h : (M:ℝ) ≤ (Y:ℝ)*η := (div_le_iff₀ he).mp (hB.le.trans (by exact_mod_cast hb))
  have hl : log Y^4 ≤ (Y:ℝ)^4 := pow_le_pow_left₀ (Real.log_natCast_nonneg Y)
    (Real.log_le_self (by positivity)) _
  calc
    _ ≤ ((Y:ℝ)*η)*Y^4 := mul_le_mul h hl (by positivity) (by positivity)
    _ = η*Y^5 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (by exact_mod_cast Nat.pow_le_pow_right hy (by decide : 5 ≤ 100)) he.le

end A239428.Classes
