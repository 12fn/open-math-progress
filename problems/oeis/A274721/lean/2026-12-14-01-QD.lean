import QC
namespace OMA.A274721.Interpolation.SmallPoly
noncomputable section
open Polynomial
variable {n d h m i : ℕ} {c a b : GaussianInt} {P : GaussianInt[X]}

theorem coprime_norm (hc : Short n c) : IsCoprime (c * star c) 17 := by
  have ht := ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 17)).mpr
    hc.2.1).symm.isCoprime.map (Int.castRingHom GaussianInt)
  rw [← Zsqrtd.norm_eq_mul_conj]
  simpa [GaussianInt.abs_natCast_norm] using ht

structure ReducedPair (c a b : GaussianInt) : Prop where
  left_ne : a ≠ 0
  cop : IsCoprime a b
  cop_a : IsCoprime a 17
  cop_b : IsCoprime b 17
  ratio : beta c = ι b / ι a
  bound : mag c ≤ 2 * mag a
  equal : mag b = mag a

theorem reduced_pair (hc : Short n c) : ∃ a b, ReducedPair c a b := by
  obtain ⟨g,a,b,hg,ha,hab,h1,h2⟩ := reduce_coordinates hc
  have he : mag (star c) = mag c := by
    unfold mag
    rw [GaussianInt.toComplex_star,Complex.norm_conj]
  have hc' := coprime_norm hc
  have h := small_gcd hc ⟨a,h1⟩ ⟨b,h2⟩
  rw [h2,h1,mag_mul,mag_mul] at he
  refine ⟨a,b,ha,hab,hc'.of_isCoprime_of_dvd_left ?_,hc'.of_isCoprime_of_dvd_left ?_,?_,?_,?_⟩
  · apply dvd_mul_of_dvd_left
    rw [h1]
    exact dvd_mul_left _ _
  · apply dvd_mul_of_dvd_right
    rw [h2]
    exact dvd_mul_left _ _
  · rw [beta,h2,h1,map_mul,map_mul]
    exact mul_div_mul_left _ _ ((map_ne_zero_iff ι GaussianInt.toComplex_injective).mpr hg)
  · rw [h1,mag_mul]
    exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
  · exact mul_left_cancel₀ (ne_of_gt (zero_lt_one.trans_le (mag_lb hg))) he

theorem ReducedPair.power_dvd (h : ReducedPair c a b) (hc : Short n c) (hn : 1 < n)
    (hd : P.natDegree ≤ d) (hm : m ≤ d+1) (hw : ∀ i < m, Tight n d P i) :
    (C a * X - C b)^m ∣ P := by
  apply linear_power h.left_ne h.cop
  rw [← h.ratio]
  exact order_dvd hc hn hd hm hw

end
end OMA.A274721.Interpolation.SmallPoly
