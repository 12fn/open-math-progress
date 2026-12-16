import HarmonicCheckOdd
open Finset OMA.S_oeis_a268298
namespace A268298

lemma odd_endpoint_algebra {y f z t : ℤ} {n H : ℕ} (hn : 0 < n)
    (hy : y ≡ 1 [ZMOD 3]) (hy' : y ≠ 1) (ht : t ≠ 0) (hz : z ≡ 1 [ZMOD 3])
    (hf : f*(1-y^n)=t*z)
    (hh : ((y^2)^harmonicBase-1)*f ≡ t*y^n*H [ZMOD 81*t]) :
    81 ∣ n*H+2*harmonicBase := by
  let E := ∑ i ∈ range n, y^i
  let A := ∑ i ∈ range harmonicBase, (y^2)^i
  have e : E*(y-1) = y^n-1 := geom_sum_mul _ _
  have wa : A*(y^2-1) = (y^2)^harmonicBase-1 := geom_sum_mul _ _
  have h : -E*y^n*H ≡ A*(y+1)*z [ZMOD 81] := by
    rw [← wa] at hh
    obtain ⟨b,hb⟩ := hh.dvd
    rw [Int.modEq_iff_dvd]
    refine ⟨b*E,?_⟩
    apply mul_left_cancel₀ ht
    apply mul_left_cancel₀ (sub_ne_zero.mpr hy')
    have he : f*(E*(y-1)) = -(t*z) := by rw [e];linear_combination -hf
    linear_combination E*(y-1)*hb + A*(y^2-1)*he
  have ha : A ≡ harmonicBase [ZMOD 81] := by
    have h1 := hy.pow 2
    rw [one_pow] at h1
    have ha' := geom_tower (x:=y^2) (by decide : 0 < 1) (by simpa using h1.symm.dvd) (by decide : 3^3 ∣ harmonicBase)
    exact ha'
  have h2 : A*(y+1)*z ≡ 2*(harmonicBase:ℤ) [ZMOD 81] := by
    apply ((ha.mul_right _).mul_right _).trans
    have hz' := ((hy.add_right 1).mul hz).dvd
    norm_num at hz'
    have h3 := mul_dvd_mul (by decide : (27:ℤ) ∣ (harmonicBase:ℤ)) hz'
    rw [Int.modEq_iff_dvd]
    rw [mul_sub,mul_comm (harmonicBase:ℤ) 2,← mul_assoc] at h3
    exact h3
  have h0 := Int.modEq_iff_dvd.mp hy.symm
  have h3 := geom_tower (by decide : 0 < 1) h0 (show 3^(padicValNat 3 n) ∣ n from pow_padicValNat_dvd)
  have h4 := Int.modEq_iff_dvd.mpr (geom_power_dvd h0 (show 3^(padicValNat 3 n) ∣ n from pow_padicValNat_dvd))
  apply harmonic_transfer hn _ (h.trans h2)
  simpa using h3.neg.mul h4.symm
