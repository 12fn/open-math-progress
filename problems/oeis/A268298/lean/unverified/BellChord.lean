import BellCurve
open Finset OMA.S_oeis_a268298
namespace A268298


lemma bell_chord {P T a b c : ℝ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hc : c^2<P) (ht : c ≤ T) :
    (b-a)*(c-b)*((b-a)+(c-b)) ≤
      T*((c-b)*(bell P b-bell P a)+(b-a)*(bell P b-bell P c)) := by
  have hac := hab.trans hbc
  have hs := (bell_curve ha hc ht).secant_mono (Set.left_mem_Icc.mpr hac.le)
    (show b ∈ Set.Icc a c from ⟨hab.le,hbc.le⟩) (Set.right_mem_Icc.mpr hac.le)
    hab.ne' hac.ne' hbc.le
  rw [div_le_div_iff₀ (sub_pos.mpr hab) (sub_pos.mpr hac)] at hs
  linear_combination hs

lemma bell_distance {T d w L m n : ℝ} (ht : 0<T) (hd : 1 ≤ d) (hw : 0 ≤ w)
    (hl : 0 ≤ L) (hw' : w ≤ d^2) (hm : m ≤ 4*L) (hn : n ≤ 45*d*L)
    (hh : d*w*(d+w) ≤ T*(w*m+d*n)) : w^2 ≤ T*(49*d*L) := by
  have hd' : 0 < d := by linarith
  apply (mul_le_mul_iff_right₀ hd').mp
  have hh' : w*m+d*n ≤ d^2*(4*L)+d*(45*d*L) :=
    add_le_add ((mul_le_mul_of_nonneg_left hm hw).trans
      (mul_le_mul_of_nonneg_right hw' (by positivity))) (mul_le_mul_of_nonneg_left hn hd'.le)
  have he := hh.trans (mul_le_mul_of_nonneg_left hh' ht.le)
  linarith only [he,show 0 ≤ d^2*w by positivity]

