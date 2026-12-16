import DProximity
open Real OMA.S_oeis_a259899
namespace HeightSwitch.Uniform
noncomputable section
open Chords

lemma fraction_bound {a b u v c : ℝ} (ha : (RowGap.T:ℝ) < a)
    (hb : (RowGap.T:ℝ) < b-a) (hc : c ≤ 0.105)
    (hu : a*u-C/a ≤ c) (hv : c ≤ b*v+C/b) :
    a*b*(u-v) < 0.106*(b-a) := by
  have ht : 10000*C < (RowGap.T:ℝ) := by norm_num [C,RowGap.T]
  have hp : 0 < a := by linarith only [ha,ht,cpos]
  have hq : 0 < b := by linarith only [hb,ht,hp,cpos]
  have hd : 0 < b-a := by linarith only [hb,ht,cpos]
  have h₁ : C/a < 0.0001 := by rw [div_lt_iff₀ hp]; linarith
  have h₂ : C/b ≤ C/a := div_le_div_of_nonneg_left cpos.le hp (by linarith)
  have h₃ : a*(C/a) = C := by field_simp
  have h₄ : b*(C/a) < 0.0001*(b-a) + C := by
    linarith only [mul_lt_mul_of_pos_left h₁ hd,h₃]
  linarith only [mul_le_mul_of_nonneg_left hu hq.le,mul_le_mul_of_nonneg_left hv hp.le,
    mul_le_mul_of_nonneg_left h₂ hp.le,mul_le_mul_of_nonneg_left hc hd.le,h₃,h₄,hb,ht,cpos]

lemma small_error {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {i j : ℕ} (hi : 1 ≤ i) (hj : i < j) (he : (chord i j:ℝ) ≤ K^2) :
    |K^2 - (chord i j:ℝ)| < 0.106/((i:ℝ)*j) := by
  have ha : 0 < (i:ℝ) := by exact_mod_cast hi
  have hb : (i:ℝ) < j := by exact_mod_cast hj
  have hd := sub_pos.mpr hb
  have hjp := ha.trans hb
  rw [abs_of_nonneg (sub_nonneg.mpr he),chord_cast]
  rw [chord_cast,div_le_iff₀ hd] at he
  have hv : up (K^2) j ≤ downR (K^2) i := by
    rw [up_eq,downR,← low_eq]
    linarith only [he]
  have h₁ : (RowGap.T:ℝ) < i := by exact_mod_cast onset hk hm hi (hi.trans hj.le) hv
  have h₂ : (i:ℝ)+RowGap.T < j := by exact_mod_cast directed hk hm hi (hi.trans hj.le) hv
  obtain ⟨c,_,hc,h⟩ := common hk hm
  have hf := fraction_bound (by unfold width; linarith only [h₁] : (RowGap.T:ℝ) < width i)
    (by unfold width; linarith only [h₂] : (RowGap.T:ℝ) < width j - width i)
    hc (h i hi).1 (h j (hi.trans hj.le)).2
  have hg : (i:ℝ)*j ≤ width i*width j := by
    unfold width
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have hx := (mul_le_mul_of_nonneg_right hg (sub_nonneg.mpr hv)).trans_lt hf
  rw [up_eq,downR,← low_eq,width,width] at hx
  rw [← mul_div_cancel_right₀ (K^2) hd.ne',← sub_div,div_lt_div_iff₀ hd (by positivity)]
  linarith only [hx]

lemma denominator {i j : ℕ} (hj : i < j) : ((chord i j).den:ℝ) ≤ (j:ℝ)-i := by
  have hv := Rat.den_dvd ((high j:ℤ)-low i) ((j:ℤ)-i)
  rw [Rat.divInt_eq_div, Int.cast_sub, Int.cast_sub,Int.cast_natCast,Int.cast_natCast,
    Int.cast_natCast,Int.cast_natCast] at hv
  have h := Int.le_of_dvd (by omega : (0:ℤ)<j-(i:ℤ)) hv
  unfold chord
  exact_mod_cast h

theorem must_converge {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {i j : ℕ} (hi : 1 ≤ i) (hj : i < j) (hu : 2*j ≤ 13*i) (he : (chord i j:ℝ) ≤ K^2) :
    ∃ t : ℕ, chord i j = (K^2).convergent t := by
  apply Real.exists_rat_eq_convergent
  refine (small_error hk hm hi hj he).trans_le ?_
  have hp : 0 < (i:ℝ) := by exact_mod_cast hi
  have hq : (i:ℝ) < j := by exact_mod_cast hj
  have hh : 2*(j:ℝ) ≤ 13*i := by exact_mod_cast hu
  have hjp := hp.trans hq
  have hd : (0:ℝ) < (chord i j).den := by exact_mod_cast (chord i j).den_pos
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h₁ := pow_le_pow_left₀ hd.le (denominator hj) 2
  linarith only [h₁,mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hq.le),
    mul_nonneg (sub_nonneg.mpr hh) hp.le,mul_pos hp (sub_pos.mpr hq),sq_nonneg (i:ℝ)]

end
end HeightSwitch.Uniform
