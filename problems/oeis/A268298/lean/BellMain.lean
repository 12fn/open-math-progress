import BellGeom
open Finset OMA.S_oeis_a268298
namespace A268298


lemma mag_spread {P a b c : ℕ} {T L W : ℝ} (hp : 0<P) (h : magClose P a b)
    (hh : magThird P a b c) (hP : (P:ℝ) ≤ T^2) (hT : 0<T)
    (ht : T ≤ ((b:ℝ)-a)^2) (hl : Real.log (2*P:ℝ) ≤ L)
    (hw : (b:ℝ)-a ≤ W) (hw' : T*(49*((b:ℝ)-a)*L) ≤ W^2) :
    |(c:ℝ)-a| ≤ 2*W ∧ |(c:ℝ)-b| ≤ 2*W := by
  obtain ⟨ha,hab,hda,hdb,hb,_,h1,h2⟩ := h
  obtain ⟨hc,_,_,hdc,hc',h3⟩ := hh
  have hb0 := ha.trans hab
  have ha' : a < P/a := hab.trans (hb.trans_le (Nat.div_le_div_left hab.le ha))
  have haP := (Nat.mul_div_cancel' hda).symm
  have hbP := (Nat.mul_div_cancel' hdb).symm
  have hcP := (Nat.mul_div_cancel' hdc).symm
  have hs {z : ℕ} (hz : 0 < z) (hz' : z < P/z) (he : P=z*(P/z)) : (z:ℝ)^2 < P := by
    have ht := Nat.mul_lt_mul_of_pos_left hz' hz
    rw [← he,← sq] at ht
    exact_mod_cast ht
  have hd : 1 ≤ (b:ℝ)-a := by exact le_sub_iff_add_le.mpr (by exact_mod_cast (by omega : 1+a≤b))
  apply bell_spread (by positivity) hd (by positivity) (hs hb0 hb hbP) (hs hc hc' hcP)
    hP hT ht ((Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2*P))).trans hl)
    _ _ hw hw'
  · rw [bell_eval ha hda,bell_eval hb0 hdb,abs_le]
    constructor
    · linarith [ent_rate_cmp hb0 hb ha ha' hbP haP h2]
    exact (ent_rate_cmp ha ha' hb0 hb haP hbP h1).trans (by linarith)
  rw [bell_eval ha hda,bell_eval hc hdc]
  have h := bell_rate_cmp ha ha' hc hc' haP hcP h3
  push_cast [Nat.cast_sub hab.le] at h
  have hm := mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ 37*((b:ℝ)-a)+4)
  linarith

