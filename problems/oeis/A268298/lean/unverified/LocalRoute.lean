import LocalCases
open Finset OMA.S_oeis_a268298
namespace A268298

lemma local_route {R n a b : ℕ} {L : ℝ} (hr : 2 ≤ R)
    (hp : 0 < 3*n) (hu : 3*n ≤ R^48) (hl : 1 ≤ L) (hl' : L < (R:ℝ)^12)
    (hlog : 4*Real.log (2*↑(3*n):ℝ) ≤ L)
    (hm : magClose (3*n) a b) (ht : b ≤ 2*a → ∃ c, magThird (3*n) a b c) :
    localCases R L n := by
  obtain ⟨g,h,x,y,he,rfl,rfl,e⟩ := ent_from_pair hp hu hlog hm
  have hr0 : 0<R := by omega
  have hb : g*y ≤ R^24 := (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
    (by rw [← pow_mul];exact e.height.2.2.2.1)
  by_cases hs : R^12 ≤ g ∨ g*(y-x) ≤ R^12
  · exact .inl ⟨g,h,x,y,he,e,local_short_choice hr0 e hs⟩
  push Not at hs
  obtain ⟨hg,hd⟩ := hs
  right
  by_cases hf : x ≤ R^6*(y-x)
  · exact .inl ⟨g,h,x,y,he,e,hg.le,hf⟩
  have hy : y ≤ 2*x := by
    have := Nat.le_mul_of_pos_left (y-x) (by positivity : 0 < R^6)
    omega
  have hu' : h ≤ 36*g := by
    apply (Nat.mul_le_mul_right_iff e.xpos).mp
    nlinarith [e.height.2.2.2.2.1]
  have hg' : (0:ℝ)<g := by exact_mod_cast e.gpos
  have hd' : ((R:ℝ)^3)^4 ≤ g*((y:ℝ)-x) := by
    rw [← pow_mul,← Nat.cast_sub e.xy.le];exact_mod_cast hd.le
  have hr3 : (2:ℝ) ≤ (R:ℝ)^3 := by exact_mod_cast hr.trans (Nat.le_self_pow (by decide) _)
  have hT : Tight (R^3) L ((h:ℝ)/g) := by
    refine ⟨(one_lt_div hg').mpr (by exact_mod_cast e.height.2.1),
      (div_le_iff₀ hg').mpr (by exact_mod_cast hu'),?_⟩
    rw [Nat.cast_pow]
    apply tune_main hg' (by exact_mod_cast e.height.2.1) (by exact_mod_cast e.xpos)
      (by exact_mod_cast e.xy) (by exact_mod_cast e.low) hr3 e.near _ hd'
    · rw [← pow_mul,← Nat.cast_sub e.xy.le];exact_mod_cast (le_of_not_ge hf)
    rw [← pow_mul] at hd'
    exact hl'.trans_le hd'
  right
  by_cases hn : localBox g h L ((g:ℝ)*R^12) y x
  · exact .inl ⟨g,x,e.gpos,e.xpos,hg.le,(Nat.mul_le_mul_left _ e.xy.le).trans hb,h,y,he,hT,hn⟩
  obtain ⟨c,hc⟩ := ht (by nlinarith)
  exact .inr (local_close hr0 hl hp hu (by linarith) he e hm hc hd hy hT hn)
