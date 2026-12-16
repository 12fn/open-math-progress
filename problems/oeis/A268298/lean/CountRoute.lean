import CountCases
open Finset OMA.S_oeis_a268298
namespace A268298


def triCases (R : ℕ) (L : ℝ) (n : ℕ) : Prop :=
  shortProduct R L n ∨ longGap R L n ∨ narrowRatio R L n ∨ clustered R L n

lemma tri_route {R n a b : ℕ} {L : ℝ} (hr : 2 ≤ R)
    (hp : 0 < 3*n) (hu : 3*n ≤ R^30) (hl : 1 ≤ L) (hl' : L < (R:ℝ)^6)
    (hlog : 4*Real.log (2*↑(3*n):ℝ) ≤ L)
    (hm : magClose (3*n) a b) (ht : b ≤ 2*a → ∃ c, magThird (3*n) a b c) :
    triCases R L n := by
  obtain ⟨g,h,x,y,he,rfl,rfl,e⟩ := ent_from_pair hp hu hlog hm
  have hr0 : 0<R := by omega
  have hb : g*y ≤ R^15 := (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
    (by rw [← pow_mul];exact e.height.2.2.2.1)
  by_cases hs : R^6 ≤ g ∨ g*(y-x) ≤ R^9 ∨ (g*x ≤ R^13 ∧ g*(y-x) ≤ R^11)
  · exact .inl ⟨g,h,x,y,he,e,short_choice hr0 e hs⟩
  push Not at hs
  obtain ⟨hg,hd,ha⟩ := hs
  right
  by_cases hd' : R^11 ≤ g*(y-x)
  · exact .inl ⟨g,h,x,y,he,e,hg.le,hd'⟩
  have ha' : R^13 < g*x := lt_of_not_ge (fun hh => hd' (ha hh).le)
  have hu' := le_of_not_ge hd'
  have hh := e.tight hr hl' ha' hd hu'
  have hxy := Nat.mul_le_mul_left g e.xy.le
  right
  by_cases h1 : R^2 ≤ g
  · exact .inl ⟨g,x,e.gpos,e.xpos,h1,hxy.trans hb,h,y,he,hh,e.xy,hu'⟩
  right
  rw [Nat.mul_sub] at hd hu'
  have hxy' := Nat.pow_le_pow_right hr0 (by decide : 11 ≤ 13)
  obtain ⟨c,hc⟩ := ht (by omega)
  obtain ⟨h1',h2,h3⟩ := clump_spread hr hl hp hu (by linarith) hm hc hd hu'
  refine clustered_from he e.gpos e.height.2.1 (by omega) hh hc.2.2.2.1 hc.1 h1'
    hc.2.1 hc.2.2.1 h2 h3 ?_
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hxy)),← Nat.cast_sub hxy]
  exact_mod_cast hu'

