import CountWide
open Finset OMA.S_oeis_a268298
namespace A268298

lemma count_long_gap {R : ℕ} {L : ℝ} {S : Finset ℕ} (hr : 0 < R) (hl : 0 ≤ L)
    (hc : ∀ n ∈ S, longGap R L n) :
    (S.card:ℝ) ≤ (18*R^15*((12*L+1)*R^8)*(1+Real.log (18*R^15)))*(1+Real.log (R^6)) := by
  let U := 18*R^15
  have hu : 1 ≤ (U:ℝ) := by exact_mod_cast (show 1 ≤ U by unfold U;exact Nat.succ_le_of_lt (by positivity))
  have hu' := Real.log_nonneg hu
  have hu0 : (U:ℝ)=18*R^15 := by unfold U;push_cast;rfl
  rw [← hu0,← Nat.cast_pow R 6]
  apply ent_harm_cover (R^6) (fun g n => ∃ h x y, 3*n=g*y*(h*x) ∧ EntPair (R^30) L g h x y ∧ R^11 ≤ g*(y-x))
    _ (by positivity)
  · intro n hn
    obtain ⟨g,h,x,y,he,e,hg,hgap⟩ := hc n hn
    exact ⟨g,mem_Icc.mpr ⟨e.gpos,hg⟩,h,x,y,he,e,hgap⟩
  intro g hg T ht
  have h1 := mem_Icc.mp hg
  apply (ent_hyper_two (S:=T) U U
    (fun h x n => ∃ y, 3*n=g*y*(h*x) ∧ EntPair (R^30) L g h x y ∧ R^11 ≤ g*(y-x))
    ((12*L+1)*R^8/g) (by positivity) le_rfl _ _).trans
  · exact le_of_eq (by ring)
  · intro n hn
    obtain ⟨h,x,y,he,e,hgap⟩ := ht n hn
    obtain ⟨hh,_,_,hb,hhx,_⟩ := e.height
    have h2 : g*y ≤ R^15 := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
      (by rw [← pow_mul];exact hb)
    exact ⟨h,x,hh,e.xpos,hhx.trans (Nat.mul_le_mul_left _ h2),y,he,e,hgap⟩
  intro h x V hv
  apply ent_card_image (fun y => EntPair (R^30) L g h x y ∧ R^11 ≤ g*(y-x)) (fun y => g*y*(h*x)) _
  · intro n hn;obtain ⟨y,he,e,hgap⟩ := hv n hn;exact ⟨y,⟨e,hgap⟩,he⟩
  exact count_y_wide hr hl h1.1 h1.2

