import LocalFar
open Finset OMA.S_oeis_a268298
namespace A268298

lemma local_long_card {R : ℕ} {L : ℝ} {S : Finset ℕ} (hr : 0 < R) (hl : 0 ≤ L)
    (hc : ∀ n ∈ S, localLong R L n) :
    (S.card:ℝ) ≤ (18*R^24*((15552*L+1)*R^12)*(1+Real.log (18*R^24)))*(1+Real.log (R^12)) := by
  let U := 18*R^24
  have hu : 1 ≤ (U:ℝ) := by exact_mod_cast (show 1 ≤ U by unfold U;exact Nat.succ_le_of_lt (by positivity))
  have hu' := Real.log_nonneg hu
  have hu0 : (U:ℝ)=18*R^24 := by unfold U;push_cast;rfl
  rw [← hu0,← Nat.cast_pow R 12]
  apply ent_harm_cover (R^12) (fun g n => ∃ h x y, 3*n=g*y*(h*x) ∧ EntPair (R^48) L g h x y ∧ x ≤ R^6*(y-x))
    _ (by positivity)
  · intro n hn
    obtain ⟨g,h,x,y,he,e,hg,hgap⟩ := hc n hn
    exact ⟨g,mem_Icc.mpr ⟨e.gpos,hg⟩,h,x,y,he,e,hgap⟩
  intro g hg T ht
  have h1 := mem_Icc.mp hg
  apply (ent_hyper_two (S:=T) U U
    (fun h x n => ∃ y, 3*n=g*y*(h*x) ∧ EntPair (R^48) L g h x y ∧ x ≤ R^6*(y-x))
    ((15552*L+1)*R^12/g) (by positivity) le_rfl _ _).trans
  · exact le_of_eq (by push_cast;ring)
  · intro n hn
    obtain ⟨h,x,y,he,e,hgap⟩ := ht n hn
    obtain ⟨hh,_,_,hb,hhx,_⟩ := e.height
    have h2 : g*y ≤ R^24 := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
      (by rw [← pow_mul];exact hb)
    exact ⟨h,x,hh,e.xpos,hhx.trans (Nat.mul_le_mul_left _ h2),y,he,e,hgap⟩
  intro h x V hv
  apply ent_card_image (fun y => EntPair (R^48) L g h x y ∧ x ≤ R^6*(y-x)) (fun y => g*y*(h*x)) _
  · intro n hn;obtain ⟨y,he,e,hgap⟩ := hv n hn;exact ⟨y,⟨e,hgap⟩,he⟩
  exact local_far_card hr hl h1.1 h1.2

