import EntHyper
open Finset OMA.S_oeis_a268298
namespace A268298


lemma ent_small_g {R : ℕ} {L : ℝ} {S : Finset ℕ} (hr : 0 < R) (hl : 0 ≤ L)
    (hc : ∀ n ∈ S, ∃ g h x y, 3*n=g*y*(h*x) ∧ EntPair (R^6) L g h x y ∧ g ≤ R^2) :
    (S.card:ℝ) ≤ (18*R^3*((12*L+2)*R^2)*(1+Real.log (18*R^3)))*(1+Real.log (R^2)) := by
  let U := 18*R^3
  have hu : 1 ≤ (U:ℝ) := by exact_mod_cast (show 1 ≤ U by unfold U;exact Nat.succ_le_of_lt (by positivity))
  have hu' := Real.log_nonneg hu
  have hu0 : (U:ℝ)=18*R^3 := by unfold U;push_cast;rfl
  rw [← hu0,← Nat.cast_pow R 2]
  apply ent_harm_cover (R^2) (fun g n => ∃ h x y, 3*n=g*y*(h*x) ∧ EntPair (R^6) L g h x y)
    _ (by positivity)
  · intro n hn
    obtain ⟨g,h,x,y,he,e,hg⟩ := hc n hn
    exact ⟨g,mem_Icc.mpr ⟨e.gpos,hg⟩,h,x,y,he,e⟩
  intro g hg T ht
  have h1 := mem_Icc.mp hg
  rw [Nat.cast_pow]
  apply (ent_hyper_two (S:=T) U U
    (fun h x n => ∃ y, 3*n=g*y*(h*x) ∧ EntPair (R^6) L g h x y)
    ((12*L+2)*R^2/g) (by positivity) le_rfl _ _).trans
  · exact le_of_eq (by ring)
  · intro n hn
    obtain ⟨h,x,y,he,e⟩ := ht n hn
    obtain ⟨hh,_,_,hb,hhx,_⟩ := e.height
    have h2 : g*y ≤ R^3 := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
      (by rw [← pow_mul];exact hb)
    exact ⟨h,x,hh,e.xpos,hhx.trans (Nat.mul_le_mul_left _ h2),y,he,e⟩
  intro h x V hv
  apply ent_card_image (fun y => EntPair (R^6) L g h x y) (fun y => g*y*(h*x)) _
  · intro n hn;obtain ⟨y,he,e⟩ := hv n hn;exact ⟨y,e,he⟩
  exact ent_y_card hr hl h1.1 h1.2

lemma ent_large_g {R : ℕ} {L : ℝ} {S : Finset ℕ} (hr : 0 < R) (hl : 0 ≤ L)
    (hc : ∀ n ∈ S, ∃ g h x y, 3*n=g*y*(h*x) ∧ EntPair (R^6) L g h x y ∧ R^2 < g) :
    (S.card:ℝ) ≤ R^4*(72*L+1)*(1+Real.log (R^4))*(1+Real.log (R^4)) := by
  rw [← Nat.cast_pow R 4]
  apply ent_hyper_three (R^4)
    (fun g x y n => ∃ h, 3*n=g*y*(h*x) ∧ EntPair (R^6) L g h x y) _ (by positivity)
    (Nat.succ_le_of_lt (by positivity))
  · intro n hn
    obtain ⟨g,h,x,y,he,e,hg⟩ := hc n hn
    refine ⟨g,x,y,e.gpos,e.xpos,e.xpos.trans e.xy,?_,h,he,e⟩
    apply (Nat.mul_le_mul_left_iff (by positivity : 0 < R^2)).mp
    rw [← pow_add]
    exact (Nat.mul_le_mul_right _ (hg.trans e.height.2.1).le).trans
      (by convert! e.bound using 1;ring)
  intro g x y V hv
  apply ent_card_image (fun h => EntPair (R^6) L g h x y) (fun h => g*y*(h*x)) _
  · intro n hn;obtain ⟨h,he,e⟩ := hv n hn;exact ⟨h,e,he⟩
  exact ent_h_card hl

