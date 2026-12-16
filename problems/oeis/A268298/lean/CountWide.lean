import CountThin
open Finset OMA.S_oeis_a268298
namespace A268298

lemma EntPair.y_wide {R g h x u y : ℕ} {L : ℝ}
    (e : EntPair (R^30) L g h x u) (e' : EntPair (R^30) L g h x y) (huy : u ≤ y)
    (hr : 0 < R) (hu : R^11 ≤ g*(u-x)) :
    (y:ℝ) ≤ u + 12*L*R^8/g := by
  have hg : (0:ℝ) < g := by exact_mod_cast e.gpos
  have hr' : (0:ℝ) < R := by exact_mod_cast hr
  have hl := (abs_nonneg _).trans e.near
  have hw := ent_width hg (by exact_mod_cast e.xpos) (by exact_mod_cast e.xy)
    (by exact_mod_cast huy) (by exact_mod_cast e'.low) (abs_le.mp e.near).1 (abs_le.mp e'.near).2 hl
  have hu' : (R:ℝ)^11 ≤ g*((u:ℝ)-x) := by
    rw [← Nat.cast_sub e.xy.le];exact_mod_cast hu
  have hy : (g*(y:ℝ))^2 ≤ (R:ℝ)^30 := by exact_mod_cast e'.height.2.2.2.1
  have h0 : (0:ℝ) ≤ (y:ℝ)-u := by exact_mod_cast sub_nonneg.mpr (show (u:ℝ) ≤ y by exact_mod_cast huy)
  rw [← sub_le_iff_le_add',le_div_iff₀ hg]
  apply (mul_le_mul_iff_left₀ (by positivity : (0:ℝ)<(R:ℝ)^22)).mp
  calc
    _ = ((R:ℝ)^11)^2 * (((y:ℝ)-u)*g) := by ring
    _ ≤ (g*((u:ℝ)-x))^2 * (((y:ℝ)-u)*g) := by gcongr
    _ = (g:ℝ)^2 * (g*((u:ℝ)-x)^2*(y-u)) := by ring
    _ ≤ (g:ℝ)^2 * (12*L*y^2) := by gcongr
    _ = 12*L*(g*(y:ℝ))^2 := by ring
    _ ≤ 12*L*R^30 := by gcongr
    _ = _ := by ring


lemma count_y_wide {R g h x : ℕ} {L : ℝ} (hr : 0<R) (hl : 0 ≤ L)
    (hg : 1 ≤ g) (hgr : g ≤ R^6)
    (T : Finset ℕ) (ht : ∀ i ∈ T, EntPair (R^30) L g h x i ∧ R^11 ≤ g*(i-x)) :
    (T.card:ℝ) ≤ (12*L+1)*R^8/g := by
  have h1 : (T.card:ℝ) ≤ 12*L*R^8/g+1 := by
    apply ent_card_size (by positivity)
    intro i hi j hj hij
    exact (ht i hi).1.y_wide (ht j hj).1 hij hr (ht i hi).2
  have h2 : (g:ℝ) ≤ (R:ℝ)^8 := by exact_mod_cast hgr.trans (Nat.pow_le_pow_right hr (by decide : 6 ≤ 8))
  apply h1.trans
  field_simp
  linarith
