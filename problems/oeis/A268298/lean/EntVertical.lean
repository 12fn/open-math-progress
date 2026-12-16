import EntFactor
open Finset OMA.S_oeis_a268298
namespace A268298


lemma EntPair.height {N g h x y : ℕ} {L : ℝ} (e : EntPair N L g h x y) :
    0 < h ∧ g < h ∧ g*y ≤ N ∧ (g*y)^2 ≤ N ∧ h*x ≤ 18*(g*y) ∧ h ≤ 36*g*(y-x) := by
  have lo := e.low
  have hi := e.high
  have hx := e.xpos
  have hg := e.gpos
  have hxy := e.xy
  have h0 : 0 < h := Nat.pos_of_mul_pos_right (lt_trans (Nat.mul_pos hg (hx.trans hxy)) lo)
  have hh : g < h := (Nat.mul_lt_mul_right hx).mp
    ((Nat.mul_lt_mul_of_pos_left hxy hg).trans lo)
  have hz := (Nat.mul_le_mul_left _ lo.le).trans e.bound
  rw [← sq] at hz
  have h1 : x ≤ x*(y-x) := Nat.le_mul_of_pos_right _ (by omega)
  have h2 : y-x ≤ x*(y-x) := Nat.le_mul_of_pos_left _ hx
  have h3 := Nat.mul_le_mul_left (18*g) (show y ≤ 2*(x*(y-x)) by omega)
  refine ⟨h0,hh,?_,hz,hi.le,?_⟩
  · exact (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans hz
  apply (Nat.mul_le_mul_right_iff hx).mp
  nlinarith only [h3,hi]

lemma EntPair.h_span {N g a b x y : ℕ} {L : ℝ}
    (e : EntPair N L g a x y) (e' : EntPair N L g b x y) (hab : a ≤ b) :
    (b:ℝ) ≤ a+72*L := by
  have hb : (b:ℝ) ≤ 36*g*((y:ℝ)-x) := by
    have h := e'.height.2.2.2.2.2
    rw [← Nat.cast_sub e.xy.le];exact_mod_cast h
  exact ent_span (by exact_mod_cast e.gpos) (by exact_mod_cast e.xpos) (by exact_mod_cast e.xy)
    (by exact_mod_cast e.low) hb (by exact_mod_cast hab) (abs_le.mp e.near).2 (abs_le.mp e'.near).1

lemma EntPair.y_span {R g h x u y : ℕ} {L : ℝ}
    (e : EntPair (R^6) L g h x u) (e' : EntPair (R^6) L g h x y) (huy : u ≤ y)
    (hr : 0 < R) (hu : R^2 ≤ g*(u-x)) :
    (y:ℝ) ≤ u + 12*L*R^2/g := by
  have hg : (0:ℝ) < g := by exact_mod_cast e.gpos
  have hr' : (0:ℝ) < R := by exact_mod_cast hr
  have hl := (abs_nonneg _).trans e.near
  have hw := ent_width hg (by exact_mod_cast e.xpos) (by exact_mod_cast e.xy)
    (by exact_mod_cast huy) (by exact_mod_cast e'.low) (abs_le.mp e.near).1 (abs_le.mp e'.near).2 hl
  have hu' : (R:ℝ)^2 ≤ g*((u:ℝ)-x) := by
    rw [← Nat.cast_sub e.xy.le];exact_mod_cast hu
  have hy : (g*(y:ℝ))^2 ≤ (R:ℝ)^6 := by exact_mod_cast e'.height.2.2.2.1
  have h0 : (0:ℝ) ≤ (y:ℝ)-u := by exact_mod_cast sub_nonneg.mpr (show (u:ℝ) ≤ y by exact_mod_cast huy)
  rw [← sub_le_iff_le_add',le_div_iff₀ hg]
  apply (mul_le_mul_iff_left₀ (by positivity : (0:ℝ)<(R:ℝ)^4)).mp
  calc
    _ = ((R:ℝ)^2)^2 * (((y:ℝ)-u)*g) := by ring
    _ ≤ (g*((u:ℝ)-x))^2 * (((y:ℝ)-u)*g) := by gcongr
    _ = (g:ℝ)^2 * (g*((u:ℝ)-x)^2*(y-u)) := by ring
    _ ≤ (g:ℝ)^2 * (12*L*y^2) := by gcongr
    _ = 12*L*(g*(y:ℝ))^2 := by ring
    _ ≤ 12*L*R^6 := by gcongr
    _ = _ := by ring

