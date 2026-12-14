import LocalRoute
open Finset OMA.S_oeis_a268298
namespace A268298

lemma local_far_y {R g h x u y : ℕ} {L : ℝ}
    (e : EntPair (R^48) L g h x u) (e' : EntPair (R^48) L g h x y) (huy : u ≤ y)
    (hr : 0 < R) (hu : x ≤ R^6*(u-x)) :
    (y:ℝ) ≤ u + 15552*L*R^12/g := by
  have hg : (0:ℝ) < g := by exact_mod_cast e.gpos
  have h1 : y ≤ 18*u := by
    apply (Nat.mul_le_mul_left_iff e.gpos).mp
    nlinarith [e'.low,e.high]
  have h2 : (u:ℝ)^2 ≤ (4*(R:ℝ)^12)*((u:ℝ)-x)^2 := by
    have hu' : u ≤ 2*R^6*(u-x) := by
      have h := Nat.le_mul_of_pos_left (u-x) (by positivity : 0 < R^6)
      rw [mul_assoc]
      have := e.xy
      omega
    have hu'' : (u:ℝ) ≤ 2*R^6*((u:ℝ)-x) := by
      rw [← Nat.cast_sub e.xy.le];exact_mod_cast hu'
    exact (pow_le_pow_left₀ (by positivity) hu'' 2).trans (le_of_eq (by ring))
  rw [← sub_le_iff_le_add',le_div_iff₀ hg,mul_comm]
  have h3 := local_ent_y hg (by exact_mod_cast e.xpos) (by exact_mod_cast e.xy)
    (by exact_mod_cast huy) (by exact_mod_cast e'.low) (by exact_mod_cast h1) e.near e'.near h2
  linarith

lemma local_far_card {R g h x : ℕ} {L : ℝ} (hr : 0<R) (hl : 0 ≤ L)
    (hg : 1 ≤ g) (hgr : g ≤ R^12)
    (T : Finset ℕ) (ht : ∀ i ∈ T, EntPair (R^48) L g h x i ∧ x ≤ R^6*(i-x)) :
    (T.card:ℝ) ≤ (15552*L+1)*R^12/g := by
  have h1 : (T.card:ℝ) ≤ 15552*L*R^12/g+1 := by
    apply ent_card_size (by positivity)
    intro i hi j hj hij
    exact local_far_y (ht i hi).1 (ht j hj).1 hij hr (ht i hi).2
  have h2 : (g:ℝ) ≤ (R:ℝ)^12 := by exact_mod_cast hgr
  apply h1.trans
  field_simp
  linarith
