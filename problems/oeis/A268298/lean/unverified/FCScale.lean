import FCRat
open Finset OMA.S_oeis_a268298
namespace A268298

def fixedScale (C : ℕ) (R : ℝ) : Prop :=
  2 ≤ R ∧ (C:ℝ) ≤ R ∧ ∀ g h : ℕ, 0<g → g ≤ C → g<h → h ≤ 36*g →
    17 < |bellSlope ((h:ℝ)/g)| * R^4

lemma bounded_pair (s t : ℕ) (f : ℕ → ℕ → ℝ) :
    ∃ B : ℝ, ∀ i j, i ≤ s → j ≤ t → f i j ≤ B := by
  classical
  let S := (range (s+1)) ×ˢ (range (t+1))
  let F := fun z : ℕ × ℕ => f z.1 z.2
  obtain ⟨B,hB⟩ := (S.image F).exists_le
  refine ⟨B,fun i j hi hj => ?_⟩
  exact hB (F (i,j)) (mem_image_of_mem F (mem_product.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le hi),mem_range.mpr (Nat.lt_succ_of_le hj)⟩))

lemma fixed_scale_exists (C : ℕ) : ∃ R, fixedScale C R := by
  obtain ⟨B,hB⟩ := bounded_pair C (36*C) (fun g h => 17 / |bellSlope ((h:ℝ)/g)|)
  obtain ⟨R,hR⟩ := exists_gt (max (max (2:ℝ) (C:ℝ)) B)
  have hr := (max_lt_iff.mp hR)
  obtain ⟨h1,h2⟩ := max_lt_iff.mp hr.1
  refine ⟨R,h1.le,h2.le,?_⟩
  intro g h hg hgc hh hhu
  have hu := hB g h hgc (hhu.trans (Nat.mul_le_mul_left 36 hgc))
  rw [mul_comm,← div_lt_iff₀ (abs_pos.mpr (slope_rat hg hh))]
  exact (hu.trans_lt hr.2).trans_le (le_self_pow₀ (by linarith) (by decide))

lemma ent_scale_gh {g h x y t : ℝ} (hg : 0<g) (hx : 0<x) (hxy : x<y)
    (hl : g*y<h*x) (ht : 0<t) :
    entDiff (t*g) (t*h) x y = t*entDiff g h x y := by
  rw [← ent_diff_scale hg hx hxy hl ht]
  unfold entDiff
  simp only [mul_assoc,mul_left_comm]
