import Rectangle
import Mathlib.Data.Nat.Choose.Basic

noncomputable section
namespace LCTR
open Finset

def row (i : ℕ) (x : ℝ) : ℝ := rect i x 0 * (x / (i+1 : ℝ))

@[simp] theorem row_zero (i : ℕ) : row i 0 = 0 := by simp [row]

theorem row_sum (h : ℕ) (x : ℝ) :
    (∑ i ∈ range h, row i x) + 1 = rect h x 0 := by
  induction h with
  | zero => simp [rect]
  | succ h ih =>
    rw [sum_range_succ, add_right_comm, ih, rect_succ, zero_add, row, term]
    ring

theorem rect_nat (h w : ℕ) : rect h w 0 = ((h+w).choose h : ℝ) := by
  induction h with
  | zero => simp [rect]
  | succ h ih =>
    have c := Nat.choose_succ_right_eq (h+w) h
    rw [Nat.add_sub_cancel_left] at c
    have c' : ((h+w).choose (h+1) : ℝ) * (h+1 : ℝ) = ((h+w).choose h : ℝ) * w := by
      exact_mod_cast c
    rw [rect_succ, ih, zero_add, term, Nat.succ_add, Nat.choose_succ_succ, Nat.cast_add]
    field_simp
    linarith only [c']

theorem row_nat (i w : ℕ) : row i w = ((i+w).choose (i+1) : ℝ) := by
  have c := Nat.choose_succ_right_eq (i+w) i
  rw [Nat.add_sub_cancel_left] at c
  rw [row, rect_nat, ← mul_div_assoc, div_eq_iff (by positivity)]
  exact_mod_cast c.symm

private def good (f : ℝ → ℝ) : Prop :=
  ConvexOn ℝ (Set.Ici 0) f ∧ MonotoneOn f (Set.Ici 0) ∧ ∀ x ∈ Set.Ici 0, 0 ≤ f x

private theorem good_mul {f g : ℝ → ℝ} (hf : good f) (hg : good g) : good (f * g) := by
  obtain ⟨cf, mf, pf⟩ := hf
  obtain ⟨cg, mg, pg⟩ := hg
  exact ⟨cf.mul cg (fun {_} => pf _) (fun {_} => pg _) (mf.monovaryOn mg),
    mf.mul mg pf pg, fun x hx => mul_nonneg (pf x hx) (pg x hx)⟩

private theorem good_linear (i : ℕ) : good (fun x : ℝ => x / (i+1 : ℝ)) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [smul_eq_mul, id_eq, div_eq_mul_inv, mul_comm] using
      (convexOn_id (convex_Ici (𝕜 := ℝ) (0:ℝ))).smul
        (show 0 ≤ (i+1 : ℝ)⁻¹ by positivity)
  · intro x _ y _ h
    exact div_le_div_of_nonneg_right h (by positivity)
  · intro x hx
    exact div_nonneg hx (by positivity)

private theorem good_rect (i : ℕ) : good (fun x => rect i x 0) := by
  have ho : good (fun _ => 1) :=
    ⟨convexOn_const _ (convex_Ici _), fun _ _ _ _ _ => le_rfl, fun _ _ => zero_le_one⟩
  induction i with
  | zero => simpa [rect] using ho
  | succ i ih =>
    obtain ⟨c, m, p⟩ := good_linear i
    have ht : good (term i) :=
      ⟨ho.1.add c, fun a ha b hb h => add_le_add le_rfl (m ha hb h),
        fun a ha => add_nonneg zero_le_one (p a ha)⟩
    simpa only [rect_succ, zero_add, Pi.mul_def] using good_mul ih ht

theorem row_convex (i : ℕ) : ConvexOn ℝ (Set.Ici 0) (row i) :=
  (good_mul (good_rect i) (good_linear i)).1

end LCTR
