import HalfCheck

namespace OMA.DecimalMultinomial

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem halfRows_intro (B u : ℕ) (h : ∀ x : Fin (B/74+1),
    (List.range (B/22+1)).all (fun v =>
      if v < 2*x.val then true else
        (List.range (B/12+1)).all fun h =>
          if h < v || h < 3*x.val || B < 8*h+9*v+7*x.val then true else
          exceedsCharge 12 (u*2^(B/12-h)*3^(B/22-v)*7^(B/74-x.val)) B) = true) :
    halfRows B u = true := List.all_eq_true.mpr fun x hx => h ⟨x,List.mem_range.mp hx⟩

theorem build_half (s B u : ℕ) (hB : halfCap s = B)
    (hg : s.factorial % divisor s B = 0) (hu : s.factorial / divisor s B = u)
    (hr : halfRows B u = true) : checkHalf s = true := by
  unfold checkHalf
  split
  · rfl
  · split
    · rfl
    · simp only [hB,hg,hu,beq_self_eq_true,Bool.true_and,hr]

private theorem half_45 : checkHalf 45 = true := by
  apply build_half 45 359 215580637218074028285172788 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply halfRows_intro
  intro x
  fin_cases x <;> decide +kernel

