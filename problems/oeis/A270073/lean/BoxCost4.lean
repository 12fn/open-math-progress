import BoxTheta4
namespace FourSquareRefinement.Boxes
open Finset QuarticEdge
variable {p q K R D N : ℕ} {v : ZMod p} {x y a b u w : ℤ}

open Real
variable {s : Finset ℕ}
lemma cost_top (hn : 0<N) (h : ∀ q ∈ s, Nat.Prime q ∧ q≤N^2 ∧ (N/2)^2<q) :
    ∑ q ∈ s, cost q≤27*(N:ℝ)/2 := by
  have ht := theta (s:=s) (N:=N^2) (fun q hq => ⟨(h q hq).1,(h q hq).2.1⟩)
  have hh := sum_le_sum (s:=s) (fun q hq => cost_lim (h q hq).1 (h q hq).2.2)
  rw [← mul_sum,← mul_sum] at hh
  push_cast at ht
  apply le_of_mul_le_mul_left _ (show 0<(N:ℝ) by positivity)
  linarith

lemma cost_sum (h : ∀ q ∈ s, Nat.Prime q ∧ q≤N^2) :
    ∑ q ∈ s, cost q≤27*(N:ℝ) := by
  induction N using Nat.strong_induction_on generalizing s with
  | h N ih =>
    rcases Nat.eq_zero_or_pos N with hn|hn
    · subst N
      have he : s=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro q hq
        have := (h q hq).1.pos
        have := (h q hq).2
        omega
      simp [he]
    have h₁ := ih (N/2) (by omega) (s:=s.filter (fun q => q≤(N/2)^2))
      (fun q hq => ⟨(h q (mem_filter.mp hq).1).1,(mem_filter.mp hq).2⟩)
    have h₂ := cost_top hn (s:=s.filter (fun q => ¬q≤(N/2)^2))
      (fun q hq => ⟨(h q (mem_filter.mp hq).1).1,(h q (mem_filter.mp hq).1).2,
        lt_of_not_ge (mem_filter.mp hq).2⟩)
    have he := sum_filter_add_sum_filter_not s (fun q => q≤(N/2)^2) cost
    have hl : 2*((N/2:ℕ):ℝ)≤N := by exact_mod_cast (show 2*(N/2)≤N by omega)
    linarith only [he,h₁,h₂,hl]


end FourSquareRefinement.Boxes
