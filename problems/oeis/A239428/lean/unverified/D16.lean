import D15
namespace A239428.Runs
open Finset Ramp OMA.S_oeis_a239428
open scoped Classical

theorem cancel (n t : ℕ) :
    ∑ x ∈ predSet n, spike (back x) 2 t = ∑ x ∈ succSet n, spike (back x) 1 t := by
  rw [pred_eq,sum_image (by intro i hi j hj he;exact Nat.add_right_cancel he)]
  apply sum_congr rfl
  intro x hx
  rw [back_succ (mem_ordered.mp (mem_filter.mp hx).2).1]
  simp [spike]

noncomputable def edgeHit (n t x : ℕ) :=
  if endsAt x then spike (back (n-x)) 2 t else 0

theorem reflect (n t : ℕ) : ∑ x ∈ ordered n, edgeHit n t (n-x) =
    ∑ x ∈ ordered n, edgeHit n t x := by
  apply sum_bij' (fun x _ => n-x) (fun x _ => n-x)
  · exact fun _ hx => swap hx
  · exact fun _ hx => swap hx
  · intro x hx
    have := pos_of_good (mem_ordered.mp hx).2
    omega
  · intro x hx
    have := pos_of_good (mem_ordered.mp hx).2
    omega
  · exact fun _ _ => rfl

theorem pieces {n x : ℕ} (hx : x ∈ ordered n) (t : ℕ) :
    bend (profile n x) t =
      (if x+1 ∉ ordered n then spike (back x + back (n-x)) 2 t else 0) +
      (if x+1 ∈ ordered n then spike (back x) 1 t else 0) -
      (if x-1 ∈ ordered n then spike (back x) 2 t else 0) -
      edgeHit n t x - edgeHit n t (n-x) := by
  obtain ⟨h₁,h₂⟩ := mem_ordered.mp hx
  have := pos_of_good h₂
  have hp := back_pos h₁
  have hq := back_pos h₂
  have he : (if x-1 ∈ ordered n then spike (back x) 2 t else 0) + edgeHit n t (n-x) =
      spike (back x) 2 t := by
    simp only [edgeHit,show n-(n-x)=x by omega,prior_iff hx]
    by_cases h : endsAt (n-x)
    · simp [h]
    · simp [h,spike]
      omega
  by_cases h : endsAt x
  · rw [end_bend h]
    have hn : x+1 ∉ ordered n := fun hu => (next_iff hx |>.mp hu).1 h
    rw [if_pos hn,if_neg hn,edgeHit,if_pos h]
    omega
  rw [inner_bend hx h,edgeHit,if_neg h]
  by_cases hn : x+1 ∈ ordered n
  · rw [if_neg (not_not.mpr hn),if_pos hn]
    omega
  rw [if_pos hn,if_neg hn]
  have hr : back (n-x) = 1 := by
    have : ¬ 1 < back (n-x) := fun hl => hn ((next_iff hx).mpr ⟨h,hl⟩)
    omega
  rw [hr,show spike (back x+1) 2 t = spike (back x) 1 t by simp [spike]]
  omega

end A239428.Runs
