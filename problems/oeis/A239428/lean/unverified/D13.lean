import D12
namespace A239428.Runs
open Finset Ramp OMA.S_oeis_a239428
open scoped Classical

noncomputable def profile (n x t : ℕ) : ℤ := (choices n t x).card
noncomputable def residual (n d : ℕ) : ℤ := ↑(ordered (n-d)).card - (past n d:ℤ)

theorem residual_sum (n d : ℕ) : residual n d = ∑ x ∈ ordered n, profile n x d := by
  rw [residual,partition n d,Nat.cast_add,add_sub_cancel_right,alive,Nat.cast_sum]
  rfl

theorem bend_sum (n t : ℕ) : bend (residual n) t =
    ∑ x ∈ ordered n, bend (profile n x) t := by
  simp only [bend,residual_sum,sum_sub_distrib,sum_add_distrib,mul_sum]

theorem end_bend {n x : ℕ} (he : endsAt x) (t : ℕ) :
    bend (profile n x) t =
      spike (back x + back (n-x)) 2 t - spike (back x) 2 t - spike (back (n-x)) 2 t := by
  have hf : profile n x = fun d => (tent (back x) (back (n-x)) d:ℤ) := by
    ext d
    rw [profile,choices_end he]
  rw [hf,tent_bend]

theorem inner_bend {n x : ℕ} (hx : x ∈ ordered n) (he : ¬endsAt x) (t : ℕ) :
    bend (profile n x) t = spike (back x) 1 t - spike (back x) 2 t := by
  have hf : profile n x = fun d => if d < back x then 1 else 0 := by
    ext d
    rw [profile,choices_inner he (mem_ordered.mp hx).2]
    split <;> simp
  rw [hf,step_bend]

theorem profile_total {n x : ℕ} (hx : x ∈ ordered n) (D : Finset ℕ) :
    -2 ≤ ∑ t ∈ D, bend (profile n x) t ∧ ∑ t ∈ D, bend (profile n x) t ≤ 1 := by
  have h (c j : ℕ) : 0 ≤ ∑ t ∈ D, spike c j t := sum_nonneg (fun _ _ => spike_nonneg ..)
  have hu := spike_sum (back x) 2 D
  have hl := h (back x) 2
  by_cases he : endsAt x
  · simp only [end_bend he,sum_sub_distrib]
    have := spike_sum (back x+back (n-x)) 2 D
    have := spike_sum (back (n-x)) 2 D
    have := h (back x+back (n-x)) 2
    have := h (back (n-x)) 2
    omega
  · simp only [inner_bend hx he,sum_sub_distrib]
    have := spike_sum (back x) 1 D
    have := h (back x) 1
    omega

end A239428.Runs
