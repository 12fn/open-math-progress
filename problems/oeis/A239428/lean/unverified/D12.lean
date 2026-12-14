import D11
namespace A239428.Runs
open Finset Ramp OMA.S_oeis_a239428
open scoped Classical

def bend (f : ℕ → ℤ) (t : ℕ) := f (t+2) + f t - 2*f (t+1)

def spike (c j t : ℕ) : ℤ := if t+j=c then 1 else 0

def hinge (c t : ℕ) : ℤ := (↑(t+1-c:ℕ))

theorem tent_eq (l r t : ℕ) :
    (tent l r t : ℤ) = (t:ℤ)+1-hinge l t-hinge r t+hinge (l+r) t := by
  unfold tent hinge
  omega

theorem hinge_bend (c t : ℕ) : bend (hinge c) t = spike c 2 t := by
  unfold bend hinge spike
  split <;> omega

theorem tent_bend (l r t : ℕ) :
    bend (fun i => (tent l r i:ℤ)) t = spike (l+r) 2 t - spike l 2 t - spike r 2 t := by
  have h₁ := hinge_bend l t
  have h₂ := hinge_bend r t
  have h₃ := hinge_bend (l+r) t
  simp only [bend,tent_eq,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at *
  linarith

theorem step_bend (l t : ℕ) :
    bend (fun i => if i<l then 1 else 0) t = spike l 1 t - spike l 2 t := by
  simp only [bend,spike]
  split_ifs <;> omega

theorem spike_nonneg (c j t : ℕ) : 0 ≤ spike c j t := by unfold spike;split <;> decide

theorem spike_sum (c j : ℕ) (D : Finset ℕ) : ∑ t ∈ D, spike c j t ≤ 1 := by
  calc
    _ ≤ ∑ t ∈ D, (if t=c-j then (1:ℤ) else 0) := by
      apply sum_le_sum
      intro t ht
      unfold spike
      split_ifs <;> omega
    _ ≤ _ := by rw [sum_ite_eq'];split <;> decide

end A239428.Runs
