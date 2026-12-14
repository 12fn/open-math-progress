import Lag
namespace A239428.Lag
open Finset

theorem telescope_diff (C : ℕ → ℤ) {n d : ℕ} (hd : d ≤ n) :
    (∑ i ∈ range d, ∑ j ∈ range (2*i+1),
      (C (n-i+j+1) + C (n-i+j-1) - 2*C (n-i+j))) =
      C (n+d) + C (n-d) - 2*C n := by
  induction d with
  | zero => simp;ring
  | succ d ih =>
    let F (j : ℕ) := C (n-d+j) - C (n-d+j-1)
    have he : (∑ j ∈ range (2*d+1),
        (C (n-d+j+1) + C (n-d+j-1) - 2*C (n-d+j))) = F (2*d+1) - F 0 := by
      rw [← sum_range_sub F]
      apply sum_congr rfl
      intro j _
      unfold F
      rw [← Nat.add_assoc, Nat.add_sub_cancel]
      ring
    rw [sum_range_succ,ih (by omega),he]
    unfold F
    rw [Nat.add_zero (n-d),show n-d+(2*d+1) = n+(d+1) by omega,
      show n+(d+1)-1=n+d by omega,show n-d-1=n-(d+1) by omega]
    ring
end A239428.Lag
#print axioms A239428.Lag.telescope_diff
