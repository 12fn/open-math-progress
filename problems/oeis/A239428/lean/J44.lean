import J43
namespace A239428.Cyclic
open OMA.S_oeis_a239428 Finset ZMod AddChar
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset (ZMod P)} {L T : Finset ℕ} {a b m n k r d : ℕ}

open Triple (order)

theorem expense_bound (d n : ℕ) (hd : d ≤ 6*(n+2)) :
    lengthBound d ≤ 2^32*(n+2)^2 := by
  have h₀ : Nat.log 2 d ≤ d := Nat.log_le_self .. 
  calc
    _ = 2 + 32*(d+2) + 2*(8192*(22+Nat.log 2 d))*(32*d) := rfl
    _ ≤ 2 + 32*(6*(n+2)+2) + 2*(8192*(22+6*(n+2)))*(32*(6*(n+2))) := by
      have h := h₀.trans hd
      gcongr
    _ ≤ _ := by ring_nf;omega

theorem allowance_bound (n : ℕ) : allowance n ≤ 2^32*(order n+2)^2 := by
  apply expense_bound
  unfold depth order
  have := Nat.log_le_self 2 (Nat.log 2 n+2)
  omega

theorem geometric (m : ℕ) (hm : 128 ≤ m) :
    2^58*(m+2)^2 ≤ 2^m := by
  induction m, hm using Nat.le_induction with
  | base => decide +kernel
  | succ m hm ih =>
    rw [pow_succ 2 m]
    have h : (m+1+2)^2 ≤ 2*(m+2)^2 := by nlinarith
    linarith only [h,ih]

theorem afford (hm : 128 ≤ order n) : 2^25*allowance n ≤ n-53 := by
  have hn : n ≠ 0 := by
    rintro rfl
    simp [order] at hm
  have hl := (geometric _ hm).trans (Nat.pow_log_le_self 2 hn)
  have he := allowance_bound n
  have h : 1 ≤ (order n+2)^2 := by exact Nat.succ_le_of_lt (by positivity)
  omega

end
end A239428.Cyclic
