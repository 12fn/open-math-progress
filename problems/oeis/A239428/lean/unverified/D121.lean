import D120
namespace A239428.Point
open OMA.S_oeis_a239428 Finset Lag Scale Explicit
open Triple (order count)
open scoped Classical
variable {n : ℕ}

variable {j D i : ℕ}

def losses (n i D : ℕ) := (shell n i).filter fun z =>
  (ordered (z+2^i)).card+D < (ordered z).card

theorem additive (ha : a n ≤ 1) (ht : (2+j*D)*2^j < F n j) :
    ∃ i < j, 2*F n i+2*D*2^i < F n (i+1) := by
  by_contra! h
  apply ht.not_ge
  induction j with
  | zero =>
    simpa [F] using ordered_small ha
  | succ j ih =>
    have hh : F n j ≤ (2+j*D)*2^j := by
      by_contra! h'
      exact h'.not_ge (ih h' (fun i hi => h i (by omega)))
    rw [pow_succ]
    linarith only [hh,h j (by omega)]

theorem loss_sum (n i D : ℕ) :
    F n (i+1) ≤ 2*F n i + D*2^i + n*(losses n i D).card := by
  have hs : F n (i+1) = (∑ z ∈ shell n i, (ordered z).card) + F n i := by
    have hh := Scale.split n i
    unfold count at hh
    exact_mod_cast hh
  have ht : (∑ z ∈ shell n i, (ordered (z+2^i)).card) ≤ F n i := by
    have hh := shift_le n i
    unfold count at hh
    exact_mod_cast hh
  have hh (z) (hz : z ∈ shell n i) :
      (ordered z).card ≤ (ordered (z+2^i)).card + D +
        if (ordered (z+2^i)).card+D < (ordered z).card then n else 0 := by
    split
    · have hm : (ordered z).card ≤ z := (card_filter_le ..).trans_eq (card_range z)
      have := (mem_shell.mp hz).1
      exact hm.trans ((Nat.le_add_right _ _).trans this |>.trans (Nat.le_add_left _ _))
    · omega
  have he := sum_le_sum hh
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at he
  unfold losses
  have hu := Nat.mul_le_mul_right D (shell_size n i)
  rw [mul_comm D,mul_comm n]
  omega

end A239428.Point
