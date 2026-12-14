import D121
namespace A239428.Point
open OMA.S_oeis_a239428 Finset Lag Scale Explicit
open Triple (order)
open scoped Classical
variable {n : ℕ}

variable {m D : ℕ}

def Numerous (n D : ℕ) :=
  ∃ i ≤ order n, D*2^i < n*(losses n i D).card ∧
    ∃ z ∈ shell n i, (ordered (z+2^i)).card+D < (ordered z).card

theorem numerous (ha : a n ≤ 1)
    (ht : (2+(order n+1)*D)*2^(order n+1) < F n (order n+1)) : Numerous n D := by
  obtain ⟨i,hi,hh⟩ := additive ha ht
  have he : D*2^i < n*(losses n i D).card := by
    linarith only [hh,loss_sum n i D]
  have hp : 0 < (losses n i D).card := Nat.pos_of_mul_pos_left ((Nat.zero_le _).trans_lt he)
  obtain ⟨z,hz⟩ := card_pos.mp hp
  exact ⟨i,by omega,he,z,mem_filter.mp hz⟩

theorem twelve (hm : 23 ≤ m) :
    (2+(m+1)*12)*2^(m+1)*2^(m-1) ≤ 9*5^(m-1) := by
  induction m, hm using Nat.le_induction with
  | base => decide +kernel
  | succ m hm ih =>
    rw [show m+1-1=m-1+1 by omega,pow_succ 5,pow_succ 2 (m+1),pow_succ 2 (m-1)]
    have hh : 4*(2+(m+1+1)*12) ≤ 5*(2+(m+1)*12) := by omega
    linarith only [ih,Nat.mul_le_mul_right (2^(m+1)*2^(m-1)) hh]

def allowed (n D : ℕ) := (2+(order n+1)*D)*2^(order n+1) < F n (order n+1)

theorem allow_twelve (hn : 8389969 < n) : allowed n 12 := by
  have hm : 23 ≤ order n := Nat.le_log_of_pow_le (by decide) (by omega)
  have ht := strong_top (m:=order n) hn (Nat.pow_log_le_self _ (by omega))
    (Nat.lt_pow_succ_log_self (by decide) _)
  exact lt_of_mul_lt_mul_right ((twelve hm).trans_lt ht) (Nat.zero_le _)

theorem losses_twelve (hn : 8389969 < n) (ha : a n ≤ 1) : Numerous n 12 :=
  numerous ha (allow_twelve hn)

end A239428.Point
