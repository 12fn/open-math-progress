import D122
namespace A239428.Point
open OMA.S_oeis_a239428 Finset Lag Scale Explicit
open Triple (order)
open scoped Classical
variable {n : ℕ}

variable {m j D : ℕ}

def quota (n : ℕ) := max 12 (n/(8192*(order n+1)^5))

theorem additive_large (hm : 32 ≤ order n) :
    (2^(order n+1))^2 < 4096*(order n+1)^4*F n (order n+1) := by
  have hn : n ≠ 0 := by
    intro h
    simp [order,h] at hm
  have h := half_mass hm (Nat.pow_log_le_self 2 hn)
  calc
    _ < (64*(order n+1)^2*(good 0 (n/2)).card)^2 := by gcongr
    _ = 4096*(order n+1)^4*(good 0 (n/2)).card^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (top_sum (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n))

theorem absorb (hj : 1 ≤ j) (hd : 2 ≤ D) (hu : D*(8192*j^5) ≤ n) :
    4096*j^4*(2+j*D) ≤ n := by
  have h : 2 ≤ j*D := by exact hd.trans (Nat.le_mul_of_pos_left _ hj)
  linarith only [Nat.mul_le_mul_left (4096*j^4) h,hu]

theorem allow_quota (hn : 8389969 < n) : allowed n (quota n) := by
  let j := order n+1
  let d := n/(8192*j^5)
  change allowed n (max 12 d)
  rcases le_or_gt d 12 with hd|hd
  · rw [max_eq_left hd]
    exact allow_twelve hn
  rw [max_eq_right hd.le]
  have hu : n < 2^j := Nat.lt_pow_succ_log_self (by decide) _
  have ht : 4096*j^4*(2+j*d) ≤ n := absorb (by unfold j;omega) (by omega)
    (Nat.div_mul_le_self ..)
  have hm : 32 ≤ order n := by
    have hm : 23 ≤ order n := Nat.le_log_of_pow_le (by decide) (by omega)
    by_contra! hl
    have he := Nat.pow_le_pow_right (by decide : 0 < 2) (show j ≤ 32 by unfold j;omega)
    have hs := Nat.pow_le_pow_left (show 24 ≤ j by unfold j;omega) 5
    have hr : 1 ≤ d := by omega
    have hh := (Nat.le_mul_of_pos_left (8192*j^5) hr).trans (Nat.div_mul_le_self ..)
    omega
  unfold allowed
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (4096*j^4))
  calc
    _ = 4096*j^4*(2+j*d)*2^j := by change 4096*j^4*((2+j*d)*2^j)=_;ring
    _ ≤ (2^j)^2 := by rw [sq];exact Nat.mul_le_mul_right _ (ht.trans hu.le)
    _ < _ := additive_large hm

theorem many (hn : 8389969 < n) (ha : a n ≤ 1) : Numerous n (quota n) :=
  numerous ha (allow_quota hn)

end A239428.Point
