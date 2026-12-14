import agg2
import composite
namespace PrimeCollision
open Finset OMA.S_oeis_a242292

theorem growth_lower (hc : okRelations = true) {n A L : ℕ}
    (hn : 8 ≤ n) (hl : 2 ≤ L) (hnL : n ≤ 2^L) (ha : n ≤ A^2)
    (ha2 : 2 ≤ A) (hsmall : (smallPart (2^n-n) A)^8 < 2^n)
    (h : ¬ ∃ p, Prim n p) :
    n < 32768*L*(sourceSet n A).card*growthTotal n A := by
  have he := growth_cover hc (by omega : 0 < n) hl hnL ha ha2 h
  have h2 : 2^(n-1) ≤ 2^n-n := by
    have h3 : n ≤ 2^(n-1) := by simpa [Nat.sub_add_cancel (by omega : 1 ≤ n)] using
      (show n-1+1 ≤ 2^(n-1) from Nat.lt_two_pow_self)
    have h4 : 2^n = 2^(n-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
    omega
  have h3 := Nat.pow_le_pow_left (h2.trans he) 8
  rw [mul_pow,← pow_mul,← pow_mul] at h3
  have h4 := h3.trans_lt (Nat.mul_lt_mul_of_pos_left hsmall (by positivity))
  rw [← pow_add] at h4
  have h5 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h4
  have h6 : n < 4*lightBits n A L := by omega
  have h7 := Nat.pow_lt_pow_left h6 (by decide : (2:ℕ) ≠ 0)
  rw [mul_pow] at h7
  have h8 := h7.trans_le (Nat.mul_le_mul_left _ (light_bits_square n A L))
  apply Nat.lt_of_mul_lt_mul_left (a := n)
  nlinarith only [h8]

theorem growth_obstruction (hc : okRelations = true) {n m : ℕ}
    (hm : 2^50 ≤ m) (hl : 4^(2*m-2) < n) (hu : n ≤ 4^(2*m)) (h : ¬ ∃ p, Prim n p) :
    n < 131072*m*(sourceSet n (4^m)).card*growthTotal n (4^m) := by
  have h1 : n ≤ 2^(4*m) := hu.trans_eq (by
    rw [show 4*m = 2*(2*m) by ring,pow_mul 2 2]; rfl)
  have h2 : n ≤ (4^m)^2 := by rw [← pow_mul,mul_comm m]; exact hu
  have h3 : 8 ≤ n := le_trans (by decide : 8 ≤ 4^2)
    ((Nat.pow_le_pow_right (by decide) (by omega : 2 ≤ 2*m-2)).trans hl.le)
  have h4 : 2 ≤ 4^m := (show 2 ≤ 4 by decide).trans (Nat.le_self_pow (by omega) _)
  exact (growth_lower hc h3 (by omega : 2 ≤ 4*m) h1 h2 h4 (low_eighth hm hl hu) h).trans_eq (by ring)

#print axioms growth_obstruction


