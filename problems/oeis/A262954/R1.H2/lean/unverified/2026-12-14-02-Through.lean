import Explicit
namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)

theorem fewer (hb : 2^64≤b) (hx : X<2^b) :
    (fewThrough X).card ≤ 2^(751*(b-1)/1000) := by
  let w := Nat.log 2 b+1
  have hw : 64≤w := le_trans (by decide : 64≤65)
    (Nat.succ_le_succ (Nat.le_log_of_pow_le (by decide) hb))
  have hl : 2^30*w^2≤b := (square_floor hw).trans (Nat.pow_log_le_self _ (by omega))
  have hu : b≤2^w := (Nat.lt_pow_succ_log_self (by decide) _).le
  have ht : Nat.log 2 b+2 ≤ 2^w := Nat.lt_two_pow_self
  have hh := (Nat.mul_le_mul (Nat.mul_le_mul_left (2^(3213+3*b/4))
    (Nat.pow_le_pow_left hu 14)) (Nat.pow_le_pow_left ht 20))
  apply ((few_explicit hb hx).trans hh).trans
  rw [← pow_mul,← pow_mul,← pow_add,← pow_add]
  have hs := (Nat.mul_le_mul_left (2^30) (Nat.le_self_pow (by decide : 2≠0) w)).trans hl
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem few_power (hb : 2^64≤Nat.log 2 X+1) : (fewThrough X).card ^ 1000 ≤ X^751 := by
  have hp : 0<X := by by_contra! he;rw [show X=0 by omega,Nat.log_zero_right] at hb;omega
  have ht := fewer hb (Nat.lt_pow_succ_log_self (by decide : 1<2) X)
  apply (Nat.pow_le_pow_left ht 1000).trans
  rw [Nat.add_sub_cancel,← pow_mul]
  apply (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ 1000)).trans
  rw [mul_comm 751,pow_mul]
  exact Nat.pow_le_pow_left (Nat.pow_log_le_self _ hp.ne') _

end
end A262954.Window
