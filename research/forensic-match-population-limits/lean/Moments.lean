import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open Filter Topology
namespace Moments
noncomputable section

def H (d : ℝ) (t : ℕ) :=
  d*4^t + d*(d-1)*3*2^t + d*(d-1)*(d-2)

def G (d : ℝ) (t : ℕ) :=
  d*16^t +
  d*(d-1)*(6*4^t + 15*6^t + 24*8^t + 2*16^t) +
  d*(d-1)*(d-2)*(1 + 24*2^t + 24*3^t + 94*4^t + 12*8^t) +
  d*(d-1)*(d-2)*(d-3)*(16 + 82*2^t + 22*4^t) +
  d*(d-1)*(d-2)*(d-3)*(d-4)*(17 + 12*2^t) +
  d*(d-1)*(d-2)*(d-3)*(d-4)*(d-5)*2

def HM (d : ℝ) (t : ℕ) := (2:ℝ)^t*d^3
def GM (d : ℝ) (t : ℕ) := (4:ℝ)^t*d^5*(2*d-1+3*((3/2:ℝ)^t-1))

theorem one (d : ℝ) : H d 0 = HM d 0 ∧ G d 0 = GM d 0 := by
  unfold H G HM GM
  constructor <;> ring

theorem h_strict (d : ℝ) (hd : 2 ≤ d) (t : ℕ) (ht : 0 < t) :
    HM d t / H d t < (2:ℝ)^t := by
  have d0 : 0 < d := by linarith
  have a : 1 < (2:ℝ)^t := one_lt_pow₀ (by norm_num) ht.ne'
  have b : 1 < (4:ℝ)^t := one_lt_pow₀ (by norm_num) ht.ne'
  have hh : d^3 < H d t := by
    unfold H
    have h1 : 0 < d-1 := by linarith
    linarith only [mul_pos d0 (sub_pos.mpr b),
      mul_pos (mul_pos d0 h1) (sub_pos.mpr a)]
  have h : 0 < H d t := lt_trans (by positivity) hh
  exact (div_lt_iff₀ h).mpr (mul_lt_mul_of_pos_left hh (by positivity))

theorem midpoint (t : ℕ) : 2*(3/2:ℝ)^t ≤ 2^t + 1 := by
  induction t with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ, pow_succ]
    linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := n)]

set_option maxHeartbeats 800000
theorem g_lower (d : ℝ) (hd : 4 ≤ d) (t : ℕ) :
    d^5*(2*d-1) + d^4*(2*d-1)*(2^t-1) ≤ G d t := by
  have d0 : 0 < d := by linarith
  have d1 : 0 < d-1 := by linarith
  have d2 : 0 < d-2 := by linarith
  have d3 : 0 < d-3 := by linarith
  have d4 : 0 ≤ d-4 := by linarith
  have p2 : 1 ≤ (2:ℝ)^t := one_le_pow₀ (by norm_num)
  have p3 : (2:ℝ)^t ≤ 3^t := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have p4 : (2:ℝ)^t ≤ 4^t := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have p6 : (2:ℝ)^t ≤ 6^t := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have p8 : (2:ℝ)^t ≤ 8^t := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have p16 : (2:ℝ)^t ≤ 16^t := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have a : (24:ℝ)+23*2^t ≤ 6*4^t + 15*6^t + 24*8^t + 2*16^t := by linarith
  have b : (111:ℝ)+44*2^t ≤ 1 + 24*2^t + 24*3^t + 94*4^t + 12*8^t := by linarith
  have c : (101:ℝ)+19*2^t ≤ 16 + 82*2^t + 22*4^t := by linarith
  have e : (27:ℝ)+2*2^t ≤ 17 + 12*2^t := by linarith
  unfold G
  linarith only [mul_le_mul_of_nonneg_left p16 d0.le,
    mul_le_mul_of_nonneg_left a (show 0 ≤ d*(d-1) by positivity),
    mul_le_mul_of_nonneg_left b (show 0 ≤ d*(d-1)*(d-2) by positivity),
    mul_le_mul_of_nonneg_left c (show 0 ≤ d*(d-1)*(d-2)*(d-3) by positivity),
    mul_le_mul_of_nonneg_left e (show 0 ≤ d*(d-1)*(d-2)*(d-3)*(d-4) by positivity)]

theorem g_strict (d : ℝ) (hd : 4 ≤ d) (t : ℕ) (ht : 0 < t) :
    GM d t / G d t < (4:ℝ)^t := by
  have d0 : 0 < d := by linarith
  have a : 1 < (2:ℝ)^t := one_lt_pow₀ (by norm_num) ht.ne'
  have b : 1 < (3/2:ℝ)^t := one_lt_pow₀ (by norm_num) ht.ne'
  have delta : d*(3*((3/2:ℝ)^t-1)) < (2*d-1)*(2^t-1) := by
    have h : 0 < d-2 := by linarith
    linarith only [mul_pos h (sub_pos.mpr a), mul_le_mul_of_nonneg_left (midpoint t) d0.le]
  have gg : d^5*(2*d-1+3*((3/2:ℝ)^t-1)) < G d t := by
    linarith only [g_lower d hd t, mul_lt_mul_of_pos_left delta (show 0 < d^4 by positivity)]
  have h : 0 < 2*d-1+3*((3/2:ℝ)^t-1) := by linarith
  have g : 0 < G d t := lt_trans (by positivity) gg
  apply (div_lt_iff₀ g).mpr
  unfold GM
  rw [mul_assoc]
  exact mul_lt_mul_of_pos_left gg (by positivity)
#print axioms one
#print axioms h_strict
#print axioms g_strict
end
end Moments
