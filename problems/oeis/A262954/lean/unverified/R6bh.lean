import R6bg
open OMA.S_oeis_a262954
namespace A262954
namespace Flex
open Finset Sift SplitSieve Bilinear Straight Joint Tight
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s d M R A : ℕ}
variable {v t h b δ z l : ℝ} {a f : ℕ → ℝ}
variable {u w c : ℕ}
open MainWeight (root Fine)
open Bands (leftEnd rightEnd modSet span' threshold)

theorem maximum (hy : 0 < Y) (hd : (4*(Y*D))^4 ≤ n) :
    ∃ H ≥ D, (4*(Y*H))^4 ≤ n ∧ n < (4*(Y*(H+1)))^4 :=
  greedy_step (fun t => (4*(Y*t))^4)
    (fun t => le_trans ((Nat.le_mul_of_pos_left _ hy).trans
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 4))) (Nat.le_self_pow (by decide) _)) hd

theorem near (hh : 0 < H) (hn : n < (4*(Y*(H+1)))^4) :
    8*n+1 ≤ (16*Y*H)^4 := by
  calc
    _ ≤ 2^4*(4*(Y*(H+1)))^4 := by omega
    _ = (2*(4*(Y*(H+1))))^4 := (mul_pow ..).symm
    _ ≤ (16*Y*H)^4 := Nat.pow_le_pow_left (by nlinarith only [Nat.mul_le_mul_left Y hh]) _

theorem compare (e : Params q u w K s) (hz : 1 < Z)
    (hy : Y ≤ Z^w) (hn : M ≤ (16*Y*H)^4)
    (hh : H ≤ Z^(4*w+2)*D) (hd : Z^(20*s) ≤ D) :
    M^q ≤ D^(4*q+1) := by
  have h₁ : 16 ≤ Z^4 := Nat.pow_le_pow_left hz 4
  have h₂ : 16*Y*H ≤ Z^(4+w+(4*w+2))*D := by
    rw [pow_add,pow_add,mul_assoc (_^_*_^_)]
    exact Nat.mul_le_mul (Nat.mul_le_mul h₁ hy) hh
  have h₃ : (4+w+(4*w+2))*(4*q) ≤ 20*s := by
    have ht := Nat.mul_le_mul_right q e.large
    linarith only [e.many,ht,Nat.zero_le w,Nat.zero_le (w*q)]
  apply le_trans (Nat.pow_le_pow_left (hn.trans (Nat.pow_le_pow_left h₂ 4)) q)
  rw [← pow_mul,mul_pow,← pow_mul,pow_succ']
  exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right (by omega) h₃).trans hd)

end
end Flex
namespace Flex
open Finset Sift SplitSieve Bilinear Straight Joint Tight
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s d M R A : ℕ}
variable {v t h b δ z l : ℝ} {a f : ℕ → ℝ}
variable {u w c : ℕ}
open MainWeight (root Fine)
open Bands (leftEnd rightEnd modSet span' threshold)

theorem step_le (e : Params q u w K s) (hz : 1 < Z)
    (hm : m ≤ Z^(4*w)) (hh : Z^(29*s) ≤ H) : m^q ≤ H := by
  apply le_trans (Nat.pow_le_pow_left hm q)
  rw [← pow_mul]
  apply le_trans _ hh
  apply Nat.pow_le_pow_right (by omega)
  linarith only [e.many,Nat.zero_le w,Nat.zero_le (q*w)]

def errorSize (n H m : ℕ) : ℚ :=
  H/(m:ℚ) / (↑(Nat.log 2 (8*n+1)+1:ℕ))^241

structure Window (q n H m r Z D X : ℕ) : Prop where
  left : (4*(Z*H))^4 ≤ n
  bottom : 1 < Z
  small : Z^q ≤ H
  step : m^q ≤ H
  prime : smooth Z m
  res : r < m
  lo : (8*n+1)^q ≤ D^(4*q+1)
  lt : D < X
  hi : X^20 ≤ (8*n+1)^11

def LargeSum (q n c : ℕ) : Prop :=
  ∃ H m r Z D X, Window q n H m r Z D X ∧
    errorSize n H m < |∑ d ∈ modSet Z D X, term c n H m r d|

theorem largeSum (e : Params q u w K s) (g : Base n H j K s)
    (hj : atLeast K s ≤ j) (hy : Y ≤ cutoff j^w)
    (hn : 8*n+1 ≤ (16*Y*H)^4) (hh : cutoff j^(29*s) ≤ H)
    (hf : Spike c n H j K s w) : LargeSum q n c := by
  obtain ⟨X,hx,m,hm,hs,r,hr,hd,hf⟩ := hf
  have hz := cutoff_le j
  have hp : 0 < m := by omega
  have hh' := span_bound e hj hh hp hm
  have ht := floor_large e hj hh hp hm
  have he : cutoff j ≤ cutoff j^(4*w) :=
    Nat.le_self_pow (by have := e.large;omega) _
  refine ⟨H,m,r,cutoff j,start H m K s j,X,
    ⟨g.space,hz,step_le e hz he hh,step_le e hz hm hh,hs,hr,
      compare e hz hy hn hh' ht,hd,hx.2⟩,?_⟩
  have h₁ : cutoff j ≤ 8*n+1 := by
    have h₂ := (Nat.le_self_pow (by decide : 4 ≠ 0) _).trans g.space
    have h₃ := Nat.le_mul_of_pos_right (cutoff j) g.len
    omega
  apply lt_of_le_of_lt _ hf
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (by exact_mod_cast log_le hj h₁)

end
end Flex

end A262954
