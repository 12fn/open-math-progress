import PrimePressure

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

variable {B N : ℕ}
open SplitSieve (point)
variable {S : Finset ℕ}

open Taper (Choice)
open MainWeight (root)

def origin (n Z : ℕ) := root n/Z^20

theorem origin_floor (n Z : ℕ) : origin n Z * Z^20 ≤ root n :=
  Nat.div_mul_le_self .. 

theorem origin_min (e : Choice n Z k) (hk : 12≤k) : Z^8 ≤ origin n Z := by
  have hz := e.pos
  rw [origin,Nat.le_div_iff_mul_le (by positivity),← pow_add]
  exact (Nat.pow_le_pow_right hz (by omega : 8+20 ≤ 2*k+4)).trans e.sqrt

theorem origin_max (e : Choice n Z k) :
    origin n Z * Z^20 ≤ Z^(2*k+5) := by
  apply (origin_floor n Z).trans
  have h : root n ^2≤8*n+1 := Nat.le_sqrt'.mp le_rfl
  apply le_of_not_gt
  intro ht
  apply (Nat.pow_lt_pow_left ht (by decide : 2≠0)).not_ge
  rw [← pow_mul]
  exact h.trans (e.max.trans (Nat.pow_le_pow_right e.pos (by omega)))

theorem origin_cap (e : Choice n Z k) :
    origin n Z * Z^40 ≤ Z^(16+(2*k+9)) := by
  rw [show (40:ℕ)=20+20 by decide,pow_add,← mul_assoc,
    show 16+(2*k+9)=2*k+5+20 by omega,pow_add Z (2*k+5)]
  exact Nat.mul_le_mul_right _ (origin_max e)

theorem standard (ht : 0<T) (hz : 0<Z) :
    Ladder (T*Z^40) (T*Z^32) (T*Z^8) T := by
  refine ⟨ht,Nat.le_mul_of_pos_right _ (by positivity),Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right hz (by decide)),Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right hz (by decide)),?_⟩
  ring

theorem choice_log (e : Choice n Z k) : log (↑(8*n+1:ℕ))≤Z := by
  have hh : 8*n+1≤2^Z := e.max.trans
    ((Nat.pow_le_pow_right e.pos (by omega : 4*k+9≤4*k+11)).trans e.fit)
  have h := log_le_log (show (0:ℝ)<↑(8*n+1:ℕ) by positivity) (Nat.cast_le.mpr hh)
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow] at h
  exact h.trans (mul_le_of_le_one_right (by positivity) (by linarith [log_two_lt_d9]))

end
end A262954.LogMean

