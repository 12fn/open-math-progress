import TargetScale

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

def near (M R Z : ℕ) := R≤M ∧ M*Z^4≤R*Z^4+2048*M

theorem near.half (h : near M R Z) (hz : 8200≤Z) : M≤2*R := by
  have hu := Nat.le_self_pow (by decide : 4≠0) Z
  have ht := Nat.mul_le_mul_right M (by omega : 4096≤Z^4)
  rw [mul_comm (Z^4) M] at ht
  apply Nat.le_of_mul_le_mul_right _ (show 0<Z^4 by omega)
  rw [mul_assoc]
  have := h.2
  omega

theorem center_close (ht : 0<T) (hv : Z^4≤T) (hl : (T*U)^2≤M)
    (hu : M<((T+1)*U)^2) : near M ((T*U)^2) Z := by
  refine ⟨hl,?_⟩
  have hh : M ≤ (T*U)^2+3*T*U^2 := by
    apply hu.le.trans
    rw [mul_pow,mul_pow]
    nlinarith [Nat.mul_le_mul_right (U^2) (show (T+1)^2≤T^2+3*T by nlinarith)]
  apply (Nat.mul_le_mul_right _ hh).trans
  rw [add_mul]
  apply Nat.add_le_add_left
  calc
    3*T*U^2*Z^4 ≤ 3*T*U^2*T := Nat.mul_le_mul_left _ hv
    _ = 3*(T*U)^2 := by ring
    _ ≤ 2048*M := Nat.mul_le_mul (by decide) hl

theorem origin_near (e : Choice n Z k) (hk : 12≤k) :
    near (8*n+1) (origin n Z*Z^40*origin n Z) Z := by
  have hz := e.pos
  have h := (Nat.pow_le_pow_right hz (by decide : 4≤8)).trans (origin_min e hk)
  rw [show origin n Z*Z^40*origin n Z=(origin n Z*Z^20)^2 by ring]
  apply center_close (lt_of_lt_of_le (by positivity) h) h
  · exact Nat.le_sqrt'.mp (origin_floor n Z)
  apply Nat.sqrt_lt'.mp
  rw [add_mul,one_mul,origin,mul_comm (root n/Z^20)]
  exact Nat.lt_mul_div_succ _ (by positivity)

theorem res_near (e : Choice n Z k) (hx : x<4*Z^(k+1)) :
    near (8*n+1) (res n x) Z := by
  have hl := e.min
  have ht : 8*x^4*Z^4≤2048*(8*n+1) := by
    calc
      _ ≤ 8*(4*Z^(k+1))^4*Z^4 := by gcongr
      _ = 2048*Z^(4*k+8) := by rw [mul_pow,← pow_mul];ring
      _ ≤ _ := Nat.mul_le_mul_left _ hl
  apply And.intro (by unfold res;omega)
  have hh : (8*n+1)*Z^4≤(res n x+8*x^4)*Z^4 := Nat.mul_le_mul_right _ (by unfold res;omega)
  rw [add_mul (res n x)] at hh
  omega

end
end A262954.LogMean

