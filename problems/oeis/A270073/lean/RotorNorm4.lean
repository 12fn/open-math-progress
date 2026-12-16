import RotorRound4
namespace FourSquareRefinement.Rotor
open Quaternion
variable {p n m : ℕ}
variable {w v t a b : ℍ[ℤ]} {s r : ℤ}

def nextS (n : ℕ) (s : ℤ) (t : ℍ[ℤ]) := (n:ℤ)+s*normSq (centerQ s t)-2*(t*star (centerQ s t)).re
def nextT (n : ℕ) (s : ℤ) (t : ℍ[ℤ]) := (↑(n:ℤ) : ℍ[ℤ])-t*star (centerQ s t)

lemma keep (hw : normSq w=n) (he : t=w*b) (s : ℤ) :
    nextT n s t=w*(star w-b*star (centerQ s t)) := by
  rw [nextT,mul_sub,self_mul_star,hw,← mul_assoc,← he]
  rfl

lemma rem_norm (ht : normSq t=(n:ℤ)*s) :
    normSq (remQ s t)=s*nextS n s t := by
  rw [remQ,sub_eq_add_neg,normSq_add,normSq_neg,normSq_smul,star_neg,
    Quaternion.star_smul,mul_neg,mul_smul_comm,re_neg,re_smul,smul_eq_mul,ht,nextS]
  ring

lemma rem_prod (ht : normSq t=(n:ℤ)*s) :
    t*star (remQ s t)=s • nextT n s t := by
  rw [remQ,star_sub,Quaternion.star_smul,mul_sub,self_mul_star,ht,mul_smul_comm,
    nextT,smul_sub,Quaternion.coe_mul,mul_coe_eq_smul]
  rfl

lemma next_norm (hs : 0<s) (ht : normSq t=(n:ℤ)*s) :
    normSq (nextT n s t)=(n:ℤ)*nextS n s t := by
  have he := congrArg normSq (rem_prod ht)
  rw [map_mul,normSq_star,rem_norm ht,ht,normSq_smul] at he
  apply mul_left_cancel₀ (show s^2≠0 by positivity)
  linear_combination -he


end FourSquareRefinement.Rotor
