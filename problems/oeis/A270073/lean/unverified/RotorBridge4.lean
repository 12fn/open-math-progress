import RotorSmall4
namespace FourSquareRefinement.Rotor
open Quaternion
variable {p n m : ℕ}
variable {w v t a b : ℍ[ℤ]} {s r : ℤ}

lemma companion (hn : 0<n) (hw : normSq w=n) (hv : normSq v=(n:ℤ)*s)
    (he : a*v=w*b) : normSq b=s*normSq a := by
  have h := congrArg normSq he
  rw [map_mul,map_mul,hw,hv] at h
  apply mul_left_cancel₀ (show (n:ℤ)≠0 by positivity)
  linear_combination -h

lemma pull (hs : Squarefree n) (hw : normSq w=n) (hv : normSq v=(n:ℤ)*s) :
    ∃ a b : ℍ[ℤ], small n a ∧ a*v=w*b ∧ normSq b=s*normSq a := by
  obtain ⟨a,b,ha,hb⟩ := collision (w:=w) (v:=v) hs (dvd_of_eq hw.symm) ⟨s,hv⟩
  have he := forward hs.ne_zero hw hb
  exact ⟨a,b,ha,he,companion (Nat.pos_of_ne_zero hs.ne_zero) hw hv he⟩

lemma reverse_pull (he : a*v=w*b) : a*v*star b=normSq b • w := by
  rw [he,mul_assoc,self_mul_star,mul_coe_eq_smul]

lemma transfer (hw : normSq w=n) (he : t=w*b) :
    star w*t=(n:ℤ) • b := by
  rw [he,← mul_assoc,star_mul_self,hw,coe_mul_eq_smul]

lemma recover (hn : n≠0) (hw : normSq w=n) (hh : star w*t=(n:ℤ) • b) :
    t=w*b := by
  have h : turn w t 1=(n:ℤ) • b := by rwa [turn,mul_one]
  simpa using forward hn hw h


end FourSquareRefinement.Rotor
