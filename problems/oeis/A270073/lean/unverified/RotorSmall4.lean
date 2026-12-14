import RotorBox4
namespace FourSquareRefinement.Rotor
open Quaternion
variable {p n m : ℕ}

variable {w v : ℍ[ℤ]}

def small (n : ℕ) (a : ℍ[ℤ]) := 0<normSq a ∧ (normSq a)^2≤16*(n:ℤ)

lemma collision (hs : Squarefree n) (hw : (n:ℤ) ∣ normSq w) (hv : (n:ℤ) ∣ normSq v) :
    ∃ a b : ℍ[ℤ], small n a ∧ turn w v a = (n:ℤ) • b := by
  let : NeZero n := ⟨hs.ne_zero⟩
  obtain ⟨f,hf⟩ := captures_of_sf hs hw hv
  have hc : Fintype.card (ZMod n) < Fintype.card (Cube (R n)) := by
    simp only [ZMod.card,Cube,Fintype.card_fun,Fintype.card_fin]
    exact above n
  obtain ⟨i,j,hn,he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Cube (R n) => f (point i)) hc
  obtain ⟨b,hb⟩ := mod_cancel (hf _ _ he)
  refine ⟨point i-point j,b,⟨?_,?_⟩,?_⟩
  · exact lt_of_le_of_ne normSq_nonneg
      (Ne.symm (normSq_ne_zero.mpr (sub_ne_zero.mpr (point_inj.ne hn))))
  · have hh : (R n:ℤ)^4≤n := by exact_mod_cast below n
    have hu := pow_le_pow_left₀ normSq_nonneg (point_dist i j) 2
    linarith
  rw [turn,mul_sub,sub_mul]
  exact hb

lemma cancel_z {x y : ℍ[ℤ]} {k : ℤ} (hk : k≠0) (he : k • x=k • y) : x=y := by
  apply Quaternion.ext
  · exact mul_left_cancel₀ hk (congrArg (fun t : ℍ[ℤ] => t.re) he)
  · exact mul_left_cancel₀ hk (congrArg (fun t : ℍ[ℤ] => t.imI) he)
  · exact mul_left_cancel₀ hk (congrArg (fun t : ℍ[ℤ] => t.imJ) he)
  exact mul_left_cancel₀ hk (congrArg (fun t : ℍ[ℤ] => t.imK) he)

lemma forward {a b : ℍ[ℤ]} (hn : n≠0) (hw : normSq w=n)
    (hh : turn w v a=(n:ℤ) • b) : a*v=w*b := by
  apply cancel_z (show (n:ℤ)≠0 by exact_mod_cast hn)
  have h := congrArg (fun t => w*t) hh
  change w*(star w*a*v)=w*((n:ℤ) • b) at h
  rwa [← mul_assoc,← mul_assoc,self_mul_star,hw,coe_mul_eq_smul,smul_mul_assoc,
    mul_smul_comm] at h


end FourSquareRefinement.Rotor
