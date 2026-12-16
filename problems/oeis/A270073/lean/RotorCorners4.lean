import RotorNorm4
namespace FourSquareRefinement.Rotor
open Quaternion
variable {p n m : ℕ}
variable {w v t a b : ℍ[ℤ]} {s r : ℤ}

lemma half_side {x : ℤ} (h : 4*x^2=s^2) : s ∣ 2*x := by
  have hh : (2*x)^2=s^2 := by linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with hh|hh <;> simp [hh]

lemma corner (hs : 0<s) (ht : normSq (remQ s t)=s^2) :
    ∃ d : ℍ[ℤ], (2:ℤ) • remQ s t=s • d := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := sides hs t
  rw [normSq_def'] at ht
  obtain ⟨e,he⟩ := half_side (s:=s) (x:=(remQ s t).re) (by linarith)
  obtain ⟨f,hf⟩ := half_side (s:=s) (x:=(remQ s t).imI) (by linarith)
  obtain ⟨g,hg⟩ := half_side (s:=s) (x:=(remQ s t).imJ) (by linarith)
  obtain ⟨k,hk⟩ := half_side (s:=s) (x:=(remQ s t).imK) (by linarith)
  exact ⟨⟨e,f,g,k⟩,Quaternion.ext _ _ he hf hg hk⟩

lemma flat (hs : 0<s) (ht : normSq t=(n:ℤ)*s)
    (he : nextS n s t=0 ∨ nextS n s t=s) : s ∣ (n:ℤ) := by
  have hrem := rem_norm ht
  have h : ∃ d : ℍ[ℤ], (2:ℤ) • remQ s t=s • d := by
    rcases he with he|he
    · rw [he,mul_zero,normSq_eq_zero] at hrem
      exact ⟨0,by simp [hrem]⟩
    apply corner hs
    rwa [he,← sq] at hrem
  obtain ⟨d,hd⟩ := h
  have h₂ : 2*(remQ s t*star (centerQ s t)).re = s*(d*star (centerQ s t)).re := by
    have h₃ := congrArg (fun z : ℍ[ℤ] => (z*star (centerQ s t)).re) hd
    simpa only [smul_mul_assoc,re_smul,smul_eq_mul] using h₃
  have h₄ := ht
  rw [rem_eq s t,normSq_add,hrem,normSq_smul,Quaternion.star_smul,
    mul_smul_comm,re_smul,smul_eq_mul] at h₄
  have h₅ : s ∣ nextS n s t := by rcases he with he|he <;> simp [he]
  obtain ⟨e,he'⟩ := h₅
  refine ⟨e+normSq (centerQ s t)+(d*star (centerQ s t)).re,?_⟩
  apply mul_left_cancel₀ hs.ne'
  linear_combination -h₄ + s*he' + s*h₂


end FourSquareRefinement.Rotor
