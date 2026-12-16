import CircEq4
namespace FourSquareRefinement.Circle
open Quaternion Rotor
variable {n p m : ℕ} {w t : ℍ[ℤ]} {s : ℤ}

variable {F : Type} [Field F] {q : ℍ[F]}

def axis (i : Fin 3) (q : ℍ[F]) : F :=
  match i with
  | 0 => q.re^2+q.imI^2
  | 1 => q.re^2+q.imJ^2
  | 2 => q.re^2+q.imK^2

lemma choose_chart (i : Fin 3) (hn : normSq q=0) (hx : axis i q≠0) :
    ∃ r u : F, r^2+u^2= -1 ∧ star q*chart i r u=0 := by
  rw [normSq_def'] at hn
  fin_cases i
  · obtain ⟨r,u,h,h₁,h₂,h₃,h₄⟩ := solve hn hx
    refine ⟨r,u,h,?_⟩
    apply Quaternion.ext <;>
      simp only [re_mul,imI_mul,imJ_mul,imK_mul,re_star,imI_star,imJ_star,imK_star] <;> simp [chart] <;>
      first | linear_combination h₁ | linear_combination h₂ | linear_combination h₃ | linear_combination h₄
  · obtain ⟨r,u,h,h₁,h₂,h₃,h₄⟩ := solve (x:=q.re) (y:=q.imJ) (z:=q.imK) (u:=q.imI)
      (by linear_combination hn) hx
    refine ⟨r,u,h,?_⟩
    apply Quaternion.ext <;>
      simp only [re_mul,imI_mul,imJ_mul,imK_mul,re_star,imI_star,imJ_star,imK_star] <;> simp [chart] <;>
      first | linear_combination h₁ | linear_combination h₂ | linear_combination h₃ | linear_combination h₄
  obtain ⟨r,u,h,h₁,h₂,h₃,h₄⟩ := solve (x:=q.re) (y:=q.imK) (z:=q.imI) (u:=q.imJ)
    (by linear_combination hn) hx
  refine ⟨r,u,h,?_⟩
  apply Quaternion.ext <;>
    simp only [re_mul,imI_mul,imJ_mul,imK_mul,re_star,imI_star,imJ_star,imK_star] <;> simp [chart] <;>
      first | linear_combination h₁ | linear_combination h₂ | linear_combination h₃ | linear_combination h₄


end FourSquareRefinement.Circle
