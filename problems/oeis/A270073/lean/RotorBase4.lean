import Quarter4
namespace FourSquareRefinement.Rotor
open Quaternion
variable {p n m : ℕ}

variable {R : Type} [CommRing R]
def turn (w v a : ℍ[R]) := star w*a*v

def coord (X : ℍ[R]) (i : Fin 4) : R :=
  match i with
  | 0 => X.re
  | 1 => X.imI
  | 2 => X.imJ
  | 3 => X.imK

lemma coext {X Y : ℍ[R]} (h : ∀ i, coord X i = coord Y i) : X=Y :=
  Quaternion.ext _ _ (h 0) (h 1) (h 2) (h 3)

lemma null_products {w v : ℍ[R]} (hw : normSq w=0) (hv : normSq v=0)
    (a b : ℍ[R]) :
    turn w v a*star (turn w v b)=0 ∧ star (turn w v b)*turn w v a=0 := by
  unfold turn
  simp only [star_mul,star_star]
  constructor
  · rw [mul_assoc,← mul_assoc v,self_mul_star,hv]
    simp
  rw [mul_assoc,← mul_assoc _ (star w*a),mul_assoc (star b),
      ← mul_assoc w,self_mul_star,hw]
  simp

lemma twice_minors {X Y : ℍ[R]} (h₁ : X*star Y=0) (h₂ : star Y*X=0) (i j : Fin 4) :
    2*(coord X i*coord Y j-coord X j*coord Y i)=0 := by
  have a := congrArg (fun t : ℍ[R] => t.imI) h₁
  have b := congrArg (fun t : ℍ[R] => t.imI) h₂
  have c := congrArg (fun t : ℍ[R] => t.imJ) h₁
  have d := congrArg (fun t : ℍ[R] => t.imJ) h₂
  have e := congrArg (fun t : ℍ[R] => t.imK) h₁
  have f := congrArg (fun t : ℍ[R] => t.imK) h₂
  simp only [imI_mul,imJ_mul,imK_mul,re_star,imI_star,imJ_star,imK_star,
    imI_zero,imJ_zero,imK_zero] at a b c d e f
  fin_cases i <;> fin_cases j <;> simp only [coord]
  · ring
  · linear_combination -a-b
  · linear_combination -c-d
  · linear_combination -e-f
  · linear_combination a+b
  · ring
  · linear_combination -e+f
  · linear_combination c-d
  · linear_combination c+d
  · linear_combination e-f
  · ring
  · linear_combination -a+b
  · linear_combination e+f
  · linear_combination -c+d
  · linear_combination a-b
  ring


end FourSquareRefinement.Rotor
