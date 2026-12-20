import Bases
import Defs

namespace Plane
open Complex
open scoped ComplexConjugate

theorem positive_data (s : ℝ) (hs : s^2=3) (hs' : 0 < s) :
    ∃ a b p q : ℝ, 0 < a ∧ 0 < b ∧ a^2 = 1+s ∧ b^2 = s-1 ∧
    p^2+q^2 = 2*(1+s) ∧ p*q = a*b := by
  have h1 : 1 < s := by nlinarith
  let u := Real.sqrt (2+2*s)
  have hu : u^2 = 2+2*s := Real.sq_sqrt (by linarith)
  have hu' : 0 < u := Real.sqrt_pos.2 (by linarith)
  have hl : u < 1+s := by nlinarith
  let a := Real.sqrt (1+s)
  let b := Real.sqrt (s-1)
  let p := Real.sqrt (1+s+u)
  let q := Real.sqrt (1+s-u)
  have ha : a^2 = 1+s := Real.sq_sqrt (by linarith)
  have hb : b^2 = s-1 := Real.sq_sqrt (by linarith)
  have hp : p^2 = 1+s+u := Real.sq_sqrt (by linarith)
  have hq : q^2 = 1+s-u := Real.sq_sqrt (by linarith)
  refine ⟨a,b,p,q, Real.sqrt_pos.2 (by linarith), Real.sqrt_pos.2 (by linarith),
    ha,hb,by linarith,?_⟩
  have e : (p*q)^2 = (a*b)^2 := by
    rw [mul_pow,mul_pow,hp,hq,ha,hb]
    nlinarith
  have h : 0 ≤ p*q := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have h' : 0 ≤ a*b := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  nlinarith

def row4 (a b p q : ℝ) (j : Fin 4) (e : ℂ) : V4 :=
  ![![(a:ℂ),a,b,b] j,
    e * ![(p:ℂ),q,0,0] j, e * ![(0:ℂ),0,p,q] j,
    e * ![(0:ℂ),0,-I*q,I*p] j, e * ![(q:ℂ),-p,0,0] j,
    ![(b:ℂ),-b,I*a,-I*a] j]

def sign (i : Bool) : ℂ := if i then 1 else -1

theorem eight_raw (s a b p q : ℝ) (hs : s^2=3) (ha : 0 < a) (hb : 0 < b)
    (ha' : a^2 = 1+s) (hb' : b^2 = s-1)
    (hsum : p^2+q^2 = 2*(1+s)) (hm : p*q = a*b) :
    Code simple4 prod4
      (fun u : Fin 4 × Bool => row4 a b p q u.1 (sign u.2)) (2+4*s) 2 := by
  have hm' : (p:ℂ)*q = a*b := by exact_mod_cast hm
  have ha0 : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb0 : (b:ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have aa : (a:ℂ)^2 = 1+s := by exact_mod_cast ha'
  have bb : (b:ℂ)^2 = s-1 := by exact_mod_cast hb'
  have sum : (p:ℂ)^2+(q:ℂ)^2 = 2*(1+s) := by exact_mod_cast hsum
  have ab : (a*b)^2 = 2 := by rw [mul_pow,ha',hb']; nlinarith
  refine ⟨?_,?_,?_⟩
  · rintro ⟨j,i⟩
    fin_cases j <;> cases i <;>
      simp [simple4,row4,sign,Matrix.cons_val,ha0,hb0] <;>
      first | linear_combination -hm' | linear_combination hm' | linear_combination -I * hm' | linear_combination I * hm'
  · rintro ⟨j,i⟩
    fin_cases j <;> cases i <;>
      simp [prod4,row4,sign,Matrix.cons_val] <;>
      ring_nf <;> (try simp only [Complex.I_sq]) <;> linear_combination aa + bb + sum
  · rintro ⟨j,i⟩ ⟨k,l⟩ hn
    by_cases he : j = k
    · subst k
      have hl : i ≠ l := fun e => hn (Prod.ext rfl e)
      have neg : prod4 (row4 a b p q j (sign i)) (row4 a b p q j (sign l)) = -2 := by
        cases i <;> cases l <;> try exact False.elim (hl rfl)
        all_goals fin_cases j <;>
          simp [prod4,row4,sign,Matrix.cons_val] <;>
          ring_nf <;> (try simp only [Complex.I_sq]) <;> linear_combination aa + bb - sum
      rw [neg]
      norm_num [Complex.normSq_apply]
    ·
      fin_cases j <;> fin_cases k <;> try exact False.elim (he rfl)
      all_goals
        simp [prod4,row4,Matrix.cons_val,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
        ring_nf
        all_goals nlinarith [sq_nonneg (a^2-b^2)]

theorem eight :
    ∃ (d : ℝ) (X : Fin 4 × Bool → V4), 0 < d ∧
      Code simple4 prod4 X (d * (2*(1+Real.sqrt 3)-1)) d := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  obtain ⟨a,b,p,q,ha,hb,aa,bb,hp,hm⟩ :=
    positive_data _ hs (Real.sqrt_pos.2 (by norm_num))
  refine ⟨2,fun u => row4 a b p q u.1 (sign u.2),by norm_num,?_⟩
  rw [show (2:ℝ) * (2*(1+Real.sqrt 3)-1) = 2+4*Real.sqrt 3 by ring]
  exact eight_raw _ a b p q hs ha hb aa bb hp hm

#print axioms Plane.eight
end Plane

namespace Plane
theorem eight_bases : Realized 4 (Fin 4 × Bool) 2 := by
  obtain ⟨d,X,hd,hp,hdg,hoff⟩ := eight
  refine ⟨d, fun j => columns4 (X j), hd, ?_, ?_⟩
  · intro i
    rw [cb4, lift4 _ (hp i), hdg]
  · intro i j h
    rw [cb4, lift4 _ (hp i), lift4 _ (hp j)]
    exact hoff i j h

#print axioms Plane.eight_bases
end Plane
