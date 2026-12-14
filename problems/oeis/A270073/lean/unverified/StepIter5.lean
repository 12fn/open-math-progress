import StepBlend5
namespace FourSquareRefinement.Stepanov
open Polynomial Finset
variable {F : Type*} [Field F] {p Q h r s D : ℕ} {f P : F[X]} {x e : F}

noncomputable def turn (f : F[X]) (k : ℕ) (A : F[X]) :=
  f*derivative A+C (k:F)*derivative f*A

lemma turn_le (hf : f.natDegree≤4) (k : ℕ) (A : F[X]) :
    (turn f k A).natDegree ≤ A.natDegree+4 := by
  unfold turn
  apply (natDegree_add_le _ _).trans
  apply max_le
  · apply natDegree_mul_le.trans
    have := natDegree_derivative_le A
    omega
  apply natDegree_mul_le.trans
  have he := natDegree_mul_le (p:=C (k:F)) (q:=derivative f)
  rw [natDegree_C] at he
  have := natDegree_derivative_le f
  omega

lemma turn_many (hf : f.natDegree≤4) (k l j : ℕ) :
    ((turn f k)^[l] (X^j)).natDegree≤j+4*l := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    exact (turn_le hf k _).trans (by omega)

lemma prod_rule (f : F[X]) (k : ℕ) :
    f*derivative (f^k)=f^k*C (k:F)*derivative f := by
  cases k
  · simp
  rw [derivative_pow_succ,pow_succ,Nat.cast_succ]
  ring

lemma turn_deriv (hQ : (Q:F)=0) (i k : ℕ) (A : F[X]) :
    f*derivative (X^(Q*i)*f^k*A)=X^(Q*i)*f^k*turn f k A := by
  have he : derivative ((X:F[X])^(Q*i))=0 := by simp [derivative_pow,hQ]
  rw [derivative_mul,derivative_mul,he,turn]
  linear_combination X^(Q*i)*A*prod_rule f k

lemma iter_step (f A : F[X]) (l : ℕ) :
    iter f (l+1) A=f*derivative (iter f l A) := Function.iterate_succ_apply' _ _ _

lemma iter_term (hQ : (Q:F)=0) (a : Ix r s) (l : ℕ) :
    iter f l (term Q h f a)=X^(Q*a.1.val)*f^(a.2.2.val*h)*
      (turn f (a.2.2.val*h))^[l] (X^a.2.1.val) := by
  induction l with
  | zero => rfl
  | succ l ih => rw [iter_step,ih,turn_deriv hQ,Function.iterate_succ_apply']

lemma iter_blend (c : Ix r s → F) (T : Ix r s → F[X]) (l : ℕ) :
    iter f l (blend c T)=blend c (fun a => iter f l (T a)) := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [iter_step,ih,blend,derivative_sum,mul_sum,blend]
    apply sum_congr rfl
    intro a _
    rw [iter_step,derivative_mul,derivative_C]
    ring

end FourSquareRefinement.Stepanov
