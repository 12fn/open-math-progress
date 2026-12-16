import StepRoot5
namespace FourSquareRefinement.Stepanov
open Polynomial Finset
variable {F : Type*} [Field F] {p Q h r s D : ℕ} {f P : F[X]} {x e : F}

abbrev Ix (r s : ℕ) := Fin r × Fin s × Fin 2

def wt (Q h : ℕ) (a : Ix r s) := Q*a.1.val+a.2.1.val+a.2.2.val*h

lemma wt_inj (hQ : 2*h≤Q) (hs : s≤h) :
    Function.Injective (wt (r:=r) (s:=s) Q h) := by
  rintro ⟨i,j,k⟩ ⟨i',j',k'⟩ he
  have hu (a : Fin 2) : a.val*h=0 ∨ a.val*h=h := by
    fin_cases a <;> simp
  simp only [wt] at he
  have hi : i=i' := by
    have : Q*i.val<Q*i'.val+Q ∧ Q*i'.val<Q*i.val+Q := by
      have := hu k;have := hu k';omega
    rw [← Nat.mul_succ,← Nat.mul_succ] at this
    exact Fin.ext (by
      have h₁ := Nat.lt_of_mul_lt_mul_left this.1
      have h₂ := Nat.lt_of_mul_lt_mul_left this.2
      omega)
  subst i'
  fin_cases k <;> fin_cases k' <;> simp at he ⊢ <;> omega

noncomputable def term (Q h : ℕ) (f : F[X]) (a : Ix r s) :=
  X^(Q*a.1.val)*f^(a.2.2.val*h)*X^a.2.1.val

lemma split_term (a : Ix r s) (g : F[X]) :
    term Q h (X*g) a=X^(wt Q h a)*g^(a.2.2.val*h) := by
  unfold term wt
  rw [mul_pow,pow_add,pow_add]
  ring

lemma order_eq (a : Ix r s) {g : F[X]} (hg : g.eval 0≠0) :
    (term Q h (X*g) a).coeff (wt Q h a)≠0 := by
  rw [split_term,coeff_X_pow_mul',if_pos le_rfl,Nat.sub_self,coeff_zero_eq_eval_zero,eval_pow]
  exact pow_ne_zero _ hg

lemma order_lt (a : Ix r s) (g : F[X]) {n : ℕ} (hn : n<wt Q h a) :
    (term Q h (X*g) a).coeff n=0 := by
  rw [split_term,coeff_X_pow_mul',if_neg (not_le.mpr hn)]

end FourSquareRefinement.Stepanov
