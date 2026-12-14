import TransBase6
namespace FourSquareRefinement.Transfer
open Finset Real Weight
open scoped ArithmeticFunction
variable {N M A B X L i j n : ℕ} {f g h r : ArithmeticFunction ℝ}

lemma conv (f g : ArithmeticFunction ℝ) (n : ℕ) :
    (f*g) n= ∑ d ∈ n.divisors, f d * g (n/d) := by
  rw [ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal (fun i j => f i*g j)]

structure Model (X : ℕ) (f h r : ArithmeticFunction ℝ) : Prop where
  eqn : f=h*base
  init : h 1=1
  recu : twistLog h=h*r
  lim : ∀ d≤X, 0≤r d ∧ r d≤2*Λ d

lemma model_of (hi : f 1=1) (hf : ∀ a b : ℕ, f (a*b)=f a*f b)
    (hr : ∀ d≤X, 0≤Λ d*(f d-chi d) ∧ Λ d*(f d-chi d)≤2*Λ d) :
    ∃ h, Model X f h (kernel f-kernel base) := by
  obtain ⟨h,he⟩ := quotient f
  refine ⟨h,he,?_,quotient_log hf he,?_⟩
  · rwa [he,ArithmeticFunction.mul_apply_one,base_one,mul_one] at hi
  intro d hd
  change 0≤Λ d*f d-Λ d*chi d ∧ Λ d*f d-Λ d*chi d≤2*Λ d
  simpa only [mul_sub] using hr d hd

lemma Model.pos (hm : Model X f h r) (hn : n≤X) : 0≤h n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases lt_trichotomy n 1 with ht|rfl|ht
    · simp [show n=0 by omega]
    · rw [hm.init];norm_num
    apply nonneg_of_mul_nonneg_right _ (log_pos (show (1:ℝ)<n by exact_mod_cast ht))
    change 0≤twistLog h n
    rw [hm.recu,mul_comm,conv]
    apply sum_nonneg
    intro d hd
    obtain ⟨h₁,h₂⟩ := Nat.mem_divisors.mp hd
    have hp := Nat.pos_of_dvd_of_pos h₁ (by omega)
    have hb := Nat.le_of_dvd (by omega) h₁
    have hu := hm.lim d (by omega)
    rcases eq_or_lt_of_le (show 1≤d by omega) with hd|hd
    · subst d
      have h₃ : r 1=0 := le_antisymm (by simpa using hu.2) hu.1
      simp [h₃]
    have hs := Nat.div_lt_self (by omega : 0<n) hd
    exact mul_nonneg hu.1 (ih _ hs (by omega))

end FourSquareRefinement.Transfer
