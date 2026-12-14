import TvLevel
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

lemma tv_classify {M : ℕ} (hm : 1<M) (hl : M.primeFactorsList.length≤2) :
    IsPrimePow M ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p<q ∧ M=p*q := by
  have he := Nat.prod_primeFactorsList (show M≠0 by omega)
  cases h : M.primeFactorsList with
  | nil => simp [h] at he;omega
  | cons p l =>
    have hp := Nat.prime_of_mem_primeFactorsList (show p∈M.primeFactorsList by simp [h])
    cases l with
    | nil =>
      simp [h] at he
      exact .inl ((isPrimePow_nat_iff M).mpr ⟨p,1,hp,by decide,by simpa using he⟩)
    | cons q l =>
      have hq := Nat.prime_of_mem_primeFactorsList (show q∈M.primeFactorsList by simp [h])
      simp [h] at hl
      subst l
      simp [h] at he
      rcases lt_trichotomy p q with h'|h'|h'
      · exact .inr ⟨p,q,hp,hq,h',he.symm⟩
      · subst q
        exact .inl ((isPrimePow_nat_iff M).mpr ⟨p,2,hp,by decide,by rwa [sq]⟩)
      exact .inr ⟨q,p,hq,hp,h',by rw [mul_comm,he]⟩

lemma tv_final_bound {D R A : ℝ} (hd : 1≤D) (hr : D≤R) (ha : 0<A) :
    (4*D+1)^3*263+(4*D+1)*((2*R+1)*A+(2*R*(1500*D)+1)*16) ≤
      (300000+15*A)*R*D^2 := by
  have hd0 : 0<D := by linarith
  have hr0 : 0<R := by linarith
  calc
    _ ≤ (5*D)^3*263+(5*D)*((3*R)*A+(3001*R*D)*16) := by
      gcongr <;> nlinarith
    _ ≤ (5*D)^2*(5*R)*263+(5*D)*((3*R)*A*D+(3001*R*D)*16) := by
      rw [pow_succ (5*D) 2]
      have hh := le_mul_of_one_le_right (show 0≤3*R*A by positivity) hd
      gcongr
    _ ≤ _ := by nlinarith [show 0≤R*D^2 by positivity]
