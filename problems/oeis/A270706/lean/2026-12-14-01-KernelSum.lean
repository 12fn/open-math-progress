import Expand
namespace A270706.Grid
open Finset Real Filter
noncomputable section
open scoped Classical

open ArithmeticFunction
def sign8 : ArithmeticFunction ℂ := ⟨fun n => chi n,by norm_num [chi]⟩
lemma sign8_mul : IsMultiplicative sign8 := by
  refine ⟨?_,?_⟩
  · change (chi 1 : ℂ) = 1
    norm_num [chi]
  · intro m n _
    change (chi (m*n):ℂ) = (chi m:ℂ)*chi n
    rw [chi_mul,Int.cast_mul]

def modifier (z b : ℂ) (p : ℕ) := if Inert p then 1-z else b
def coeff (z b : ℂ) := sign8.pmul (prodPrimeFactors (modifier z b))

lemma coeff_mult (z b : ℂ) : IsMultiplicative (coeff z b) :=
  sign8_mul.pmul (IsMultiplicative.prodPrimeFactors _)

lemma coeff_formula (z b : ℂ) {d : ℕ} (hd : d ≠ 0) :
    coeff z b d = (chi d:ℂ) * ∏ p ∈ d.primeFactors, modifier z b p := by
  rw [coeff,pmul_apply,prodPrimeFactors_apply hd]
  rfl

lemma coeff_prime (z b : ℂ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    coeff z b (p^(k+1)) = (chi p:ℂ)^(k+1) * modifier z b p := by
  let f : ℕ →* ℤ := ⟨⟨chi,by decide⟩,chi_mul⟩
  have he : chi (p^(k+1)) = chi p ^(k+1) := by change f (p^(k+1)) = f p ^(k+1);rw [map_pow]
  rw [coeff_formula z b (pow_ne_zero _ hp.ne_zero),Nat.primeFactors_pow_succ,
      hp.primeFactors,prod_singleton,he,Int.cast_pow]

lemma coeff_local (z b : ℂ) {p : ℕ} (hp : p.Prime) (hp' : p ≠ 2) (e : ℕ) :
    ∑ i ∈ range (e+1), coeff z b (p^i) =
    (if Inert p ∧ e%2 = 1 then z else 1) * (if Inert p then 1 else 1+e*b) := by
  rw [sum_range_succ',pow_zero,(coeff_mult z b).1,add_comm]
  by_cases hi : Inert p
  · have hc : chi p = -1 := by unfold chi;have := hi.2;split_ifs <;> omega
    simp only [hi,true_and,if_true,mul_one]
    rw [← local_telescoping]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [coeff_prime z b hp,hc,modifier,if_pos hi,stepTerm,pow_succ]
    push_cast;ring
  · have hc : chi p = 1 := by
      have := hp.eq_two_or_odd.resolve_left hp'
      unfold Inert at hi
      unfold chi;split_ifs <;> first | rfl | exfalso; apply hi; exact ⟨hp,by omega⟩
    simp [coeff_prime z b hp,modifier,hi,hc]


def splitProd (b : ℂ) (m : ℕ) :=
  ∏ p ∈ m.primeFactors, if Inert p then 1 else 1+(m.factorization p:ℂ)*b

theorem weighted_expansion {m : ℕ} (hm : m%8 = 1) (z b : ℂ) :
    ∑ d ∈ m.divisors, coeff z b d = z^(offending m).card * splitProd b m := by
  have hf := (isMultiplicative_zeta.natCast (R:=ℂ)).mul (coeff_mult z b)
  rw [← coe_zeta_mul_apply,hf.multiplicative_factorization _ (by omega : m ≠ 0)]
  have he : offending m = m.primeFactors.filter
      (fun p => Inert p ∧ m.factorization p % 2 = 1) := by
    ext p; simp only [offending,distinct,mem_filter,and_assoc]
  rw [he,←prod_const,prod_filter,splitProd,←prod_mul_distrib]
  unfold Finsupp.prod
  rw [Nat.support_factorization]
  refine prod_congr rfl fun p hp => ?_
  obtain ⟨h1,h2,_⟩ := Nat.mem_primeFactors.mp hp
  have h3 : p ≠ 2 := by intro he;rw [he] at h2;omega
  dsimp only
  rw [coe_zeta_mul_apply,Nat.sum_divisors_prime_pow h1,coeff_local z b h1 h3]

theorem odd_expansion {m : ℕ} (hm : m%8 = 1) (z : ℂ) :
    ∑ d ∈ m.divisors, coeff z 0 d = z^(offending m).card := by
  simp [weighted_expansion hm,splitProd]

end
end A270706.Grid
