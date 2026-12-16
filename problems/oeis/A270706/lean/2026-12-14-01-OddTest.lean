import Graft
namespace A270706.Grid
open Finset Real Filter
open Sift (hi lo tax)
noncomputable section
set_option exponentiation.threshold 5000

open scoped Classical
open OMA.S_oeis_a270706
def nonsquares (n H B : ℕ) := (signed n H B).filter fun x =>
    ¬ ∃ u : ℕ,(shift n x).toNat = u^2

def numOdd (n : ℕ) (x : ℤ) := (offending (shift n x).toNat).card
def oddDamp (n H B : ℕ) (r : ℝ) := ∑ x ∈ nonsquares n H B, (-r)^(numOdd n x/2)

lemma odd_terms {n H B : ℕ} (hn : fits n H B) {x : ℤ} (hx : x ∈ nonsquares n H B) :
    Even (numOdd n x) ∧ (numOdd n x = 0 → ∃ v, Represents n v ∧ v.1 = x) := by
  obtain ⟨hx,hs⟩ := mem_filter.mp hx
  obtain ⟨hx0,hm,_⟩ := signed_info hn hx
  have h8 : (shift n x).toNat % 8 = 1 := by have := shift_mod n x;omega
  refine ⟨odd_even h8,fun h0 => from_norm hx0 (by omega : shift n x = ↑(shift n x).toNat)
    (odd_norm h8 hs ?_)⟩
  intro p hp
  by_contra he
  rw [Nat.even_iff] at he
  let m := (shift n x).toNat
  change m.factorization p % 2 ≠ 0 at he
  have h1 : p ∈ m.primeFactors := by
    rw [←Nat.support_factorization,Finsupp.mem_support_iff]
    omega
  have h2 : p ∈ offending m := mem_filter.mpr ⟨mem_filter.mpr ⟨h1,hp⟩,by omega⟩
  exact (card_pos.mpr ⟨p,h2⟩).ne' h0

theorem odd_failure {n H B : ℕ} (h : fits n H B) (hf : ¬DoubleRep n)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    oddDamp n H B r ≤ 1 + (((nonsquares n H B).card:ℝ)-1)*r^2 := by
  have hc : ((nonsquares n H B).filter fun x => numOdd n x = 0).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    obtain ⟨u,hu,eu⟩ := (odd_terms h hi).2 hi'
    obtain ⟨v,hv,ev⟩ := (odd_terms h hj).2 hj'
    have e : u = v := by by_contra ne;exact hf ⟨u,v,hu,hv,ne⟩
    exact eu.symm.trans (e ▸ ev : u.1 = j)
  have he := sum_le_sum (s:=nonsquares n H B) fun x hx => damp_term hr hr' (odd_terms h hx).1
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,←sum_filter,sum_const,nsmul_eq_mul] at he
  apply he.trans
  have hc' : (((nonsquares n H B).filter fun x => numOdd n x = 0).card:ℝ) ≤ 1 :=
    by exact_mod_cast hc
  linarith [mul_le_mul_of_nonneg_right hc' (by nlinarith : 0 ≤ 1-r^2)]

#print axioms odd_failure

end
end A270706.Grid
