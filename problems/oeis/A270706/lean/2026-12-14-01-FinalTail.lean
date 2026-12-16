import TestAll

namespace A270706.Grid
open Finset Real Filter
open Sift (hi lo tax)
noncomputable section
set_option exponentiation.threshold 5000

open scoped Classical
open Sift (badCount badOrder bad_even)
def offending (m : ℕ) := (distinct m).filter fun p => m.factorization p % 2 = 1

lemma odd_norm {m : ℕ} (hm : m%8 = 1) (hs : ¬∃ u : ℕ,m=u^2)
    (ha : ∀ p, Inert p → Even (m.factorization p)) : PositiveNorm m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have hm1 : 1 < m := by
      have : m ≠ 1 := fun h => hs ⟨1,h⟩
      omega
    by_cases ht : Pass m
    · exact sifted_norm hm1 (Or.inl hm) ht
    unfold Pass at ht
    push Not at ht
    obtain ⟨p,hp,hd,_,hsp⟩ := ht
    have hi := inert_of_dvd hm hp hd hsp
    have hpos := hp.factorization_pos_of_dvd (by omega) hd
    have he : 2 ≤ m.factorization p := by obtain ⟨i,hi⟩ := ha p hi;omega
    obtain ⟨k,rfl⟩ := (hp.pow_dvd_iff_le_factorization (by omega : m ≠ 0)).mpr he
    have hk : 0 < k := Nat.pos_of_ne_zero fun e => by rw [e] at hm1;omega
    have hlt : k < p^2*k := lt_mul_of_one_lt_left hk (one_lt_pow₀ hp.one_lt (by decide))
    apply scale_norm hp.pos
    apply ih k hlt (core_mod hm rfl)
    · rintro ⟨u,rfl⟩;exact hs ⟨p*u,(mul_pow ..).symm⟩
    · intro q hq
      have h := ha q hq
      rw [Nat.factorization_mul (by have := hp.pos;positivity) hk.ne',Nat.factorization_pow,
        Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at h
      obtain ⟨j,hj⟩ := h
      exact Nat.even_iff.mpr (by omega)

lemma odd_even {m : ℕ} (hm : m%8=1) : Even (offending m).card := by
  have he : (offending m).card = ∑ p ∈ m.primeFactors, badOrder m p % 2 := by
    have hs : offending m = m.primeFactors.filter (fun p => badOrder m p % 2 = 1) := by
      ext p
      rw [offending,distinct,mem_filter,mem_filter,mem_filter];unfold Inert badOrder chi
      by_cases h : p ∈ m.primeFactors
      · have := (Nat.mem_primeFactors.mp h).1
        split_ifs <;> simp_all <;> omega
      · simp [h]
    rw [hs,Finset.card_filter]
    refine sum_congr rfl fun p hp => ?_
    split <;> omega
  rw [Nat.even_iff,he,←Finset.sum_nat_mod]
  exact Nat.even_iff.mp (bad_even hm)


open OMA.S_oeis_a270706
lemma clean_rep {n B i : ℕ} (hi : limited n B i)
    (h0 : (offending (shift n (i+1)).toNat).card = 0) :
    ∃ v,Represents n v ∧ v.1 = i+1 := by
  let m := (shift n (i+1)).toNat
  have hm := hi.1
  have he : shift n (i+1) = m := by unfold m;omega
  apply from_norm (by omega) he
  apply odd_norm (by have := shift_mod n (i+1);omega)
  · rintro ⟨u,hu⟩
    apply hi.2.2.2.1
    exact ⟨u,by rw [he,hu];push_cast;rfl⟩
  · intro p hp
    by_contra hh
    rw [Nat.even_iff] at hh
    have h1 : p ∈ m.primeFactors := by
      rw [←Nat.support_factorization,Finsupp.mem_support_iff]
      omega
    have h2 : p ∈ offending m := mem_filter.mpr ⟨mem_filter.mpr ⟨h1,hp⟩,by omega⟩
    exact (card_pos.mpr ⟨p,h2⟩).ne' h0

theorem explicit_odd_obstruction {n : ℕ} (hn : 67108864 ≤ n) (hf : ¬ DoubleRep n) :
    ∃ H B, block n H B ∧ ∃ i < 5*H, limited n B i ∧
      Even (offending (shift n (i+1)).toNat).card ∧
      (offending (shift n (i+1)).toNat).card ∈ Icc 2 64 := by
  obtain ⟨H,B,h,S,hS,hs⟩ := uniform_distinct hn
  have hex : ∃ i ∈ S, (offending (shift n (i+1)).toNat).card ≠ 0 := by
    by_contra! he
    obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp hS
    obtain ⟨u,hu,eu⟩ := clean_rep (hs i hi).2 (he i hi)
    obtain ⟨v,hv,ev⟩ := clean_rep (hs j hj).2 (he j hj)
    exact hf ⟨u,v,hu,hv,by intro e;rw [e,ev] at eu;omega⟩
  obtain ⟨i,hi,hz⟩ := hex
  obtain ⟨hx,ht⟩ := hs i hi
  have he := odd_even (m:=(shift n (i+1)).toNat) (by have := shift_mod n (i+1);have := ht.1;omega)
  refine ⟨H,B,h,i,hx,ht,he,mem_Icc.mpr ⟨?_,(card_le_card (filter_subset ..)).trans ht.2.2.2.2.1⟩⟩
  obtain ⟨k,hk⟩ := he
  omega


end
end A270706.Grid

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


end
end A270706.Grid

namespace A270706.Grid
open Finset Real Filter
open Sift (hi lo tax)
noncomputable section
set_option exponentiation.threshold 5000

open scoped Classical
def stepTerm (z : ℂ) (i : ℕ) := (z-1)*(-1)^i

lemma local_telescoping (z : ℂ) (e : ℕ) :
    1 + ∑ i ∈ range e, stepTerm z i = if e%2=1 then z else 1 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [sum_range_succ,←add_assoc,ih,stepTerm]
    rcases Nat.even_or_odd e with h|h
    · rw [Even.neg_one_pow h]
      have := Nat.even_iff.mp h
      rw [if_neg (by omega),if_pos (by omega)];ring
    · rw [Odd.neg_one_pow h]
      have := Nat.odd_iff.mp h
      rw [if_pos (by omega),if_neg (by omega)];ring

lemma odd_product (z : ℂ) (m : ℕ) :
    (∏ p ∈ distinct m, (1 + ∑ i ∈ range (m.factorization p), stepTerm z i)) =
      z^(offending m).card := by
  simp only [local_telescoping,←prod_filter,prod_const,offending]


end
end A270706.Grid
#print axioms A270706.Grid.explicit_odd_obstruction
#print axioms A270706.Grid.odd_failure
#print axioms A270706.Grid.odd_product
