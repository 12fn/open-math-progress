import Jencode
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


noncomputable def allMarks (R Y : ℕ) := (denseRows R Y) ×ˢ ((Icc 1 (peers R)) ×ˢ (Icc 0 (peers R ^ 2)))

noncomputable def marker (R k : ℕ) (S : Finset ℕ) :=
  (recordList k S, k.totient / carmichael k, k * peers R / carmichael k)

def Realizes (R : ℕ) (z : List ℕ × ℕ × ℕ) (p : ℕ) :=
  p.Prime ∧ ∃ k < p^2, k - carmichael k = p ∧ k.totient = z.1.prod ∧
    carmichael k * z.2.1 = k.totient ∧ k * peers R / carmichael k = z.2.2 ∧
    ∀ d ∈ z.1.tail, d+1 ∣ k

lemma mark_true {p R k : ℕ} {S : Finset ℕ} (hp : p.Prime)
    (hk : k < p^2) (he : k - carmichael k = p)
    (hs : Squarefree k) (hS : S ⊆ k.primeFactors) :
    Realizes R (marker R k S) p := by
  refine ⟨hp,k,hk,he,(record_product hs hS).symm,Nat.mul_div_cancel'
    (carmichael_dvd_totient k),rfl,?_⟩
  intro d hd
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (show d ∈ S.toList.map (· - 1) from hd)
  have hq := hS (mem_toList.mp hq)
  rw [Nat.sub_add_cancel (Nat.prime_of_mem_primeFactors hq).pos]
  exact Nat.dvd_of_mem_primeFactors hq

open scoped Classical in
noncomputable def marked (R Y : ℕ) (z : List ℕ × ℕ × ℕ) :=
  (Icc 1 Y).filter (Realizes R z)

def firstTerms (B : ℕ) (A : Finset ℕ) :=
  A.filter fun p => (A.filter fun q => q < p).card < B

lemma firstTerms_le (B : ℕ) (A : Finset ℕ) : (firstTerms B A).card ≤ B := by
  let T := firstTerms B A
  by_cases h : T.Nonempty
  · let p := T.max' h
    have hp : p ∈ T := max'_mem T h
    have hs : T.erase p ⊆ A.filter (fun q => q < p) := by
      intro q hq
      obtain ⟨hne,ht⟩ := mem_erase.mp hq
      exact mem_filter.mpr ⟨(mem_filter.mp ht).1,lt_of_le_of_ne (le_max' T q ht) hne⟩
    have hl := (card_le_card hs).trans_lt (mem_filter.mp hp).2
    rw [card_erase_of_mem hp] at hl
    change T.card ≤ B
    omega
  · change T.card ≤ B
    rw [not_nonempty_iff_eq_empty.mp h,card_empty]
    omega

noncomputable def earlyMarks (R Y : ℕ) :=
  (allMarks R Y).biUnion fun z => firstTerms (peers R) (marked R Y z)

lemma early_card (R Y : ℕ) :
    (earlyMarks R Y).card ≤ (denseRows R Y).card * (peers R * (peers R^2+1)) * peers R := by
  have hh := sum_le_sum (s:=allMarks R Y) fun z _ => firstTerms_le (peers R) (marked R Y z)
  refine card_biUnion_le.trans (hh.trans_eq ?_)
  simp [allMarks,card_product,Nat.card_Icc]
#print axioms early_card

end OMA.A277312
