import Jfew
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma totient_sf {k : ℕ} (hs : Squarefree k) :
    k.totient = ∏ q ∈ k.primeFactors, (q-1) := by
  rw [Nat.totient_eq_prod_factorization hs.ne_zero,Finsupp.prod,Nat.support_factorization]
  refine prod_congr rfl fun q hq => ?_
  rw [Nat.factorization_eq_one_of_squarefree hs (Nat.prime_of_mem_primeFactors hq)
    (Nat.dvd_of_mem_primeFactors hq),Nat.sub_self,pow_zero,one_mul]

noncomputable def recordList (k : ℕ) (S : Finset ℕ) : List ℕ :=
  (k.totient / (∏ q ∈ S, (q-1))) :: S.toList.map (· - 1)

lemma record_product {k : ℕ} {S : Finset ℕ} (hs : Squarefree k) (hS : S ⊆ k.primeFactors) :
    (recordList k S).prod = k.totient := by
  have hd : (∏ q ∈ S, (q-1)) ∣ k.totient :=
    (totient_sf hs).symm ▸ prod_dvd_prod_of_subset _ _ (fun q => q-1) hS
  rw [recordList,List.prod_cons,prod_map_toList,Nat.div_mul_cancel hd]

lemma record_contains {k q : ℕ} {S : Finset ℕ} (hS : S ⊆ k.primeFactors) (hq : q ∈ S) :
    q-1 ∈ (recordList k S).tail := by
  exact List.mem_map.mpr ⟨q,mem_toList.mpr hq,rfl⟩

lemma list_small {Y : ℕ} {l : List ℕ} (hp : 0 < l.prod) (hy : l.prod ≤ Y) :
    ∀ d ∈ l, d ∈ Icc 1 Y := by
  intro d hd
  have hh := List.dvd_prod hd
  exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hh hp,(Nat.le_of_dvd hp hh).trans hy⟩

lemma record_dense {R Y k : ℕ} {S : Finset ℕ} (hs : Squarefree k)
    (hS : S ⊆ k.primeFactors) (hc : S.card = R/1000) (hy : k ≤ Y)
    (hw : (R:ℝ)^2/4 ≤ ((carmichael k).primeFactors.card:ℝ)) :
    recordList k S ∈ denseRows R Y := by
  have h0 := Nat.totient_pos.mpr (Nat.pos_of_ne_zero hs.ne_zero)
  have he := record_product hs hS
  have h1 := (Nat.totient_le k).trans hy
  refine mem_filter.mpr ⟨rowsList_mem.mpr ⟨?_,list_small (he.symm ▸ h0) (he.symm ▸ h1)⟩,?_,?_⟩
  · simp [recordList,hc,listLength]
  · exact he.trans_le h1
  · rw [he]
    exact hw.trans (Nat.cast_le.mpr (card_le_card
      (Nat.primeFactors_mono (carmichael_dvd_totient k) h0.ne')))
#print axioms record_dense

end OMA.A277312
