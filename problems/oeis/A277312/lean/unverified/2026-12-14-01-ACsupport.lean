import ACinsert
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma extract_support (S : Finset ℕ) (hp : ∀ q ∈ S, Nat.Prime q) :
    ∃ k : ℕ, Cyclic k ∧ k.primeFactors ⊆ S ∧
      S ⊆ k.primeFactors ∪ (carmichael k).primeFactors := by
  induction S using Finset.induction_on_min with
  | empty => exact ⟨1,⟨squarefree_one,Nat.coprime_one_left _⟩,by simp,empty_subset _⟩
  | insert q S hmin ih =>
    obtain ⟨k,hc,hs,ht⟩ := ih (fun r hr => hp r (mem_insert_of_mem hr))
    have hk := Nat.pos_of_ne_zero hc.sq.ne_zero
    have hq := hp q (mem_insert_self ..)
    by_cases hd : q ∣ carmichael k
    · exact ⟨k,hc,hs.trans (subset_insert ..),insert_subset
        (mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hq,hd,(lam_pos hk).ne'⟩)) ht⟩
    have hck := hc.insert_min hq (fun r hr => hmin r (hs hr)) hd
    refine ⟨q*k,hck,?_⟩
    rw [Nat.primeFactors_mul hq.ne_zero hk.ne',hq.primeFactors,singleton_union]
    refine ⟨insert_subset_insert q hs,insert_subset (mem_union_left _ (mem_insert_self ..)) ?_⟩
    exact ht.trans (union_subset_union (subset_insert ..)
      (Nat.primeFactors_mono (carmichael_dvd (dvd_mul_left ..))
        (lam_pos (Nat.mul_pos hq.pos hk)).ne'))

structure CoreOf (k n : ℕ) : Prop extends Cyclic k where
  dvd : k ∣ n
  cover : n.primeFactors ⊆ k.primeFactors ∪ (carmichael k).primeFactors

lemma core_exists (n : ℕ) : ∃ k : ℕ, CoreOf k n := by
  obtain ⟨k,hc,hs,ht⟩ := extract_support n.primeFactors (fun _ => Nat.prime_of_mem_primeFactors)
  have h : k ∣ n := by
    nth_rw 1 [← Nat.prod_primeFactors_of_squarefree hc.sq]
    exact (prod_dvd_prod_of_subset _ _ id hs).trans (Nat.prod_primeFactors_dvd _)
  exact ⟨k,hc,h,ht⟩

lemma CoreOf.unique {k l n : ℕ} (hn : 0 < n) (hk : CoreOf k n) (hl : CoreOf l n) : k=l :=
  hk.toCyclic.unique hl.toCyclic ((Nat.primeFactors_mono hk.dvd hn.ne').trans hl.cover)
    ((Nat.primeFactors_mono hl.dvd hn.ne').trans hk.cover)
#print axioms CoreOf.unique
#print axioms core_exists

end OMA.A277312
