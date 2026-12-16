import Efiber
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

noncomputable def belowSquare (p : ℕ) :=
  (range (p^2)).filter fun k => k - carmichael k = p

lemma count_for_witness {p k : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hk : k < p^2) (he : k - carmichael k = p) :
    2^k.primeFactors.card =
      2 * (((successful p).filter fun u => u * partner p u = k).card + 1) := by
  obtain ⟨hpk,_,hs,_⟩ := witness_shape hp (by omega) hk he
  have hd := count_paired_divisors hs (by omega : 1 < k)
    (U:=upperDivisors p k) (fun _ => upperDivisors_spec hp hp2 hk he)
  have hnot : k ∉ (successful p).filter (fun u => u * partner p u = k) := by
    intro h
    exact hpk.asymm (mem_Ico.mp (mem_filter.mp (mem_filter.mp h).1).1).2
  rw [upperDivisors,card_insert_of_notMem hnot,Nat.card_divisors hs.ne_zero] at hd
  rw [← hd]
  refine Eq.trans (prod_const (s:=k.primeFactors) (b:=(2:ℕ))).symm ?_
  apply prod_congr rfl
  intro q hq
  rw [Nat.factorization_eq_one_of_squarefree hs (Nat.prime_of_mem_primeFactors hq)
    (Nat.dvd_of_mem_primeFactors hq)]

theorem inverse_count {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    ∑ k ∈ belowSquare p, 2^k.primeFactors.card =
      2 * ((successful p).card + (belowSquare p).card) := by
  have hm (u : ℕ) (hu : u ∈ successful p) : u * partner p u ∈ belowSquare p := by
    obtain ⟨_,_,hlt,he⟩ := success_sound hu
    exact mem_filter.mpr ⟨mem_range.mpr hlt,he⟩
  have hh := sum_fiberwise_of_maps_to (g:=fun u => u * partner p u) hm (fun _ => (1:ℕ))
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at hh
  calc
    _ = ∑ k ∈ belowSquare p, 2 * (((successful p).filter fun u => u * partner p u = k).card + 1) :=
      sum_congr rfl fun k hk => count_for_witness hp hp2
        (mem_range.mp (mem_filter.mp hk).1) (mem_filter.mp hk).2
    _ = _ := by rw [← mul_sum,sum_add_distrib,hh,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one]

lemma count_lb {p k : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hk : k < p^2) (he : k - carmichael k = p) :
    2^k.primeFactors.card ≤ 2 * ((successful p).card + 1) := by
  rw [count_for_witness hp hp2 hk he]
  exact Nat.mul_le_mul_left _ (Nat.succ_le_succ (card_filter_le ..))
#print axioms inverse_count
end OMA.A277312
