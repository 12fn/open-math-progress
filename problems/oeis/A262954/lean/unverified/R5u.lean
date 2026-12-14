import R5t
open OMA.S_oeis_a262954
namespace A262954
namespace Linear
open Finset Sift SplitSieve
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M N : ℕ} {A S T d e : Finset ℕ}
variable {x y z u v w t c W : ℝ} {h : Bool}
open RedLog (pool mem_pool factors rate)
open Moments (seen)
open DivSum

theorem clean_many (hn : (2*H)^4 ≤ n) (hi : i ∈ clean n N H)
    (hf : ¬∃ y, P n (point n i) y) : 2 ≤ (factors n N i).card := by
  let R := Sift.residual n i
  have hr : 0 < R := res_pos n i
  obtain ⟨k,he,hb⟩ := sf_spec hr
  have h₁ := card_pos.mpr (reds_nonempty hn (clean_spec.mp hi).1 he hb hf)
  have h₂ := reds_even hb (squarefree_residue he).2
  have hs : reds (sf R) ⊆ factors n N i := by
    intro p hp
    obtain ⟨ht,hm⟩ := mem_filter.mp hp
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp ht
    have h := hd.trans (sf_dvd hr)
    have hl : N < p := lt_of_not_ge fun h' =>
      (clean_spec.mp hi).2 _ (mem_primes.mpr ⟨hpr,hm,h'⟩) h
    exact mem_filter.mpr ⟨mem_pool.mpr ⟨hpr,hm,(Nat.le_of_dvd hr h).trans
      (RedLog.residual_le n i),hl⟩,h⟩
  exact le_trans (by omega : 2 ≤ (reds (sf R)).card) (card_le_card hs)

def domain (n N X : ℕ) := (pool N X).filter fun p => (blocked n p).Nonempty

def paired (n N X : ℕ) (T : Finset ℕ) :=
  (domain n N X \ T).filter fun p => ∃ q ∈ domain n N X \ T, p ≠ q ∧ p*q ≤ 8*n+1

theorem sub_domain (hw : (2*H)^4 ≤ n) (hi : i ∈ clean n N H)
    (hf : ¬∃ y, P n (point n i) y) (hn : 0 < N) (hu : 8*n+1 ≤ N*X) :
    factors n N i ⊆ domain n N X := by
  intro p hp
  have ht := all_inside (clean_many hw hi hf) hn hu hp
  have he := residue_divides (mem_pool.mp ht).1 (phase_spec hw (clean_spec.mp hi).1).1
  exact mem_filter.mpr ⟨ht,_,he.mpr (mem_filter.mp hp).2⟩

theorem sub_paired (hw : (2*H)^4 ≤ n) (hi : i ∈ clean n N H)
    (hf : ¬∃ y, P n (point n i) y) (hn : 0 < N) (hu : 8*n+1 ≤ N*X)
    (ht : ∀ p ∈ T, ¬p ∣ Sift.residual n i) :
    factors n N i ⊆ paired n N X T := by
  have hs : factors n N i ⊆ domain n N X \ T := by
    intro p hp
    exact mem_sdiff.mpr ⟨sub_domain hw hi hf hn hu hp,fun h => ht p h (mem_filter.mp hp).2⟩
  intro p hp
  obtain ⟨q,hq,he⟩ := exists_mem_ne (clean_many hw hi hf) p
  exact mem_filter.mpr ⟨hs hp,q,hs hq,he.symm,RedCut.pair_le hp hq he.symm⟩

def uses (n i : ℕ) (S : Finset ℕ) := ∑ p ∈ S, seen n i p

theorem uses_nn (n i : ℕ) (S : Finset ℕ) : 0 ≤ uses n i S :=
  sum_nonneg fun _ _ => seen_nn ..

theorem cost_pair (hw : (2*H)^4 ≤ n) (hi : i ∈ clean n N H)
    (hf : ¬∃ y, P n (point n i) y) (hn : 0 < N) (hu : 8*n+1 ≤ N*X) (T : Finset ℕ) :
    2 ≤ uses n i (paired n N X T) + 2*uses n i T := by
  by_cases ht : ∀ p ∈ T, ¬p ∣ Sift.residual n i
  · apply le_add_of_le_of_nonneg _ (mul_nonneg (by norm_num) (uses_nn ..))
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (sub_paired hw hi hf hn hu ht)
      (fun p _ _ => seen_nn n i p))
    rw [sum_congr rfl (show ∀ p ∈ factors n N i, seen n i p = 1 from
      fun p hp => if_pos (mem_filter.mp hp).2),sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast clean_many hw hi hf
  push Not at ht
  obtain ⟨p,hp,hd⟩ := ht
  have hh : 1 ≤ uses n i T :=
    (show 1 = seen n i p from (if_pos hd).symm).trans_le
      (single_le_sum (fun q _ => seen_nn n i q) hp)
  linarith only [hh,uses_nn n i (paired n N X T)]

end
end Linear



end A262954
