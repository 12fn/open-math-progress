import J85
namespace A239428.Asymmetric
open OMA.S_oeis_a239428 Finset Sift Frequency Translates Partial Filter
open Triple (order base)
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M J q : ℕ} {A U : Finset ℕ}

theorem divisor_max {N : ℕ} {U : Finset ℕ} (hu : ∀ x ∈ U, x ≤ 2*N) :
    (divisors U).card ≤ U.card^2 * Nat.log 2 (2*N) := by
  have hh (z) (h : z ∈ U ×ˢ U) : (z.1-z.2).primeFactors.card ≤ Nat.log 2 (2*N) := by
    have he := hu _ (mem_product.mp h).1
    rcases Nat.eq_zero_or_pos (z.1-z.2) with hz|hz
    · simp [hz]
    exact (primes_card_log hz).trans (Nat.log_mono_right (by omega))
  have ht := sum_le_card_nsmul (U ×ˢ U) _ _ hh
  rw [smul_eq_mul,card_product,← sq] at ht
  exact le_trans card_biUnion_le ht

theorem many_residues {K Y N : ℕ} {U V : Finset ℕ} (hk : 8 ≤ K) (hy : K ≤ Y)
    (hy' : Y ≤ N) (hs : 1 ≤ U.card) (hd : 2*U.card ≤ K)
    (hc : 8*(U.card^2 * Nat.log 2 (2*N)) ≤ K)
    (hx : (Y^U.card)^40 ≤ 8*N) (hu : ∀ x ∈ U, x ≤ 2*N) (hv : V ⊆ Ioc N (3*N))
    (h : ∀ t ∈ V, ∀ x ∈ U, t-x ∈ enters N) :
    V.card * (base 8 * log Y)^U.card ≤
      32*N * (8*(1+10*log K))^U.card := by
  let P := primes K Y \ divisors U
  have hp : P ⊆ primes K Y := sdiff_subset
  have hc' : 1/2 ≤ ∏ p ∈ primes K Y \ P, Triple.unitFactor p := by
    have hs' : primes K Y \ P ⊆ divisors U := by
      intro i hi
      obtain ⟨hi,h'⟩ := mem_sdiff.mp hi
      by_contra hn
      exact h' (mem_sdiff.mpr ⟨hi,hn⟩)
    apply Triple.removed hk
    exact (Nat.mul_le_mul_left 8 ((card_le_card hs').trans (divisor_max hu))).trans hc
  have hl : V ⊆ range (8*N) := by
    intro t ht
    have := mem_Ioc.mp (hv ht)
    exact mem_range.mpr (by omega)
  have hh := general_bound hk hy hs hd hp hc' hx hl
    (fun p h' => classes hk hy' (hp h') (mem_sdiff.mp h').2 h)
  rw [Nat.cast_mul,Nat.cast_ofNat,← mul_assoc (4:ℝ) 8,show (4:ℝ)*8=32 by norm_num] at hh
  exact hh

end
end A239428.Asymmetric
