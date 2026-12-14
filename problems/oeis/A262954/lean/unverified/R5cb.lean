import R5ca
open OMA.S_oeis_a262954
namespace A262954
namespace LastPair
open Finset Sift SplitSieve Linear
open RedLog (pool mem_pool rate factors)
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M N U V s t L : ℕ} {S T d e : Finset ℕ}
variable {x y z u v : ℝ}
open Moments (seen)
open Rows5 (chain)
set_option exponentiation.threshold 4096

theorem clean_mono (hle : N ≤ X) (n H : ℕ) : clean n X H ⊆ clean n N H := by
  intro i hi
  obtain ⟨hi,he⟩ := clean_spec.mp hi
  exact clean_spec.mpr ⟨hi,fun p hp => he p (primes_mono hle hp)⟩

theorem removed (hi : i ∈ clean n N H) (he : i ∉ clean n X H) :
    1 ≤ uses n i (pool N X) := by
  rw [clean_spec] at hi he
  obtain ⟨p,hp,hd⟩ := not_forall₂.mp (show ¬∀ p ∈ primes X, ¬p ∣ Sift.residual n i from
    fun h => he ⟨hi.1,h⟩)
  obtain ⟨ha,hb,hc⟩ := mem_primes.mp hp
  have ht : N < p := lt_of_not_ge fun h => hd (hi.2 p (mem_primes.mpr ⟨ha,hb,h⟩))
  exact (show (1:ℝ) = seen n i p from (if_pos (not_not.mp hd)).symm).trans_le
    (single_le_sum (fun q _ => seen_nn n i q) (mem_pool.mpr ⟨ha,hb,hc,ht⟩))

theorem card_step (hle : N ≤ X) (n H : ℕ) :
    ((clean n N H).card:ℝ) ≤ (clean n X H).card + total n N H (pool N X) := by
  have hs := clean_mono hle n H
  have ht := sum_le_sum (s:=clean n N H \ clean n X H) fun i hi =>
    removed (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2
  have he := ht.trans (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => uses_nn ..))
  have hh : (((clean n N H \ clean n X H).card:ℝ)) + (clean n X H).card = (clean n N H).card :=
    by exact_mod_cast card_sdiff_add_card_eq_card hs
  rw [sum_const,nsmul_eq_mul,mul_one] at he
  exact hh.symm.le.trans ((add_le_add_left he _).trans_eq (add_comm ..))

def lastSet (n r : ℕ) := clean n (bridge r) (r^209)
def count (n r : ℕ) :=
  #{p ∈ RootMoment.poolHalf n (bridge r) | p ∣ chain n (lastSet n r)}

theorem count_eq (h : Located Y r n) :
    total n (bridge r) (r^209) (RootMoment.poolHalf n (bridge r)) = count n r := by
  rw [total_eq,count,← sum_boole]
  apply sum_congr rfl
  intro p hp
  obtain ⟨ha,hb,hc,hd⟩ := mem_pool.mp hp
  exact Rows5.count_hit (mem_primes.mpr ⟨ha,hb,hc⟩) h.fits ((four h).trans hd.le) (filter_subset ..)

end
end LastPair


end A262954
