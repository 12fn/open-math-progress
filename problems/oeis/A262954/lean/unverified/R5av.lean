import R5au
open OMA.S_oeis_a262954
namespace A262954
namespace Formula
open Finset Sift SplitSieve Linear
open RedLog (pool mem_pool rate)
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M N U V : ℕ} {S T d : Finset ℕ}
variable {x y z u v t c W A η : ℝ} {h : Bool} {f : ℕ → ℝ}
variable {F : Pattern} {r₁ r₂ E₁ E₂ : ℝ}
open Linear (level)
variable {J : ℕ} {L : LocalWeights}
open Progressions (Plan Can Test reach initial factor quota prediction)

open Progressions (volume_hit volume_compare volume_same rate_le reach_div)
open Moments (seen signed rate_pos)
open Straight (w)
variable {C E : Finset (Finset ℕ)} {b₀ b₁ : ℕ → ℝ}
open Progressions (line compound load load_nn prediction_nn)

theorem fromCan (hc : Can h Y N W) :
    Has h N (reach Y W) (allowance h (coeff Y) N W) :=
  weighted hc.pos hc.large hc.ge h W hc.fits

theorem fromPlan (hc : Plan h Y J N W) :
    Admits h N (reach Y W) (compound h Y J N W) := by
  change Admits h N (reach Y W) (fun n => compound h Y J N W n)
  have hle := hc.later
  induction N, hle using Nat.le_induction with
  | base =>
    simp only [compound,Uniform.pool_sdiff,sdiff_self,show (⊥ : Finset ℕ) = ∅ from rfl,sum_empty,add_zero]
    exact fromCan hc.toCan
  | succ N hn ih =>
    have hc' : Plan h Y J N W :=
      ⟨hc.toCan,hn,fun p hp => hc.all p (Linear.pool_sub (Nat.le_succ _) hp)⟩
    have ht := ih hc'
    by_cases hp : N+1 ∈ primes (N+1)
    · have hq : N+1 ∈ pool J (N+1) := by
        obtain ⟨h₁,h₂,h₃⟩ := mem_primes.mp hp
        exact mem_pool.mpr ⟨h₁,h₂,h₃,by omega⟩
      have hs : pool J (N+1) = insert (N+1) (pool J N) := by
        ext p
        simp only [mem_insert,mem_pool]
        have := mem_pool.mp hq
        grind
      have he : N+1 ∉ pool J N := fun h => (Nat.lt_succ_self _).not_ge (mem_pool.mp h).2.2.1
      simp only [compound,hs,sum_insert he,add_comm (line _ _ _ _ _),← add_assoc]
      have hu := hc.all _ hq
      rw [Nat.add_sub_cancel] at hu
      unfold line
      rw [Nat.add_sub_cancel]

      have hv := fromCan hu
      rw [reach_div (Nat.succ_pos _)] at hv
      exact ht.join hp hv
    have hs : pool J (N+1) = pool J N := by rw [Uniform.pool_sdiff,Uniform.pool_sdiff,primes_none hp]
    simp only [compound,hs]
    exact ht.skip hp


theorem seen_top (n i p : ℕ) : seen n i p ≤ 1 := by unfold seen; split <;> norm_num

theorem Fence.keep_le (hc : Fence true N A b₀ C) (n i : ℕ) :
    keep N (seen n i) ≤ poly C (seen n i) := by
  have ht := hc.onCube _ (seen_nn n i) (seen_top n i)
  exact sub_nonpos.mp ht

theorem Fence.poly_nn (hc : Fence true N A b₀ C) (n i : ℕ) : 0 ≤ poly C (seen n i) :=
  (prod_nonneg (f:=fun p => 1-seen n i p) (s:=primes N) fun _ _ =>
    sub_nonneg.mpr (seen_top ..)).trans (hc.keep_le ..)

theorem keep_clean (hi : i ∈ clean n N H) : keep N (seen n i) = 1 :=
  prod_eq_one fun p hp => by simp only [seen,if_neg ((clean_spec.mp hi).2 p hp),sub_zero]

theorem Fence.total (hc : Fence true N A b₀ C) (he : ∀ i, 0 ≤ f i) (n H : ℕ) :
    ∑ i ∈ clean n N H, f i ≤ ∑ i ∈ range H, poly C (seen n i)*f i := by
  have hs : clean n N H ⊆ range H := filter_subset ..
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs
    (fun i _ _ => mul_nonneg (hc.poly_nn n i) (he i)))
  apply sum_le_sum
  intro i hi
  exact le_mul_of_one_le_left (he i) ((keep_clean hi).symm.le.trans (hc.keep_le n i))

def Chosen (Y J N : ℕ) (W : ℝ) (C : Finset (Finset ℕ)) :=
  Fence true N (reach Y W) (compound true Y J N W) C

theorem poly_true (hc : Chosen Y J N W C) (g₀ : Test n H Y J N V X W) :
    poly C (rate n) ≤ 1.041 * volume n N := by
  have he : poly C (rate n) - volume n N ≤
      compound true Y J N W n * (volume n N * B N) := hc.onRate n
  have hl := mul_le_mul_of_nonneg_right g₀.right (volume_pos n N).le
  rw [factor] at hl
  linarith only [he,hl]

end
end Formula


end A262954
