import R4by
open OMA.S_oeis_a262954
namespace A262954
namespace Moments
open Finset Sift
open SplitSieve hiding scale
open Straight hiding pool scale
open RedLog (pool mem_pool pool_sub scale factors rate negRate mu)
open A262954.Uniform (roots roots_ok)
open scoped Classical
noncomputable section
variable {n i p q j k K J r H M X Y b W N : ℕ} {S T d e : Finset ℕ} {t u : ℝ}
variable {c : ℕ × ℕ} {F G : ℕ → ℕ} {a : Input} {U : ℕ → ℕ}
variable {A B : Finset ℕ}
variable {l v : ℕ}

theorem opposite (hp : p ∈ ground n) (hc : ¬p ∣ 8*n+1)
    {x : ℕ} (hx : x ∈ blocked n p) :
    0 < x ∧ x < p ∧ x ≠ p-x ∧ blocked n p = {x,p-x} := by
  obtain ⟨ha,hb,_,_⟩ := mem_pool.mp hp
  obtain ⟨ht,he⟩ := mem_filter.mp hx
  have hl := mem_range.mp ht
  have h₀ : 0 < x := by
    by_contra! h
    have hv := he.symm
    rw [Nat.eq_zero_of_le_zero h] at hv
    norm_num at hv
    exact hc (Nat.modEq_zero_iff_dvd.mp hv)
  have hq : x ≠ p-x := by omega
  have hu : p-x ∈ blocked n p := by
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),Nat.ModEq.trans ?_ he⟩
    rw [← ZMod.natCast_eq_natCast_iff]
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_sub hl.le,ZMod.natCast_self,zero_sub,
      Even.neg_pow (by decide : Even 4),Nat.cast_mul,Nat.cast_pow]
  have hs : ({x,p-x} : Finset ℕ) ⊆ blocked n p := by simp [insert_subset_iff,hx,hu]
  exact ⟨h₀,hl,hq,(eq_of_subset_of_card_le hs ((bad_roots ha hb n).trans
    (by simp [hq]))).symm⟩

theorem no_roots (hn : (12*H)^4 ≤ n) (hr : r < 3+3*H) (hp : p ∈ ground n)
    (hz : blocked n p = ∅) (D : ℕ) : primeError n H r D p = 0 := by
  apply sum_eq_zero
  intro i hi
  have hh : ¬p ∣ Sift.residual n (r+3*i) := by
    rw [← block_iff (mem_pool.mp hp).1.pos (phase_spec (Explicit.fits hn)
      (by have := mem_range.mp hi; omega : r+3*i < 6*H)).1,hz]
    simp
  simp [rate,hz,hh]

end
end Moments


end A262954
