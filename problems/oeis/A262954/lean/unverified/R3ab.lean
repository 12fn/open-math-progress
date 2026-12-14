import R3aa
open OMA.S_oeis_a262954
namespace A262954

namespace SplitSieve
open Finset DivSum Sift
open ArithmeticFunction
noncomputable section
variable {p N H n : ℕ} {d e : Finset ℕ}
variable {b k i : ℕ}

def sf (m : ℕ) : ℕ :=
  if h : 0 < m then (Nat.sq_mul_squarefree_of_pos h).choose else 1

theorem sf_spec {m : ℕ} (h : 0 < m) :
    ∃ k, k^2 * sf m = m ∧ Squarefree (sf m) := by
  rw [sf,dif_pos h]
  obtain ⟨k,_,_,he,hb⟩ := (Nat.sq_mul_squarefree_of_pos h).choose_spec
  exact ⟨k,he,hb⟩

theorem res_pos (n i : ℕ) : 0 < Sift.residual n i := by unfold Sift.residual; omega

theorem sf_dvd {m : ℕ} (h : 0 < m) : sf m ∣ m := by
  obtain ⟨k,he,_⟩ := sf_spec h
  exact dvd_trans (dvd_mul_left (sf m) (k^2)) (dvd_of_eq he)

def topSet (N b : ℕ) := {p ∈ b.primeFactors | N < p}
def sgnP (p : ℕ) : ℝ := if p%4=3 then -1 else 1
def properSum (S : Finset ℕ) :=
  ∑ d ∈ S.powerset with d ≠ ∅ ∧ d ≠ S, ∏ p ∈ d, sgnP p

def J (n N i : ℕ) := properSum (topSet N (sf (Sift.residual n i)))

theorem proper_eq {S : Finset ℕ} (hs : S ≠ ∅) :
    properSum S = (∏ p ∈ S, (1+sgnP p)) - 1 - ∏ p ∈ S, sgnP p := by
  let w (d : Finset ℕ) := ∏ p ∈ d, sgnP p
  have he : S.powerset.filter (fun d => d ≠ ∅ ∧ d ≠ S) =
      (S.powerset.erase ∅).erase S := by
    ext d
    simp only [mem_filter,mem_erase]
    tauto
  have h₁ : (∅ : Finset ℕ) ∈ S.powerset := mem_powerset.mpr (empty_subset _)
  have h₂ : S ∈ S.powerset.erase ∅ := mem_erase.mpr ⟨hs,mem_powerset.mpr (Subset.refl _)⟩
  rw [properSum,he,prod_one_add]
  have ht : w ∅ = 1 := by simp [w]
  change (∑ d ∈ (S.powerset.erase ∅).erase S, w d) = (∑ d ∈ S.powerset, w d) - 1 - w S
  linarith only [sum_erase_add _ w h₁,sum_erase_add _ w h₂,ht]


theorem proper_lower (S : Finset ℕ) : -2 ≤ properSum S := by
  by_cases h : S=∅
  · have he : S.powerset.filter (fun d => d ≠ ∅ ∧ d ≠ S) = ∅ := by
      ext d
      simp [h]
    rw [properSum,he,sum_empty]
    norm_num
  have h₁ : 0 ≤ ∏ p ∈ S, (1+sgnP p) := by
    apply prod_nonneg
    intro p _
    unfold sgnP; split <;> norm_num
  have h₂ : |∏ p ∈ S, sgnP p| = 1 := by
    rw [abs_prod]
    simp only [show ∀ p, |sgnP p| = 1 by intro p; unfold sgnP; split <;> norm_num,prod_const_one]
  rw [proper_eq h]
  linarith only [h₁,(le_abs_self _).trans h₂.le]

theorem proper_abs (S : Finset ℕ) : |properSum S| ≤ 2^S.card := by
  apply le_trans (abs_sum_le_sum_abs ..)
  simp only [abs_prod,show ∀ p, |sgnP p| = 1 by intro p; unfold sgnP; split <;> norm_num,
    prod_const_one,sum_const,nsmul_eq_mul,mul_one]
  have ht := card_le_card (filter_subset (fun d => d ≠ ∅ ∧ d ≠ S) S.powerset)
  rw [card_powerset] at ht
  exact_mod_cast ht

theorem J_of_miss (hn : (2*H)^4 ≤ n) (hi : i ∈ live n N H)
    (hf : ¬∃ y, P n (point n i) y) : J n N i = -2 := by
  let m := Sift.residual n i
  let S := topSet N (sf m)
  have hp : 0 < m := res_pos n i
  obtain ⟨k,he,hb⟩ := sf_spec hp
  have hi' := (live_spec.mp hi).1
  have hne := reds_nonempty hn hi' he hb hf
  have h₁ : (S.filter fun p => p%4=3) = reds (sf m) := by
    ext p
    constructor
    · intro h
      obtain ⟨ht,hm⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨(mem_filter.mp ht).1,hm⟩
    · intro h
      obtain ⟨ht,hm⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨ht,(red_hit hn hi (sf_dvd hp) h).1⟩,hm⟩
  obtain ⟨p,hp⟩ := hne
  rw [← h₁] at hp
  obtain ⟨ha,hm⟩ := mem_filter.mp hp
  have hh : ∏ q ∈ S, sgnP q = 1 := by
    unfold sgnP
    rw [← prod_filter,h₁,prod_const]
    exact (Nat.even_iff.mpr (reds_even hb (squarefree_residue he).2)).neg_one_pow
  have ht : ∏ q ∈ S, (1+sgnP q) = 0 := prod_eq_zero ha (by simp [sgnP,hm])
  change properSum S = -2
  rw [proper_eq (nonempty_iff_ne_empty.mp ⟨p,ha⟩),hh,ht]
  norm_num


theorem top_card (hN : 1 < N) (hb : 0 < b) (hh : b ≤ N^k) :
    (topSet N b).card ≤ k := by
  have ht : N^(topSet N b).card ≤ ∏ p ∈ topSet N b, p := by
    rw [← prod_const]
    exact prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp => (mem_filter.mp hp).2.le
  have hu : (∏ p ∈ topSet N b, p) ≤ b :=
    Nat.le_of_dvd hb (dvd_trans (prod_dvd_prod_of_subset _ _ (fun p => p)
      (show topSet N b ⊆ b.primeFactors from filter_subset ..)) (Nat.prod_primeFactors_dvd b))
  by_contra! hs
  exact (Nat.pow_lt_pow_right hN hs).not_ge (ht.trans (hu.trans hh))

theorem J_bound (hN : 1 < N) (hh : 8*n+1 ≤ N^k) (hk : 2^k ≤ N) (i : ℕ) :
    -2 ≤ J n N i ∧ J n N i ≤ N := by
  refine ⟨proper_lower _,(le_abs_self _).trans ((proper_abs _).trans ?_)⟩
  have hp := res_pos n i
  have hd := sf_dvd hp
  have he : sf (Sift.residual n i) ≤ N ^ k := by
    apply le_trans (Nat.le_of_dvd hp hd)
    unfold Sift.residual
    omega
  exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2)
    (top_card hN (Nat.pos_of_dvd_of_pos hd hp) he)).trans hk

end
end SplitSieve

end A262954
