import HitRates
namespace A270706.Selective
open Finset Real Filter A270706.Interval
set_option exponentiation.threshold 5000
noncomputable section
open scoped Classical

open Grid (distinct track block_top nonsquare limited)
def initial14 := (small 127).erase 7

lemma first14 : initial14.card = 14 ∧ 5001*100000^4 < ∏ p ∈ initial14, p := by decide +kernel

lemma exchange {s u : Finset ℕ} {r : ℕ} (hr : 1 ≤ r) (h : s.card ≤ u.card)
    (hs : ∀ p ∈ s, p ≤ r) (hu : ∀ p ∈ u, p ∉ s → r ≤ p) :
    ∏ p ∈ s, p ≤ ∏ p ∈ u, p := by
  have h1 : (s \ u).card ≤ (u \ s).card := by
    rw [card_sdiff,card_sdiff,inter_comm]
    omega
  have h2 : ∏ p ∈ s \ u, p ≤ ∏ p ∈ u \ s, p := by
    apply le_trans _ ((Nat.pow_le_pow_right hr h1).trans ?_)
    · rw [←prod_const]
      exact prod_le_prod' (fun p hp => hs p (Finset.mem_sdiff.mp hp).1)
    rw [←prod_const]
    exact prod_le_prod' fun p hp => hu p (Finset.mem_sdiff.mp hp).1 (Finset.mem_sdiff.mp hp).2
  have h3 : (∏ p ∈ s \ u, p) * ∏ p ∈ s ∩ u, p = ∏ p ∈ s, p := by
    rw [←prod_union (by exact disjoint_sdiff_self_left.mono_right inter_subset_right),sdiff_union_inter]
  rw [←h3,inter_comm]
  apply (Nat.mul_le_mul_right _ h2).trans
  rw [←prod_union (by exact disjoint_sdiff_self_left.mono_right inter_subset_right),sdiff_union_inter]

lemma small_case {m : ℕ} (hm : 0 < m) (hu : m ≤ 5001*100000^4)
    (hf : ∀ p ∈ distinct m, 7 < p) : (distinct m).card ≤ 13 := by
  by_contra! h
  apply first14.2.not_ge
  apply le_trans _ hu
  apply le_trans _ (Nat.le_of_dvd hm (dvd_trans
      (Finset.prod_dvd_prod_of_subset _ _ _ (show distinct m ⊆ m.primeFactors from filter_subset ..))
      (Nat.prod_primeFactors_dvd m)))
  apply exchange (by decide : 1 ≤ 127) (first14.1.le.trans h)
  · exact fun p hp => (small_spec.mp (mem_erase.mp hp).2).1
  intro p hp hn
  have h1 := hf p hp
  exact le_of_not_gt fun he => hn (mem_erase.mpr ⟨h1.ne',
    small_spec.mpr ⟨he.le,(mem_filter.mp hp).2,by omega⟩⟩)

lemma two_seven {H : ℕ} (h : 18 ≤ H) (n a : ℕ) : 2 ≤ (track n H 7 a).card := by
  have hv := sieve_estimate n (5*H) _ (small_admissible 7) 5 a (by decide) (Sift.share_coprime _)
  have h7 : (small 7).card = 1 := by rw [small_7];simp
  have hd : 3/7 ≤ density n (small 7) := by
    rw [small_7,density,prod_singleton,Nat.cast_ofNat]
    have h1 : ((rootsAt n 7).card:ℝ) ≤ 4 := by exact_mod_cast roots_bound (by decide : Nat.Prime 7) (by decide)
    linarith
  have h0 : (18:ℝ) ≤ H := by exact_mod_cast h
  rw [h7,pow_one,Nat.cast_mul,Nat.cast_ofNat,mul_div_cancel_left₀ _ (by norm_num)] at hv
  unfold track
  have hh : (2:ℝ) ≤ (survivors n (5*H) (small 7) 5 a).card := by
    nlinarith [(abs_le.mp hv).1]
  exact_mod_cast hh

end
end A270706.Selective
