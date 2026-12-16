import Pairs
namespace A270706.Level
open Finset Real Filter Moment
set_option exponentiation.threshold 5000
noncomputable section
open scoped Classical

lemma schedule {L : ℕ} (hL : 0 < L) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ t ≥ k, t^L < n ∧ 8*n+1 ≤ t^(L+1) := by
  let b := k+9*2^L
  filter_upwards [eventually_gt_atTop (b^L)] with n hn
  have hex : ∃ u, n ≤ u^L := ⟨n,Nat.le_self_pow hL.ne' n⟩
  let t := Nat.find hex - 1
  have hh := Nat.find_spec hex
  have hb : b < Nat.find hex := lt_of_not_ge fun he => hn.not_ge (hh.trans (Nat.pow_le_pow_left he _))
  have ht : b ≤ t := by unfold t;omega
  have h1 : 9*2^L ≤ t := by unfold b at ht;omega
  have ht0 : 0 < t := by have := pow_pos (by decide : 0 < 2) L;omega
  have hl : t^L < n := lt_of_not_ge (Nat.find_min hex (by unfold t;omega : t < Nat.find hex))
  have hu : n ≤ (2*t)^L := hh.trans (Nat.pow_le_pow_left (by unfold t;omega) _)
  refine ⟨t,by unfold b at ht;omega,hl,?_⟩
  rw [mul_pow] at hu
  rw [pow_succ']
  apply le_trans _ (Nat.mul_le_mul_right _ h1)
  rw [mul_assoc]
  omega

lemma cap {L N : ℕ} (hL : 0 < L) (hN : 0 < N) :
    ∃ u : ℕ, 0 < u ∧ u^L ≤ N ∧ ∀ t : ℕ, t^L ≤ N → t ≤ u := by
  let s := (range (N+1)).filter (fun t => t^L ≤ N)
  have hm : ∀ t : ℕ, t^L ≤ N → t ∈ s := by
    intro t ht
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_self_pow hL.ne' t).trans ht)),ht⟩
  have h := hm 1 (by simpa)
  have hn : s.Nonempty := ⟨_,h⟩
  exact ⟨s.max' hn,le_max' _ _ h,(mem_filter.mp (s.max'_mem hn)).2,
    fun t ht => le_max' _ _ (hm t ht)⟩

lemma count_removed {H : ℕ} (hH : 10000000 ≤ H) : ∃ K : ℕ, ∀ N : ℕ, 0 < N →
    ∀ E : Finset ℕ, (∀ n ∈ E, n ≤ N) → (∀ n ∈ E, ¬Abundant n) → E.card^8 ≤ K*N^5 := by
  have hL : 0 < 400000*H := by omega
  obtain ⟨k,hk⟩ := eventually_atTop.mp ((eventually_gt_atTop 1).and (removal hH))
  obtain ⟨b,hb⟩ := eventually_atTop.mp (schedule hL k)
  refine ⟨(b+6)^8,?_⟩
  intro N hN E hE he
  obtain ⟨u,hu,hu',hum⟩ := cap hL hN
  have hs : E ⊆ range b ∪ (Icc k u).biUnion (fun t => removed t H) := by
    intro n hn
    rw [mem_union,mem_range,mem_biUnion]
    by_cases hl : n < b
    · exact .inl hl
    obtain ⟨t,ht,ht',h1⟩ := hb n (le_of_not_gt hl)
    exact .inr ⟨t,mem_Icc.mpr ⟨ht,hum t (ht'.le.trans (hE n hn))⟩,
      Classical.byContradiction (fun h => he n hn (outside_removed hH (hk t ht).1 ht' h1 h))⟩
  have hg : ((Icc k u).biUnion (fun t => removed t H)).card ≤ (2*u)*(3*u^(249800*H+2)) := by
    apply card_biUnion_le.trans
    apply (sum_le_card_nsmul _ _ (3*u^(249800*H+2)) ?_).trans
    · rw [smul_eq_mul,Nat.card_Icc]
      exact Nat.mul_le_mul_right _ (by omega)
    · intro t ht
      obtain ⟨h1,h2⟩ := mem_Icc.mp ht
      exact (hk t h1).2.trans (by gcongr)
  have hc : E.card ≤ (b+6)*u^(249800*H+3) := by
    apply (card_le_card hs).trans
    apply (card_union_le ..).trans
    rw [card_range]
    apply (Nat.add_le_add (Nat.le_mul_of_pos_right b (pow_pos hu (249800*H+3))) hg).trans
    rw [pow_succ u (249800*H+2)]
    exact le_of_eq (by ring)
  apply (Nat.pow_le_pow_left hc 8).trans
  rw [mul_pow,←pow_mul]
  apply Nat.mul_le_mul_left
  apply le_trans _ (Nat.pow_le_pow_left hu' 5)
  rw [←pow_mul]
  exact Nat.pow_le_pow_right hu (by omega)

theorem two_rare : ∃ K : ℕ, ∀ N : ℕ, 0 < N → ∀ E : Finset ℕ,
    (∀ n ∈ E, n ≤ N) → (∀ n ∈ E, ¬Abundant n) → E.card^8 ≤ K*N^5 :=
  count_removed (H := 10000000) le_rfl

#print axioms two_rare

end
end A270706.Level
