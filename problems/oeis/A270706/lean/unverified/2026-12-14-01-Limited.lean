import Strata
import Edge
namespace A270706.Grid
open Finset Real Filter
open Sift (hi lo tax)
noncomputable section
set_option exponentiation.threshold 5000

open scoped Classical
def shortlist (n H B a : ℕ) :=
  (track n H B a).filter (fun i => cost n B H i ≤ 55)

lemma plentiful {n H B : ℕ} (h : block n H B) (hl : 100000 ≤ H) (a : ℕ) :
    2 ≤ (shortlist n H B a).card := by
  have hs := h.2.2.2.1
  have hc : 512 ≤ (track n H B a).card := by
    rcases lt_or_ge B 7 with hb|hb
    · rw [track_empty hb];omega
    · exact track_full hb ((Nat.pow_le_pow_right (by omega : 0<B) (by decide : 125≤288)).trans hs) n a
  let T := track n H B a
  let U := T.filter fun i => ¬ cost n B H i ≤ 55
  have h1 : ((U.card:ℝ)*56) ≤ 6656/125 * measure n H B := by
    apply le_trans _ (cost_sum hl hs n a)
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (show U ⊆ T from filter_subset ..)
      (f:=fun i => (cost n B H i:ℝ)) (fun _ _ _ => by positivity))
    rw [←nsmul_eq_mul,←sum_const]
    exact sum_le_sum fun i hi => by exact_mod_cast (show 56 ≤ cost n B H i from
      lt_of_not_ge (mem_filter.mp hi).2)
  have h2 : (shortlist n H B a).card + U.card = T.card := card_filter_add_card_filter_not ..
  have h3 : ((shortlist n H B a).card:ℝ)+U.card = T.card := by exact_mod_cast h2
  have h4 : (512:ℝ) ≤ T.card := by exact_mod_cast hc
  have h5 : 24/25 * measure n H B ≤ T.card := (bulk_direct hl hs n a).1
  exact_mod_cast (by linarith : (2:ℝ) ≤ (shortlist n H B a).card)

lemma trim {n H B i a : ℕ} (h : block n H B) (ha : nonsquare n a)
    (hi : i ∈ track n H B a) (hc : 100000 ≤ H → cost n B H i ≤ 55) :
    (distinct (shift n (i+1)).toNat).card ≤ 64 := by
  obtain ⟨hx,hr,hb⟩ := mem_survivors.mp hi
  let m := (shift n (i+1)).toNat
  have hm := positive_window h.2.1 hx
  have he : shift n (i+1) = m := by unfold m;omega
  have hm' : 0 < m := by omega
  have hx' : m ≤ 8*n+1 := by
    have hh : 0 ≤ 4*((i:ℤ)+1)^3*(i+1+1) := by positivity
    unfold shift at he
    omega
  have key (p : ℕ) (hp : p ∈ distinct m) :
      p ∉ small B ∧ (p:ℤ) ∣ shift n (i+1) ∧ Inert p ∧ 5 < p := by
    obtain ⟨hp,hpi⟩ := mem_filter.mp hp
    have hd : (p:ℤ) ∣ shift n (i+1) := by rw [he];exact_mod_cast (Nat.mem_primeFactors.mp hp).2.1
    have h5 : p ≠ 5 := by
      intro e;rw [e] at hd;exact (ha i hr).1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr hd)
    exact ⟨fun h => hb p h hd,hd,hpi,by have := hpi.2;omega⟩
  change (distinct m).card ≤ 64
  by_cases hl : 100000 ≤ H
  · have h1 := distinct_large hm' (hx'.trans_lt (edge_high h hl))
    have h2 : ((distinct m).filter fun p => ¬edge B H < p).card ≤ cost n B H i := by
      apply card_le_card
      intro p hp
      obtain ⟨hp,hl⟩ := mem_filter.mp hp
      obtain ⟨hp1,hd,hpi,h5⟩ := key p hp
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨small_spec.mpr ⟨by omega,hpi,h5⟩,hp1⟩,hd⟩
    have h3 := card_filter_add_card_filter_not (s:=distinct m) (fun p => edge B H < p)
    have := hc hl
    omega
  · have hu := (block_top h).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (show H+1 ≤ 100000 by omega) 4))
    have h1 := distinct_large (J:=5) (k:=65) hm'
      (lt_of_le_of_lt (hx'.trans hu) (by decide))
    rw [filter_true_of_mem (fun p hp => (key p hp).2.2.2)] at h1
    exact Nat.le_of_lt_succ h1


open OMA.S_oeis_a270706
def limited (n B i : ℕ) :=
    1 < shift n (i+1) ∧ Avoids n (small B) i ∧ ¬(5:ℤ) ∣ shift n (i+1) ∧
    (¬ ∃ u : ℤ,shift n (i+1) = u^2) ∧
    (distinct (shift n (i+1)).toNat).card ≤ 64 ∧
    (PairAt n B i ∨ ∃ v,Represents n v ∧ v.1 = i+1)

theorem uniform_distinct {n : ℕ} (hn : 67108864 ≤ n) :
    ∃ H B, block n H B ∧ ∃ S : Finset ℕ, 2 ≤ S.card ∧
    ∀ i ∈ S, i < 5*H ∧ limited n B i := by
  obtain ⟨H,B,h⟩ := block_exists hn
  obtain ⟨a,ha⟩ := choose_progression n
  have aux : ∃ S : Finset ℕ, 2 ≤ S.card ∧ ∀ i ∈ S,
      i ∈ track n H B a ∧ (100000 ≤ H → cost n B H i ≤ 55) := by
    by_cases hl : 100000 ≤ H
    · exact ⟨_,plentiful h hl a,fun _ hi => ⟨(mem_filter.mp hi).1,fun _ => (mem_filter.mp hi).2⟩⟩
    · have hb : B < 7 := by
        by_contra! hb
        have hh := (Nat.pow_le_pow_left hb 288).trans h.2.2.2.1
        exact hl (le_trans (by decide) hh)
      exact ⟨track n H B a,by rw [track_empty hb];exact le_trans (by decide) h.1,
        fun _ hi => ⟨hi,fun he => (hl he).elim⟩⟩
  obtain ⟨S,hS,hs⟩ := aux
  refine ⟨H,B,h,S,hS,fun i hi => ?_⟩
  obtain ⟨hm,hc⟩ := hs i hi
  obtain ⟨hx,hr,hb⟩ := mem_survivors.mp hm
  obtain ⟨hz,hu⟩ := ha i hr
  have he := positive_window h.2.1 hx
  refine ⟨hx,he,hb,fun hd => hz ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr hd),?_,
    trim h ha hm hc,pair_or_rep he hb hz hu⟩
  rintro ⟨u,he⟩
  exact hu u (by rw [he];push_cast;rfl)

#print axioms uniform_distinct

end
end A270706.Grid
