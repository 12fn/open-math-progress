import Seventeen
namespace A270706.Interval
open Finset Real Filter
set_option exponentiation.threshold 5000
noncomputable section
open scoped Classical

open Grid
lemma trim_strong {n H b B a i : ℕ} (h : Grid.block n H b) (ha : nonsquare n a)
    (hi : i ∈ track n H B a)
    (hc : 100000 ≤ H → B = bound H ∧ mark n H i < 12) :
    (distinct (shift n (i+1)).toNat).card ≤ 17 := by
  obtain ⟨hx,hr,hb⟩ := mem_survivors.mp hi
  let m := (shift n (i+1)).toNat
  have hm := positive_window h.2.1 hx
  have he : shift n (i+1) = m := by unfold m;omega
  have hm' : 0 < m := by omega
  have h5 : ¬5 ∣ m := by
    intro hd
    apply (ha i hr).1
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd,he]
    exact_mod_cast hd
  have hu : m ≤ 8*n+1 := by
    have hh : 0 ≤ 4*((i:ℤ)+1)^3*(i+1+1) := by positivity
    unfold shift at he
    omega
  by_cases ht : 100000 ≤ H
  · obtain ⟨rfl,hmark⟩ := hc ht
    have hl := (Real.log_le_log (by positivity : (0:ℝ) < m)
      (Nat.cast_le (α := ℝ) |>.mpr hu)).trans (top_L ht h)
    have hf (p : ℕ) (hp : p ∈ distinct m) : 5 < p ∧ bound H < p := by
      obtain ⟨hd,hpi⟩ := mem_filter.mp hp
      have hd' := (Nat.mem_primeFactors.mp hd).2.1
      have hp5 : 5 < p := by
        have hne : p ≠ 5 := by rintro rfl;contradiction
        have := hpi.2
        omega
      exact ⟨hp5,lt_of_not_ge fun hpb => hb p (small_spec.mpr ⟨hpb,hpi,hp5⟩)
        (by rw [he];exact_mod_cast hd')⟩
    have hw := bound_weight ht hm' hl he hf
    have hs : (distinct m).card < 18 := by exact_mod_cast (by linarith : ((distinct m).card:ℝ) < 18)
    exact Nat.le_of_lt_succ hs
  exact smaller hm' (hu.trans ((block_top h).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)))) h5

def candidates (n : ℕ) (i : ℕ) := limited n 0 i ∧
    (distinct (shift n (i+1)).toNat).card ≤ 17 ∧
    Even (offending (shift n (i+1)).toNat).card ∧
    (offending (shift n (i+1)).toNat).card ≤ 16

theorem uniform {n : ℕ} (hn : 67108864 ≤ n) :
    ∃ H b, Grid.block n H b ∧ ∃ S : Finset ℕ, 2 ≤ S.card ∧
    ∀ i ∈ S, i < 5*H ∧ candidates n i := by
  obtain ⟨H,b,h⟩ := block_exists hn
  obtain ⟨a,ha⟩ := choose_progression n
  have aux : ∃ B, ∃ S : Finset ℕ, 2 ≤ S.card ∧ ∀ i ∈ S,
      i ∈ track n H B a ∧ (100000 ≤ H → B = bound H ∧ mark n H i < 12) := by
    by_cases hl : 100000 ≤ H
    · exact ⟨_,_,many hl n a,fun _ hi => ⟨(mem_filter.mp hi).1,fun _ => ⟨rfl,(mem_filter.mp hi).2⟩⟩⟩
    · exact ⟨0,track n H 0 a,by rw [track_empty (by decide)];exact le_trans (by decide) h.1,
        fun _ hi => ⟨hi,fun he => (hl he).elim⟩⟩
  obtain ⟨B,S,hS,hs⟩ := aux
  refine ⟨H,b,h,S,hS,fun i hi => ?_⟩
  obtain ⟨hm,hc⟩ := hs i hi
  obtain ⟨hx,hr,hb⟩ := mem_survivors.mp hm
  obtain ⟨hz,hu⟩ := ha i hr
  have he := positive_window h.2.1 hx
  have h0 : Avoids n (small 0) i := fun p hp => hb p (small_mono (Nat.zero_le B) hp)
  have hl := trim_strong h ha hm hc
  have hodd := odd_even (m:=(shift n (i+1)).toNat) (by have := shift_mod n (i+1);omega)
  refine ⟨hx,⟨he,h0,fun hd => hz ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr hd),?_,
    hl.trans (by decide),pair_or_rep he h0 hz hu⟩,hl,hodd,?_⟩
  · rintro ⟨u,he⟩
    exact hu u (by rw [he];push_cast;rfl)
  · have hi' : (offending (shift n (i+1)).toNat).card ≤ 17 :=
      (card_le_card (filter_subset ..)).trans hl
    obtain ⟨k,hk⟩ := hodd
    omega

theorem obstruction {n : ℕ} (hn : 67108864 ≤ n) (hf : ¬DoubleRep n) :
    ∃ i : ℕ, candidates n i ∧ (offending (shift n (i+1)).toNat).card ∈ Icc 2 16 := by
  obtain ⟨H,b,h,S,hS,hs⟩ := uniform hn
  have hex : ∃ i ∈ S, (offending (shift n (i+1)).toNat).card ≠ 0 := by
    by_contra! he
    obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp hS
    obtain ⟨u,hu,eu⟩ := clean_rep (hs i hi).2.1 (he i hi)
    obtain ⟨v,hv,ev⟩ := clean_rep (hs j hj).2.1 (he j hj)
    exact hf ⟨u,v,hu,hv,by intro e;rw [e,ev] at eu;omega⟩
  obtain ⟨i,hi,hz⟩ := hex
  have h1 := (hs i hi).2
  refine ⟨i,h1,mem_Icc.mpr ⟨?_,h1.2.2.2⟩⟩
  obtain ⟨k,hk⟩ := h1.2.2.1
  omega
#print axioms obstruction

end
end A270706.Interval
