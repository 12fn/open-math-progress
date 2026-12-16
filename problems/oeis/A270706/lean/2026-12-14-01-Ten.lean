import Initial12
namespace A270706.Refine
open Finset Real Filter A270706.Interval A270706.Selective
open Grid (limited offending clean_rep track nonsquare block_exists distinct odd_even small_mono)
noncomputable section
open scoped Classical
lemma bound_weight {m n H B i : ℕ} (ht : 10000 ≤ H) (hm : 0 < m)
    (hu : log m ≤ 6*L H) (he : shift n (i+1) = m)
    (hf : ∀ p ∈ distinct m, 5 < p ∧ B < p) :
    ((distinct m).card:ℝ) ≤ 6 + Selective.mark n H B i := by
  have hL := L8 ht
  have hl : 0 < L H := by linarith
  let f := fun p : ℕ => if (p:ℤ) ∣ shift n (i+1) then price (L H) p else 0
  have h1 : ((distinct m).card:ℝ) ≤
      ∑ p ∈ distinct m, (log p / L H + if p ∈ Selective.band H B then f p else 0) := by
    rw [←mul_one ((distinct m).card:ℝ),←nsmul_eq_mul,←sum_const]
    apply sum_le_sum
    intro p hp
    obtain ⟨h5,hb⟩ := hf p hp
    obtain ⟨h1,hpi⟩ := mem_filter.mp hp
    have hdiv : (p:ℤ) ∣ shift n (i+1) := by
      rw [he]; exact_mod_cast (Nat.mem_primeFactors.mp h1).2.1
    by_cases hc : (p:ℝ) ≤ exp (L H)
    · rw [if_pos (band_spec.mpr ⟨hpi,hb,h5,hc⟩),show f p = price (L H) p by exact if_pos hdiv,
        price]
      linarith
    have hh : L H < log p := (Real.lt_log_iff_exp_lt (by positivity)).mpr (lt_of_not_ge hc)
    rw [if_neg (fun h => hc (band_spec.mp h).2.2.2),add_zero,le_div_iff₀ hl]
    linarith
  rw [sum_add_distrib,←sum_div,←sum_filter] at h1
  apply h1.trans
  apply add_le_add
  · rw [div_le_iff₀ hl]
    apply le_trans _ hu
    rw [←Real.log_prod (fun p hp => by
      have h := Nat.pos_of_mem_primeFactors (mem_filter.mp hp).1
      positivity)]
    rw [←Nat.cast_prod]
    have hsub : distinct m ⊆ m.primeFactors := filter_subset ..
    have hpos : 0 < ∏ p ∈ distinct m, p := prod_pos fun p hp => (mem_filter.mp hp).2.1.pos
    exact Real.log_le_log (by positivity) (by exact_mod_cast (Nat.le_of_dvd hm (dvd_trans
      (Finset.prod_dvd_prod_of_subset _ _ _ hsub) (Nat.prod_primeFactors_dvd m))))
  · exact sum_le_sum_of_subset_of_nonneg (fun _ hp => (mem_filter.mp hp).2)
      (fun p hp _ => ite_nonneg (price_pos hp) le_rfl)

lemma trim_strong {n H b B a i : ℕ} (h : Grid.block n H b) (ha : nonsquare n a)
    (hi : i ∈ track n H B a)
    (hc : (10000 ≤ H → Selective.mark n H B i < 6) ∧ (H < 10000 → B = 7)) :
    (distinct (shift n (i+1)).toNat).card ≤ 11 := by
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
  by_cases ht : 10000 ≤ H
  · have hmark := hc.1 ht
    have hl := (Real.log_le_log (by positivity : (0:ℝ) < m)
      (Nat.cast_le (α := ℝ) |>.mpr hu)).trans (Refine.top_L ht h)
    have hf (p : ℕ) (hp : p ∈ distinct m) : 5 < p ∧ B < p := by
      obtain ⟨hd,hpi⟩ := mem_filter.mp hp
      have hd' := (Nat.mem_primeFactors.mp hd).2.1
      have hp5 : 5 < p := by
        have hne : p ≠ 5 := by rintro rfl;contradiction
        have := hpi.2
        omega
      exact ⟨hp5,lt_of_not_ge fun hpb => hb p (small_spec.mpr ⟨hpb,hpi,hp5⟩)
        (by rw [he];exact_mod_cast hd')⟩
    have hw := Refine.bound_weight ht hm' hl he hf
    have hs : (distinct m).card < 12 := by exact_mod_cast (by linarith : ((distinct m).card:ℝ) < 12)
    exact Nat.le_of_lt_succ hs
  apply Refine.small_case hm' (hu.trans ((Grid.block_top h).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))))
  intro p hp
  obtain ⟨hd,hpi⟩ := mem_filter.mp hp
  have hd' := (Nat.mem_primeFactors.mp hd).2.1
  have hp5 : 5 < p := by
    have hne : p ≠ 5 := by rintro rfl;contradiction
    have := hpi.2
    omega
  rw [hc.2 (by omega)] at hb
  exact lt_of_not_ge fun hpb => hb p (small_spec.mpr ⟨hpb,hpi,hp5⟩)
    (by rw [he];exact_mod_cast hd')

def candidates (n : ℕ) (i : ℕ) := limited n 0 i ∧
    (distinct (shift n (i+1)).toNat).card ≤ 11 ∧
    Even (offending (shift n (i+1)).toNat).card ∧
    (offending (shift n (i+1)).toNat).card ≤ 10

theorem uniform {n : ℕ} (hn : 67108864 ≤ n) :
    ∃ H b, Grid.block n H b ∧ ∃ S : Finset ℕ, 2 ≤ S.card ∧
    ∀ i ∈ S, i < 5*H ∧ Refine.candidates n i := by
  obtain ⟨H,b,h⟩ := block_exists hn
  obtain ⟨a,ha⟩ := choose_progression n
  have aux : ∃ B, ∃ S : Finset ℕ, 2 ≤ S.card ∧ ∀ i ∈ S,
      i ∈ track n H B a ∧ ((10000 ≤ H → Selective.mark n H B i < 6) ∧ (H < 10000 → B = 7)) := by
    by_cases hl : 10000 ≤ H
    · obtain ⟨B,hB⟩ := good_exists H
      exact ⟨B,_,Refine.many hl hB n a,fun _ hi =>
        ⟨(mem_filter.mp hi).1,fun _ => (mem_filter.mp hi).2,fun hh => (hh.not_ge hl).elim⟩⟩
    · exact ⟨7,_,two_seven h.1 n a,fun _ hi => ⟨hi,fun he => (hl he).elim,fun _ => rfl⟩⟩
  obtain ⟨B,S,hS,hs⟩ := aux
  refine ⟨H,b,h,S,hS,fun i hi => ?_⟩
  obtain ⟨hm,hc⟩ := hs i hi
  obtain ⟨hx,hr,hb⟩ := mem_survivors.mp hm
  obtain ⟨hz,hu⟩ := ha i hr
  have he := positive_window h.2.1 hx
  have h0 : Avoids n (small 0) i := fun p hp => hb p (small_mono (Nat.zero_le B) hp)
  have hl := Refine.trim_strong h ha hm hc
  have hodd := odd_even (m:=(shift n (i+1)).toNat) (by have := shift_mod n (i+1);omega)
  refine ⟨hx,⟨he,h0,fun hd => hz ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr hd),?_,
    hl.trans (by decide),pair_or_rep he h0 hz hu⟩,hl,hodd,?_⟩
  · rintro ⟨u,he⟩
    exact hu u (by rw [he];push_cast;rfl)
  · have hi' : (offending (shift n (i+1)).toNat).card ≤ 11 :=
      (card_le_card (filter_subset ..)).trans hl
    obtain ⟨k,hk⟩ := hodd
    omega

theorem obstruction {n : ℕ} (hn : 67108864 ≤ n) (hf : ¬DoubleRep n) :
    ∃ i : ℕ, Refine.candidates n i ∧ (offending (shift n (i+1)).toNat).card ∈ Icc 2 10 := by
  obtain ⟨H,b,h,S,hS,hs⟩ := Refine.uniform hn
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
#print axioms Refine.obstruction

end
end A270706.Refine
