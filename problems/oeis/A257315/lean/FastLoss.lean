import Bad
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}

def Claim (B i p : ℕ) : Prop := B^10 ≤ p ∧ ∃ c, BadTerm p i c

lemma Claim.divides (h : Claim B i p) : p.Prime ∧ p ∣ a i := by
  obtain ⟨_,c,hc⟩ := h
  exact ⟨hc.prime,by rw [hc.eq]; exact dvd_mul_right _ _⟩

lemma Claim.cube (h : Claim B i p) : 0 < a i ∧ a i < p^3 := by
  obtain ⟨_,c,hc⟩ := h
  obtain ⟨hp,_,hsize,he⟩ := hc.sizes
  have hp' := hc.prime.pos
  have hlg := hc.big
  refine ⟨by rw [hc.eq]; positivity,lt_of_lg (by positivity) ?_⟩
  rw [lg_pow]
  norm_num
  linarith

lemma claims_le_two (S : Finset ℕ) (h : ∀ q ∈ S, Claim B i q) : S.card ≤ 2 := by
  rcases S.eq_empty_or_nonempty with h0|hs
  · simp [h0]
  let d := S.min' hs
  have hd := h d (S.min'_mem hs)
  have hm := hd.cube.1
  have hsub : S ⊆ (a i).primeFactors := by
    intro q hq
    exact Nat.mem_primeFactors.mpr
      ⟨(h q hq).divides.1,(h q hq).divides.2,hm.ne'⟩
  have hle : d^S.card ≤ ∏ q ∈ S, q := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod' (fun q hq => S.min'_le q hq)
  have hl := hle.trans_lt ((Nat.le_of_dvd hm ((Finset.prod_dvd_prod_of_subset S _ id hsub).trans
    (Nat.prod_primeFactors_dvd (a i)))).trans_lt hd.cube.2)
  have := (Nat.pow_lt_pow_iff_right hd.divides.1.one_lt).mp hl
  omega

lemma Claim.pair (h : Claim B i p) (h' : Claim B i q) (hne : p ≠ q)
    (hf : FastControl B) : 2 * margin ≤ fall i := by
  rcases lt_or_gt_of_ne hne with hl|hl
  · obtain ⟨hb,c,hc⟩ := h
    exact hc.double h'.divides.1 h'.divides.2 hl hf hb
  obtain ⟨hb,c,hc⟩ := h'
  exact hc.double h.divides.1 h.divides.2 hl hf hb

lemma claims_loss (hf : FastControl B) (S : Finset ℕ) (h : ∀ q ∈ S, Claim B i q) :
    ∑ _q ∈ S, margin ≤ fall i := by
  rw [Finset.sum_const,nsmul_eq_mul]
  have hs := claims_le_two S h
  by_cases h2 : 1 < S.card
  · obtain ⟨p,hp,q,hq,hne⟩ := Finset.one_lt_card.mp h2
    rw [show S.card = 2 by omega]
    norm_num
    exact (h p hp).pair (h q hq) hne hf
  rcases S.eq_empty_or_nonempty with h0|hne
  · simpa [h0] using fall_nonneg i
  have hpos := Finset.card_pos.mpr hne
  obtain ⟨p,hp⟩ := hne
  obtain ⟨hb,c,hc⟩ := h p hp
  rw [show S.card = 1 by omega]
  simpa using hc.drop hf hb


lemma total_claims_loss (hf : FastControl B) (P : Finset ℕ)
    (h : ∀ p ∈ P, ∃ i ≤ N, Claim B i p) :
    ∑ _p ∈ P, margin ≤ ∑ i ∈ Finset.range (N+1), fall i := by
  classical
  choose! g hg using h
  rw [← Finset.sum_fiberwise_of_maps_to (s := P) (t := Finset.range (N+1)) (g := g)
    (fun p hp => Finset.mem_range.mpr (Nat.lt_succ_of_le (hg p hp).1)) (fun _ => margin)]
  apply Finset.sum_le_sum
  intro i _
  apply claims_loss hf
  intro p hp
  obtain ⟨hp,he⟩ := Finset.mem_filter.mp hp
  rw [← he]
  exact (hg p hp).2

def BadCovered (i : ℕ) : Prop := ∃ c, BadFactor (joint i) (a (i+1)) c

lemma fast_balance (hf : FastControl B) (S : Finset ℕ) (hS : S ⊆ Finset.range N)
    (hh : ∀ i ∈ S, 3 ≤ i ∧ B^10 ≤ joint i ∧ (0 < climb i → BadCovered i)) :
    ∑ i ∈ S, climb i ≤ ∑ i ∈ Finset.range (N+1), fall i := by
  classical
  let U := S.filter (fun i => 0 < climb i)
  have he : ∑ i ∈ U, climb i = ∑ i ∈ S, climb i :=
    Finset.sum_filter_of_ne (fun i _ h => lt_of_le_of_ne (climb_nonneg i) (Ne.symm h))
  let P := U.image joint
  have hdata (p : ℕ) (hp : p ∈ P) : ∃ k ≤ N, Claim B k p := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hi,hg⟩ := Finset.mem_filter.mp hi
    have hiN := Finset.mem_range.mp (hS hi)
    obtain ⟨hi3,hb,hc⟩ := hh _ hi
    have hs := joint_spec (by omega : 2 ≤ i)
    have hl := (lg_bound hf.1 hb).1
    have hh' := (Nat.pow_lt_pow_right (by have := hf.1; omega : 1 < B)
      (by decide : 1 < 10))
    rw [pow_one] at hh'
    have := hf.1
    obtain ⟨k,hk,c,hbad⟩ := first_bad hs.2.1 (by omega) hs.1 hs.2.2.1 (hc hg)
    exact ⟨k,by omega,hb,c,hbad⟩
  rw [← he,← Finset.sum_fiberwise_of_maps_to (s := U) (t := P) (g := joint)
    (fun i hi => Finset.mem_image_of_mem joint hi) climb]
  apply le_trans _ (total_claims_loss hf P hdata)
  apply Finset.sum_le_sum
  intro p hp
  obtain ⟨k,_,hb,_⟩ := hdata p hp
  apply hf.sum_climbs hb
  intro i hi
  obtain ⟨hi,he⟩ := Finset.mem_filter.mp hi
  obtain ⟨hi,hg⟩ := Finset.mem_filter.mp hi
  exact ⟨(hh _ hi).1,hg,he⟩


open scoped Classical in
lemma fast_unbounded (hn : ¬Perm) (hf : FastControl B) (hT : 3 ≤ t)
    (hb : ∀ i ≥ t, B^10 ≤ joint i) (C : ℝ) :
    ∃ N ≥ t, C < ∑ i ∈ ((Finset.range N).filter (fun i => ¬i < t)).filter
      (fun i => ¬BadCovered i), climb i := by
  classical
  obtain ⟨N,hN,hc⟩ := escapes_incoming hn t (height (incoming 0) +
    (∑ i ∈ Finset.range t, climb i) + margin + C)
  let S := (Finset.range N).filter (fun i => ¬i < t)
  have hlate := fast_balance hf (N := N) (S.filter BadCovered)
    ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)) (by
      intro i hi
      obtain ⟨hi,hh⟩ := Finset.mem_filter.mp hi
      have hit := le_of_not_gt (Finset.mem_filter.mp hi).2
      exact ⟨by omega,hb _ hit,fun _ => hh⟩)
  have hearly := Finset.sum_le_sum_of_subset_of_nonneg
    (show (Finset.range N).filter (fun i => i < t) ⊆ Finset.range t from
      fun _ h => Finset.mem_range.mpr (Finset.mem_filter.mp h).2)
    (fun i _ _ => climb_nonneg i)
  have hend : climb N ≤ margin := by
    by_cases hg : 0 < climb N
    · exact hf.peak (by omega) hg (hb _ hN)
    exact (le_of_not_gt hg).trans margin_pos.le
  have ht := incoming_telescope (N+1)
  rw [Finset.sum_range_succ _ N,
    ← Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun i => i < t) climb,
    ← Finset.sum_filter_add_sum_filter_not S BadCovered climb] at ht
  refine ⟨N,hN,?_⟩
  change C < ∑ i ∈ S.filter (fun i => ¬BadCovered i), climb i
  linarith

lemma fast_uncovered (hn : ¬Perm) (hf : FastControl B) (D : ℕ) :
    ∃ i ≥ 3, D < joint i ∧ B^10 ≤ joint i ∧ 0 < climb i ∧ ¬BadCovered i := by
  classical
  obtain ⟨T,hT,hj⟩ := tail_joint hn (max D (B^10))
  obtain ⟨N,_,hh⟩ := fast_unbounded hn hf hT
    (fun i hi => (max_lt_iff.mp (hj i hi)).2.le) 0
  by_contra hn
  apply hh.not_ge
  apply Finset.sum_nonpos
  intro i hi
  by_contra! hg
  obtain ⟨hi,hc⟩ := Finset.mem_filter.mp hi
  have hiT := le_of_not_gt (Finset.mem_filter.mp hi).2
  obtain ⟨hd,hb⟩ := max_lt_iff.mp (hj i hiT)
  exact hn ⟨i,by omega,hd,hb.le,hg,hc⟩


def OpenPartner (p r : ℕ) : Prop :=
  p.Prime ∧ p < r ∧ r^17 ≤ p^24 ∧ r.Prime ∧ (p*r-32).Prime ∧
    ∀ c ≥ 2, c ≤ r → (p*c-32).Prime → c.Prime ∧ p < c^2

lemma open_partner (hf : FastControl B) (hi : 3 ≤ i) (hb : B^10 ≤ joint i)
    (hg : 0 < climb i) (hh : ¬BadCovered i) :
    OpenPartner (joint i) (incoming (i+1)) := by
  have hs := joint_spec (by omega : 2 ≤ i)
  obtain ⟨hinc,he,_⟩ := climb_spec hi hg
  have ht := hf.top hi hg (lg_bound hf.1 hb).1
  have hp := hs.2.1
  have hb' := hp.pos
  have hr : incoming (i+1)^17 ≤ joint i^24 := by
    apply le_of_lg (by positivity)
    rw [lg_pow,lg_pow]
    norm_num
    exact ht
  have hpr : (joint i * incoming (i+1)-32).Prime := by
    rw [← he]
    exact sub_32_mapsTo (Set.mem_Ici.mpr (by omega : 1 ≤ i+1))
  have hf' (c : ℕ) (hc : 2 ≤ c) (hl : c ≤ incoming (i+1)) (hp' : (joint i*c-32).Prime) :
      c.Prime ∧ joint i < c^2 := by
    by_contra hno
    apply hh
    refine ⟨c,hc,(Nat.pow_le_pow_left hl _).trans hr,?_,hp',?_⟩
    · rw [he]; exact Nat.mul_le_mul_left _ hl
    by_cases hcp : c.Prime
    · exact Or.inr (le_of_not_gt (fun h => hno ⟨hcp,h⟩))
    exact Or.inl hcp
  exact ⟨hp,(joint_le_incoming hi).trans_lt hinc,hr,
    (hf' _ (incoming_bounds (by omega)).1 le_rfl hpr).1,hpr,hf'⟩

theorem explicit_alternative (hn : ¬Perm) :
    (∀ b ≥ 3, FastGaps b) ∨ (∀ D, ∃ p > D, ∃ r, OpenPartner p r) := by
  apply or_iff_not_imp_left.mpr
  intro hg
  push Not at hg
  obtain ⟨b,_,hg⟩ := hg
  obtain ⟨B,hf⟩ := fast_of_no_gap hn hg
  intro D
  obtain ⟨i,hi,hd,hb,hc,hh⟩ := fast_uncovered hn hf D
  exact ⟨_,hd,_,open_partner hf hi hb hc hh⟩

#print axioms explicit_alternative

