import RunBudget
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {M : ℕ} {P : Finset ℕ} {Yf : ℕ → ℕ} {C' : ℝ}

lemma RunBudget.ordinary (hl : 2 ≤ l) (hb : RunBudget l m K B M N P Yf)
    (hc : PartnerBound (runDepth l K) m C')
    (S : Finset ℕ) (hs : ∀ i ∈ S, PlainRun l m i ∧ i < N ∧ M < joint i) :
    ∑ i ∈ S, rise l i ≤ C' + Real.log l * charge (runDepth l K) P Yf := by
  classical
  let Q := S.image joint
  let T (p : ℕ) := S.filter fun i => joint i = p
  let D (p : ℕ) := (dirty (runDepth l K) p (Yf p)).card
  have hx (p : ℕ) (hp : p ∈ Q) :
      ∃ j ∈ T p, ∀ i ∈ T p, joint (i+1) ≤ joint (j+1) := by
    apply Finset.exists_max_image (T p) (fun i => joint (i+1))
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hp
    exact ⟨i,Finset.mem_filter.mpr ⟨hi,he⟩⟩
  choose! f hf using hx
  have hdata (p : ℕ) (hp : p ∈ Q) :
      p ∈ P ∧ PlainRun l m (f p) ∧ joint (f p) = p ∧ a (f p+1) ≤ Yf p := by
    obtain ⟨hi,he⟩ := Finset.mem_filter.mp (hf _ hp).1
    obtain ⟨h,hiN,hbig⟩ := hs _ hi
    have hp' := hb.contains _ h.index hiN hbig
    rw [he] at hp'
    exact ⟨hp'.1,h,he,hp'.2⟩
  let cost (p : ℕ) := height (joint (f p+1)) - height p
  have hsum : ∑ i ∈ S, rise l i ≤ ∑ p ∈ Q, cost p := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := Q) (g := joint)
      (fun i hi => Finset.mem_image_of_mem joint hi) (rise l)]
    apply Finset.sum_le_sum
    intro p hp
    obtain ⟨hp',h,he,_⟩ := hdata p hp
    apply plain_sum (m := m) _ (hb.large p hp').2.1.1 (he.ge.trans h.up.le)
    intro i hi
    obtain ⟨hi',he'⟩ := Finset.mem_filter.mp hi
    exact ⟨(hs _ hi').1,he',(hf p hp).2 _ hi⟩
  apply hsum.trans
  rw [← Finset.sum_filter_add_sum_filter_not Q (fun p => D p = 0) cost]
  apply add_le_add
  · apply hc _ (fun p => priorPrime (f p)) (fun p => joint (f p+1))
    intro p hp
    obtain ⟨hp',hd⟩ := Finset.mem_filter.mp hp
    obtain ⟨_,h,he,hy⟩ := hdata p hp'
    have hle := Finset.card_le_card (dirty_mono (e := runDepth l K) (p := p) hy)
    have h0 := Nat.eq_zero_of_le_zero (hle.trans hd.le)
    nth_rw 1 [← he] at h0
    have ht := h.test h0
    rwa [he] at ht
  have hlog := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ l) : (1:ℝ) ≤ l)
  have hsub : Q.filter (fun p => ¬D p = 0) ⊆ P :=
    fun p hp => (hdata p (Finset.mem_filter.mp hp).1).1
  unfold charge
  rw [Finset.mul_sum]
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity))
  apply Finset.sum_le_sum
  intro p hp
  obtain ⟨hp',hd⟩ := Finset.mem_filter.mp hp
  obtain ⟨_,h,he,_⟩ := hdata p hp'
  have hhi := h.neighbor_cap hl
  rw [he] at hhi
  exact hhi.trans (le_mul_of_one_le_right hlog
    (show (1:ℝ) ≤ D p by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hd)))


lemma RunBudget.net (hr : Regime l B) (hm : 4*l ≤ m) (hb : RunBudget l m K B M N P Yf)
    (hc : PartnerBound (runDepth l K) m C')
    (S : Finset ℕ) (hs : ∀ i ∈ S, RunRise l i ∧ i < N ∧ M < joint i ∧
      M < priorPrime i ∧ B^l < joint i) :
    ∑ i ∈ S, rise l i ≤ C' + ∑ i ∈ Finset.range N, decline l i := by
  classical
  have hl := hr.1
  let T := S.filter (fun i => ¬TallChange m i)
  let X := fun i => TallChange m (backIndex i)
  have h1 := hb.expensive hl (S.filter (TallChange m)) id (Set.injOn_id _) (by
    intro i hi
    obtain ⟨hi,ht⟩ := Finset.mem_filter.mp hi
    obtain ⟨h,hin,hb,_⟩ := hs i hi
    exact ⟨h,⟨h.index,ht⟩,hin,hb⟩)
  have hinj : Set.InjOn backIndex (↑(T.filter X) : Set ℕ) := by
    intro i hi j hj he
    have h := (hs i (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1).1
    have h' := (hs j (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1).1
    exact back_injective h.index h.late h'.index h'.late h.up.ne h'.up.ne he
  have h2 := hb.expensive hl (T.filter X) backIndex hinj (by
    intro i hi
    obtain ⟨hi,hx⟩ := Finset.mem_filter.mp hi
    obtain ⟨h,hin,_,hq,_⟩ := hs _ (Finset.mem_filter.mp hi).1
    obtain ⟨hq',_,_,hlt⟩ := back_pair h.index h.late
    exact ⟨h,⟨hq'.1,hx⟩,hlt.trans hin,hq⟩)
  have h3 := hb.ordinary hl hc (T.filter (fun i => ¬X i)) (by
    intro i hi
    obtain ⟨hi,hx⟩ := Finset.mem_filter.mp hi
    obtain ⟨hi,hy⟩ := Finset.mem_filter.mp hi
    obtain ⟨h,hin,hb,_,hl⟩ := hs i hi
    exact ⟨plain_of_low hr hm h hl hy hx,hin,hb⟩)
  have h4 := drop_total hr P Yf hb.large
  change (2*(K:ℝ)+1) * Real.log l * charge (runDepth l K) P Yf ≤ _ at h4
  rw [← Finset.sum_filter_add_sum_filter_not S (TallChange m) (rise l),
    ← Finset.sum_filter_add_sum_filter_not T X (rise l)]
  linarith

