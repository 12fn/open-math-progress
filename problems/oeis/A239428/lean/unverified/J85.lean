import J84
namespace A239428.Asymmetric
open OMA.S_oeis_a239428 Finset Sift Frequency Translates Partial Filter
open Triple (order base)
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M J q : ℕ} {A U : Finset ℕ}

theorem select_rect {T U E : Finset ℕ} {s F : ℕ} {R : ℕ → Finset ℕ}
    (hh : ∀ t ∈ T, R t ⊆ E ∧ E.card*b ≤ 4*F*(R t).card ∧ 2*s ≤ (R t).card)
    (hu : U.card < s) (hs : s ≤ E.card) (he : 0 < E.card) :
    ∃ x ∈ E \ U, b*T.card ≤ 8*F*(retain T R x).card := by
  let D := E \ U
  have hd : D.Nonempty := by
    apply card_pos.mp
    have := le_card_sdiff U E
    unfold D
    omega
  have h₁ (t) (ht : t ∈ T) : E.card*b ≤ 8*F*(R t ∩ D).card := by
    obtain ⟨hr,hh,hh'⟩ := hh t ht
    have h₂ : R t \ U ⊆ R t ∩ D := by
      intro i hi
      obtain ⟨hi,h'⟩ := mem_sdiff.mp hi
      exact mem_inter.mpr ⟨hi,mem_sdiff.mpr ⟨hr hi,h'⟩⟩
    have h₃ := (le_card_sdiff U (R t)).trans (card_le_card h₂)
    have h₄ : (R t).card ≤ 2*(R t ∩ D).card := by omega
    linarith only [hh,Nat.mul_le_mul_left F h₄]
  obtain ⟨x,hx,hm⟩ := exists_max_image D (fun i => (retain T R i).card) hd
  have ht := sum_le_sum h₁
  rw [sum_const,smul_eq_mul,← mul_sum,← incident] at ht
  have hv := sum_le_card_nsmul D _ _ hm
  rw [smul_eq_mul] at hv
  have ha := hv.trans (Nat.mul_le_mul_right _ (show D.card ≤ E.card from card_le_card sdiff_subset))
  refine ⟨x,hx,Nat.le_of_mul_le_mul_left ?_ he⟩
  linarith only [ht,Nat.mul_le_mul_left (8*F) ha]

theorem commonRect {T E : Finset ℕ} {s F : ℕ} {R : ℕ → Finset ℕ}
    (hh : ∀ t ∈ T, R t ⊆ E ∧ E.card*b ≤ 4*F*(R t).card ∧ 2*s ≤ (R t).card)
    (hs : s ≤ E.card) (he : 0 < E.card) (j : ℕ) (hj : j ≤ s) :
    ∃ U ⊆ E, U.card = j ∧ ∃ V ⊆ T, (∀ t ∈ V, U ⊆ R t) ∧
      b^j*T.card ≤ (8*F)^j * V.card := by
  induction j with
  | zero => exact ⟨∅,empty_subset _,rfl,T,Subset.rfl,fun _ _ => empty_subset _,by simp⟩
  | succ j ih =>
    obtain ⟨U,hu,hc,V,hv,ha,hb⟩ := ih (by omega)
    obtain ⟨x,hx,ht⟩ := select_rect (T := V) (R := R) (fun t h => hh t (hv h))
      (by omega : U.card < s) hs he
    obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
    refine ⟨insert x U,insert_subset hx hu,by rw [card_insert_of_notMem hx',hc],
      retain V R x,(filter_subset ..).trans hv,?_,?_⟩
    · intro t h
      obtain ⟨ht,h'⟩ := mem_filter.mp h
      exact insert_subset h' (ha t ht)
    · rw [pow_succ,pow_succ]
      linarith only [Nat.mul_le_mul_left b hb,Nat.mul_le_mul_left ((8*F)^j) ht]

theorem prune_rect {T E : Finset ℕ} {s : ℕ} {R : ℕ → Finset ℕ}
    (hr : ∀ t ∈ T, R t ⊆ E)
    (hm : E.card*b ≤ 2*∑ t ∈ T, (R t).card)
    (hs : 8*T.card*s ≤ E.card*b) (he : 0 < E.card) (hb : 0 < b) :
    ∃ V ⊆ T, b ≤ 4*V.card ∧
      ∀ t ∈ V, R t ⊆ E ∧ E.card*b ≤ 4*T.card*(R t).card ∧ 2*s ≤ (R t).card := by
  let V := T.filter fun t => E.card*b ≤ 4*T.card*(R t).card
  have h₀ : 0 < T.card := by
    by_contra! h
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero h),sum_empty,mul_zero] at hm
    exact (by positivity : 0 < E.card*b).not_ge hm
  have hh (t) (ht : t ∈ T) :
      4*T.card*(R t).card ≤ (if E.card*b ≤ 4*T.card*(R t).card then
        4*T.card*E.card else 0) + E.card*b := by
    split
    · exact le_add_right (Nat.mul_le_mul_left _ (card_le_card (hr _ ht)))
    · omega
  have hg := sum_le_sum hh
  rw [← mul_sum,sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at hg
  change _ ≤ V.card*(4*T.card*E.card)+T.card*(E.card*b) at hg
  refine ⟨V,filter_subset ..,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < T.card*E.card by positivity)
    linarith only [hg,Nat.mul_le_mul_left (2*T.card) hm]
  intro t ht
  obtain ⟨ht,hc⟩ := mem_filter.mp ht
  refine ⟨hr t ht,hc,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*T.card by positivity)
  linarith only [hs,hc]

theorem rectangle {T E : Finset ℕ} {s : ℕ} {R : ℕ → Finset ℕ}
    (hr : ∀ t ∈ T, R t ⊆ E)
    (hm : E.card*b ≤ 2*∑ t ∈ T, (R t).card)
    (hs : 8*T.card*s ≤ E.card*b) (he : 0 < E.card) (hb : 0 < b) :
    ∃ U ⊆ E, U.card = s ∧ ∃ V ⊆ T, (∀ t ∈ V, U ⊆ R t) ∧
      b^(s+1) ≤ 4*(8*T.card)^s * V.card := by
  obtain ⟨L,hl,hc,hh⟩ := prune_rect hr hm hs he hb
  have hs' : s ≤ E.card := by
    obtain ⟨t,ht⟩ := card_pos.mp (by omega : 0 < L.card)
    obtain ⟨h,_,h'⟩ := hh t ht
    have := card_le_card h
    omega
  obtain ⟨U,hu,h₀,V,hv,ha,hb⟩ := commonRect hh hs' he s le_rfl
  refine ⟨U,hu,h₀,V,hv.trans hl,ha,?_⟩
  rw [pow_succ]
  linarith only [hb,Nat.mul_le_mul_left (b^s) hc]

end
end A239428.Asymmetric
