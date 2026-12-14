import R32
namespace A239428.Translates
open A239428.Frequency A239428.Sift
open Finset

theorem prune {T E : Finset ℕ} {s : ℕ} {R : ℕ → Finset ℕ}
    (hr : ∀ t ∈ T, R t ⊆ E)
    (hm : E.card^2 ≤ 2*∑ t ∈ T, (R t).card)
    (hs : 8*T.card*s ≤ E.card^2) (he : 0 < E.card) :
    ∃ V ⊆ T, E.card ≤ 4*V.card ∧
      ∀ t ∈ V, R t ⊆ E ∧ E.card^2 ≤ 4*T.card*(R t).card ∧ 2*s ≤ (R t).card := by
  let V := T.filter fun t => E.card^2 ≤ 4*T.card*(R t).card
  have h₀ : 0 < T.card := by
    by_contra! h
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero h),sum_empty,mul_zero] at hm
    exact (by positivity : 0 < E.card^2).not_ge hm
  have hh (t) (ht : t ∈ T) :
      4*T.card*(R t).card ≤ (if E.card^2 ≤ 4*T.card*(R t).card then
        4*T.card*E.card else 0) + E.card^2 := by
    split
    · exact le_add_right (Nat.mul_le_mul_left _ (card_le_card (hr _ ht)))
    · omega
  have hg := sum_le_sum hh
  rw [← mul_sum,sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at hg
  change _ ≤ V.card*(4*T.card*E.card)+T.card*E.card^2 at hg
  refine ⟨V,filter_subset ..,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < T.card*E.card by positivity)
    linarith only [hg,Nat.mul_le_mul_left (2*T.card) hm]
  intro t ht
  obtain ⟨ht,hc⟩ := mem_filter.mp ht
  refine ⟨hr t ht,hc,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*T.card by positivity)
  linarith only [hs,hc]

theorem select {T E : Finset ℕ} {s : ℕ} {R : ℕ → Finset ℕ}
    (hr : ∀ t ∈ T, R t ⊆ E)
    (hm : E.card^2 ≤ 2*∑ t ∈ T, (R t).card)
    (hs : 8*T.card*s ≤ E.card^2) (he : 0 < E.card) :
    ∃ U ⊆ E, U.card = s ∧ ∃ V ⊆ T, (∀ t ∈ V, U ⊆ R t) ∧
      E.card^(s+1) ≤ 4*(8*T.card)^s * V.card := by
  obtain ⟨L,hl,hc,hh⟩ := prune hr hm hs he
  have hs' : s ≤ E.card := by
    obtain ⟨t,ht⟩ := card_pos.mp (by omega : 0 < L.card)
    obtain ⟨h,_,h'⟩ := hh t ht
    have := card_le_card h
    omega
  obtain ⟨U,hu,h₀,V,hv,ha,hb⟩ := common hh hs' he s le_rfl
  refine ⟨U,hu,h₀,V,hv.trans hl,ha,?_⟩
  rw [pow_succ]
  linarith only [hb,Nat.mul_le_mul_left (E.card^s) hc]

theorem fiber_image (E : Finset ℕ) (t : ℕ) :
    ((fiber E t).image Prod.fst).card = (fiber E t).card := by
  apply Finset.card_image_of_injOn
  rintro ⟨x,y⟩ hx ⟨u,v⟩ hu he
  have h₁ : x+y=t := (mem_filter.mp hx).2
  have h₂ : u+v=t := (mem_filter.mp hu).2
  change x=u at he
  exact Prod.ext he (by dsimp;omega)

theorem entrances {N s : ℕ} (hn : 0 < N)
    (hc : N ≤ 8*(Triple.order N)^2*(enters N).card)
    (hs : 8*(targets N).card*s ≤ (enters N).card^2) :
    ∃ U ⊆ enters N, U.card = s ∧ ∃ V ⊆ targets N,
      (∀ t ∈ V, ∀ x ∈ U, t-x ∈ enters N) ∧
      (enters N).card^(s+1) ≤ 4*(8*(targets N).card)^s * V.card := by
  let E := enters N
  let R := fun t => (fiber E t).image Prod.fst
  have hr (t) (_ : t ∈ targets N) : R t ⊆ E := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact (mem_product.mp (mem_filter.mp hz).1).1
  have hm : E.card^2 ≤ 2*∑ t ∈ targets N, (R t).card := by
    simp only [R,fiber_image]
    exact many_pairs hn (enters_sub _) (by linarith only [hc,hn])
  have he : 0 < E.card := by
    by_contra! h
    change (enters N).card ≤ 0 at h
    rw [Nat.eq_zero_of_le_zero h,mul_zero] at hc
    omega
  obtain ⟨U,hu,h₀,V,hv,ha,hb⟩ := select hr hm hs he
  refine ⟨U,hu,h₀,V,hv,?_,hb⟩
  intro t ht x hx
  obtain ⟨⟨u,v⟩,hz,he⟩ := mem_image.mp (ha t ht hx)
  have h₁ : u+v=t := (mem_filter.mp hz).2
  change u=x at he
  rw [show t-x=v by omega]
  exact (mem_product.mp (mem_filter.mp hz).1).2
end A239428.Translates
