import R44
namespace A239428.Collision
open A239428.Frequency A239428.Sift A239428.Translates
open Finset

theorem clean_entrances {N s : ℕ} {B : Finset ℕ} (hn : 0 < N) (hB : 0 ∉ B)
    (hc : N ≤ 8*(Triple.order N)^2*(enters N).card)
    (hs : 8*(targets N).card*cost s B ≤ (enters N).card^2) :
    ∃ U ⊆ enters N, U.card = s ∧ clean B U ∧ ∃ V ⊆ targets N,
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
  obtain ⟨L,hl,hc,hh⟩ := prune hr hm hs he
  have hs' : cost s B ≤ E.card := by
    obtain ⟨t,ht⟩ := card_pos.mp (by omega : 0 < L.card)
    obtain ⟨h,_,h'⟩ := hh t ht
    have := card_le_card h
    omega
  obtain ⟨U,hu,h₀,hb,V,hv,ha,ht⟩ := common_clean hh hs' he hB s le_rfl
  refine ⟨U,hu,h₀,hb,V,hv.trans hl,?_,?_⟩
  · intro t h x hx
    obtain ⟨⟨u,v⟩,hz,he⟩ := mem_image.mp (ha t h hx)
    have h₁ : u+v=t := (mem_filter.mp hz).2
    change u=x at he
    rw [show t-x=v by omega]
    exact (mem_product.mp (mem_filter.mp hz).1).2
  · rw [pow_succ]
    change E.card ^ s * E.card ≤ _
    linarith only [ht,Nat.mul_le_mul_left (E.card^s) hc]

theorem clean_sieve {s N Y : ℕ} {U V : Finset ℕ}
    (hn : 0 < N) (hy : cutoff s ≤ Y) (hy' : Y ≤ N) (hs : 1 ≤ s)
    (hx : (Y^s)^40 ≤ 8*N) (hu : U ⊆ enters N) (hc : U.card = s)
    (hb : clean (bad (cutoff s) Y (2*N) s) U) (hv : V ⊆ targets N)
    (h : ∀ t ∈ V, ∀ x ∈ U, t-x ∈ enters N) :
    V.card * (Triple.base 8 * Real.log Y)^s ≤
      32*N * (8*(1+10*Real.log (cutoff s)))^s := by
  have h₁ : 8 ≤ cutoff s ∧ 2*s ≤ cutoff s := by
    unfold cutoff
    have := Nat.le_self_pow (by decide : 3 ≠ 0) s
    omega
  conv => lhs;rhs;rhs;rw [← hc]
  conv => rhs;rhs;rhs;rw [← hc]
  apply intersections_of h₁.1 hy hy' (by omega) (by omega) _ (by rwa [hc]) hv h
  intro D hd hd'
  refine Triple.removed_from_weight (fun _ hp => (prime_info.mp (hd hp)).1)
    (combined hs hc hd hd' ?_)
  intro x hu' y hv'
  exact not_bad ((Nat.sub_le _ _).trans (enter_info hn (hu hu')).2.1) (hb _ hu' _ hv')
end A239428.Collision
