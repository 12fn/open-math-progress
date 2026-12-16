import GapF
namespace OMA.A274721.Gap
noncomputable section
open OMA.A274721.Interpolation OMA.A274721.Interpolation.PrimeFactor
open OMA.A274721.Bands (Rows E Cell index e_inj inj_index group place rows_card integral
  numerator common shared pay numerator_prod)
open OMA.A274721.Rotation (card_col)
variable {K Q p n : ℕ}


def active (Q p : ℕ) := (Finset.univ : Finset (Rows Q)).filter
  fun r => E r % p ∈ firsts Q p

theorem mem_active {r : Rows Q} : r ∈ active Q p ↔ E r % p ∈ firsts Q p := by
  rw [active,Finset.mem_filter,and_iff_right (Finset.mem_univ _)]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
theorem many_active (hq : 0 < Q) (hp : 31*Q ≤ p) :
    (firsts Q p).card * 3 ≤ (active Q p).card := by
  let t := firsts Q p ×ˢ Finset.range 3
  let add (y : ℕ × ℕ) := y.1+p*y.2
  have hcard : (t.image add).card = (firsts Q p).card * 3 := by
    rw [Finset.card_image_of_injOn]
    · simp [t]
    rintro ⟨x,i⟩ hx ⟨y,j⟩ hy h
    have hx' : x < p := (firsts_mem hq hp (Finset.mem_product.mp hx).1).1
    have hy' : y < p := (firsts_mem hq hp (Finset.mem_product.mp hy).1).1
    change x+p*i = y+p*j at h
    have e : (x+p*i)%p = (y+p*j)%p := congrArg (fun z => z%p) h
    rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx',
      Nat.mod_eq_of_lt hy'] at e
    subst y
    have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) (Nat.add_left_cancel h)
    exact Prod.ext rfl this
  rw [← hcard]
  apply Finset.card_le_card_of_surjOn E
  intro x hx
  obtain ⟨⟨y,j⟩,h,rfl⟩ := Finset.mem_image.mp hx
  have hy : y ∈ firsts Q p := (Finset.mem_product.mp h).1
  have hj : j < 3 := Finset.mem_range.mp (Finset.mem_product.mp h).2
  obtain ⟨hlt,h₀,h₁,h₂⟩ := firsts_mem hq hp hy
  have hr : ∃ r : Rows Q, E r = y+p*j := by
    interval_cases j
    · simpa using h₀
    · simpa using h₁
    · simpa [Nat.mul_comm p 2] using h₂
  obtain ⟨r,he⟩ := hr
  refine ⟨r,(mem_active (r:=r) (p:=p)).mpr ?_,he⟩
  rwa [he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hlt]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
theorem band_gain (hq : 0 < Q) (hk : K+72=36*Q) (hp : 31*Q ≤ p) (hp' : 2*p ≤ 83*Q)
    (f : Col K ↪ Rows Q) : ∃ s, 4*Q-144 ≤ gain p (E ∘ f) s := by
  let s := (Finset.univ : Finset (Col K)).filter fun i => f i ∈ active Q p
  refine ⟨s,?_⟩
  have hi : (s.image fun i => (E ∘ f) i % p).card ≤ (firsts Q p).card := by
    apply Finset.card_le_card
    intro a ha
    obtain ⟨i,h,rfl⟩ := Finset.mem_image.mp ha
    have h0 : f i ∈ active Q p := (Finset.mem_filter.mp h).2
    exact (mem_active (r:=f i) (p:=p)).mp h0
  have hc : (Finset.univ.filter fun i => f i ∉ active Q p).card ≤
      (Finset.univ.filter fun r => r ∉ active Q p).card := by
    apply Finset.card_le_card_of_injOn f
    · intro i hi
      simp only [Finset.coe_filter,Finset.mem_univ,true_and,Set.mem_ofPred_eq] at hi ⊢
      exact hi
    · exact f.injective.injOn
  have h1 := Finset.card_filter_add_card_filter_not (s:=Finset.univ) (fun i => f i ∈ active Q p)
  have h2 := Finset.card_filter_add_card_filter_not (s:=Finset.univ) (fun r => r ∈ active Q p)
  rw [Finset.card_univ,card_col] at h1
  rw [Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.card_univ,rows_card] at h2
  have h3 := many_active hq hp
  have h4 := firsts_many hq hp hp'
  unfold gain
  change s.card + _ = _ at h1
  omega

end
end OMA.A274721.Gap
