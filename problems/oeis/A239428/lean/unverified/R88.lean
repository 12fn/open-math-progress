import R87
namespace A239428.Fan
open A239428.Ramp OMA.S_oeis_a239428
open Finset
open scoped Classical

theorem unique_end {d x y z : ℕ}
    (hx : endsAt x ∧ deep d x) (hy : endsAt y ∧ deep d y)
    (hh : z ≤ x ∧ x ≤ z+d) (hh' : z ≤ y ∧ y ≤ z+d) : x=y := by
  rcases lt_trichotomy x y with h|h|h
  · have := spacing hx.1 hy.2 h
    omega
  · exact h
  · have := spacing hy.1 hx.2 h
    omega

noncomputable def full (d m : ℕ) := thick m d

theorem trace_info {n d i a x : ℕ} (hd : d ≤ n)
    (hx : (⟨i,a,x⟩ : Index) ∈ basket n d (full d)) :
    x-a ∈ ordered (n-d) ∧
    (endsAt x ∧ deep d x) ∧ (x-a ≤ x ∧ x ≤ x-a+d) ∧
    (endsAt (n-i-x) ∧ deep d (n-i-x)) ∧
    (n-d-(x-a) ≤ n-i-x ∧ n-i-x ≤ n-d-(x-a)+d) ∧
    i+x ≤ n ∧ a ≤ x := by
  obtain ⟨hi,h⟩ := mem_sigma.mp hx
  obtain ⟨ha,h⟩ := mem_sigma.mp h
  change x ∈ thick (n-i) d at h
  obtain ⟨he,h₁,h₂⟩ := mem_filter.mp h
  obtain ⟨_,h₃,h₄⟩ := mem_filter.mp he
  have hi : 1 ≤ i ∧ i ≤ d := mem_Icc.mp hi
  have ha : a < d+1-i := mem_range.mp ha
  have ht := deep_gt h₁
  have hu := deep_gt h₂
  refine ⟨mem_ordered.mpr ⟨h₁ _ (by omega),?_⟩,⟨h₃,h₁⟩,⟨by omega,by omega⟩,
    ⟨h₄,h₂⟩,⟨by omega,by omega⟩,by omega,by omega⟩
  rw [show n-d-(x-a)=n-i-x-(d-i-a) by omega]
  exact h₂ _ (by omega)

theorem full_bound {n d : ℕ} (hd : d ≤ n) :
    weighted n d (full d) ≤ (ordered (n-d)).card := by
  rw [← basket_size]
  apply card_le_card_of_injOn value
  · rintro ⟨i,a,x⟩ hx
    exact (trace_info hd hx).1
  rintro ⟨i,a,x⟩ hx ⟨j,b,y⟩ hy he
  change x-a=y-b at he
  obtain ⟨_,hx,h₁,hx',h₂,h₃,h₄⟩ := trace_info hd hx
  obtain ⟨_,hy,g₁,hy',g₂,g₃,g₄⟩ := trace_info hd hy
  rw [he] at h₁ h₂
  have hu := unique_end hx hy h₁ g₁
  have hv := unique_end hx' hy' h₂ g₂
  have : a=b := by omega
  have : i=j := by omega
  subst y b j
  rfl

theorem lower {n d : ℕ} (hd : d ≤ n) :
    profile n d ≤ (ordered (n-d)).card + cost n d := by
  apply le_trans _ (Nat.add_le_add_right (full_bound hd) _)
  unfold profile cost weighted
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  have hs : ends (n-i) ⊆ full d (n-i) ∪ thin (n-i) d := by
    intro x hx
    simp only [full,thick,thin,mem_union,mem_filter,hx,true_and]
    tauto
  rw [← mul_add]
  exact Nat.mul_le_mul_left _ ((card_le_card hs).trans (card_union_le ..))
end A239428.Fan
