import R26
namespace A239428.Wide
open OMA.S_oeis_a239428
open A239428.Ramp (deep deep_gt)
open Finset
open scoped Classical

def endsAt (d x : ℕ) := (intervalCount x).Prime ∧ ¬(intervalCount (x+d)).Prime

noncomputable def ends (m d : ℕ) :=
  (ordered m).filter fun x => endsAt d x ∧ endsAt d (m-x)
noncomputable def thin (m d h : ℕ) :=
  (ends m d).filter fun x => ¬ deep h x ∨ ¬ deep h (m-x)
noncomputable def thick (m d h : ℕ) :=
  (ends m d).filter fun x => deep h x ∧ deep h (m-x)

theorem ends_cover (m d : ℕ) : (ordered m).card ≤ (ends m d).card + 2*(ordered (m+d)).card := by
  let R := Triple.reflectAt m (ordered (m+d))
  have hs : ordered m ⊆ ends m d ∪ ordered (m+d) ∪ R := by
    intro x hx
    obtain ⟨h₁,h₂⟩ := mem_ordered.mp hx
    have ht := pos_of_good h₂
    by_cases he : (intervalCount (x+d)).Prime
    · apply mem_union_right
      exact mem_image.mpr ⟨m-x,mem_ordered.mpr ⟨h₂,by rwa [show m+d-(m-x)=x+d by omega]⟩,
        by omega⟩
    apply mem_union_left
    by_cases hh : (intervalCount (m-x+d)).Prime
    · exact mem_union_right _ (mem_ordered.mpr ⟨h₁,by rwa [show m+d-x=m-x+d by omega]⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hx,⟨h₁,he⟩,h₂,hh⟩)
  have h₁ := card_le_card hs
  have h₂ := card_union_le (ends m d) (ordered (m+d))
  have h₃ := card_union_le (ends m d ∪ ordered (m+d)) R
  have hr : R.card ≤ (ordered (m+d)).card := card_image_le
  omega

theorem no_collision {x y d r h i j : ℕ} (hd : 0 < d) (hr : r*d ≤ h)
    (hx : endsAt d x) (hx' : deep h x) (hy : deep h y)
    (hi : i ≤ r) (hj : j ≤ r) (he : x-i*d = y-j*d) (hlt : x < y) : False := by
  have h₁ := (Nat.mul_le_mul_right d hi).trans hr
  have h₂ := (Nat.mul_le_mul_right d hj).trans hr
  have hxg := deep_gt hx'
  have hyg := deep_gt hy
  have hg : i < j := by
    by_contra! h
    have := Nat.mul_le_mul_right d h
    omega
  have hh := Nat.mul_le_mul_right d (show i+1 ≤ j by omega)
  rw [add_mul,one_mul] at hh
  have ht := hy (y-(x+d)) (by omega)
  rw [show y-(y-(x+d))=x+d by omega] at ht
  exact hx.2 ht

theorem many_prior {m d h r : ℕ} (hd : 0 < d) (hr : r*d ≤ h) :
    (thick m d h).card * (r+1) ≤ (ordered (m-r*d)).card := by
  let f := fun z : ℕ × ℕ => z.1-z.2*d
  have hs : Set.MapsTo f ↑(thick m d h ×ˢ range (r+1)) ↑(ordered (m-r*d)) := by
    rintro ⟨x,i⟩ hx
    obtain ⟨hx,hi⟩ := mem_product.mp hx
    obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hx
    have hl := mem_range.mp hi
    have hu := deep_gt h₁
    have hv := deep_gt h₂
    have hm := Nat.mul_le_mul_right d (show i ≤ r by omega)
    change x-i*d ∈ ordered (m-r*d)
    apply mem_ordered.mpr
    refine ⟨h₁ (i*d) (by omega),?_⟩
    rw [show m-r*d-(x-i*d)=m-x-(r*d-i*d) by omega]
    exact h₂ _ (by omega)
  have hinj : Set.InjOn f ↑(thick m d h ×ˢ range (r+1)) := by
    rintro ⟨x,i⟩ hx ⟨y,j⟩ hy he
    obtain ⟨hx,hi⟩ := mem_product.mp hx
    obtain ⟨hy,hj⟩ := mem_product.mp hy
    obtain ⟨hx,h₁,_⟩ := mem_filter.mp hx
    obtain ⟨hy,h₂,_⟩ := mem_filter.mp hy
    have hl : i ≤ r := Nat.le_of_lt_succ (mem_range.mp hi)
    have hu : j ≤ r := Nat.le_of_lt_succ (mem_range.mp hj)
    have hv := deep_gt h₁
    change x-i*d = y-j*d at he
    rcases lt_trichotomy x y with hlt|hlt|hlt
    · exact False.elim (no_collision hd hr (mem_filter.mp hx).2.1 h₁ h₂ hl hu he hlt)
    · have hi' := Nat.mul_le_mul_right d hl
      have hj' := Nat.mul_le_mul_right d hu
      exact Prod.ext hlt (Nat.eq_of_mul_eq_mul_right hd (show i*d=j*d by omega))
    · exact False.elim (no_collision hd hr (mem_filter.mp hy).2.1 h₂ h₁ hu hl he.symm hlt)
  have ht := card_le_card_of_injOn f hs hinj
  rwa [card_product,card_range] at ht

theorem ramp (m : ℕ) {h d r : ℕ} (hd : 0 < d) (hr : r*d ≤ h) :
    (r+1)*(ordered m).card ≤ (ordered (m-r*d)).card +
      (r+1)*(2*(ordered (m+d)).card + (thin m d h).card) := by
  have hs : ends m d ⊆ thick m d h ∪ thin m d h := by
    intro x hx
    simp only [mem_union,thick,thin,mem_filter]
    tauto
  have hh := (card_le_card hs).trans (card_union_le ..)
  have ht := ends_cover m d
  have hc : (ordered m).card ≤
      (thick m d h).card + (2*(ordered (m+d)).card + (thin m d h).card) := by omega
  linarith only [Nat.mul_le_mul_left (r+1) hc,many_prior (m := m) hd hr]
end A239428.Wide
