import R23
namespace A239428.Ramp
open OMA.S_oeis_a239428
open Finset
open scoped Classical

def endsAt (x : ℕ) := (intervalCount x).Prime ∧ ¬(intervalCount (x+1)).Prime
def deep (h x : ℕ) := ∀ i ≤ h, (intervalCount (x-i)).Prime
noncomputable def ends (m : ℕ) :=
  (ordered m).filter fun x => endsAt x ∧ endsAt (m-x)
noncomputable def thin (m h : ℕ) :=
  (ends m).filter fun x => ¬ deep h x ∨ ¬ deep h (m-x)
noncomputable def thick (m h : ℕ) :=
  (ends m).filter fun x => deep h x ∧ deep h (m-x)

theorem ends_cover (m : ℕ) : (ordered m).card ≤ (ends m).card + 2*(ordered (m+1)).card := by
  let R := Triple.reflectAt m (ordered (m+1))
  have hs : ordered m ⊆ ends m ∪ ordered (m+1) ∪ R := by
    intro x hx
    obtain ⟨h₁,h₂⟩ := mem_ordered.mp hx
    have ht := pos_of_good h₂
    by_cases he : (intervalCount (x+1)).Prime
    · apply mem_union_right
      exact mem_image.mpr ⟨m-x,mem_ordered.mpr ⟨h₂,by rwa [show m+1-(m-x)=x+1 by omega]⟩,
        by omega⟩
    apply mem_union_left
    by_cases hh : (intervalCount (m-x+1)).Prime
    · exact mem_union_right _ (mem_ordered.mpr ⟨h₁,by rwa [show m+1-x=m-x+1 by omega]⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hx,⟨h₁,he⟩,h₂,hh⟩)
  have h₁ := card_le_card hs
  have h₂ := card_union_le (ends m) (ordered (m+1))
  have h₃ := card_union_le (ends m ∪ ordered (m+1)) R
  have hr : R.card ≤ (ordered (m+1)).card := card_image_le
  omega

theorem deep_gt {x h : ℕ} (hx : deep h x) : h < x := by
  have := pos_of_good (hx h le_rfl)
  omega

theorem spacing {x y h : ℕ} (hx : endsAt x) (hy : deep h y) (hl : x < y) :
    x+h < y := by
  by_contra! he
  have hh := hy (y-(x+1)) (by omega)
  rw [show y-(y-(x+1))=x+1 by omega] at hh
  exact hx.2 hh

theorem many_prior {m h d : ℕ} (hd : d ≤ h) :
    (thick m h).card * (d+1) ≤ (ordered (m-d)).card := by
  let f := fun z : ℕ × ℕ => z.1-z.2
  have hs : Set.MapsTo f ↑(thick m h ×ˢ range (d+1)) ↑(ordered (m-d)) := by
    rintro ⟨x,i⟩ hx
    obtain ⟨hx,hi⟩ := mem_product.mp hx
    obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hx
    have hl := mem_range.mp hi
    have hu := deep_gt h₁
    have hv := deep_gt h₂
    change x-i ∈ ordered (m-d)
    apply mem_ordered.mpr
    exact ⟨h₁ i (by omega),by rw [show m-d-(x-i)=m-x-(d-i) by omega];exact h₂ _ (by omega)⟩
  have hinj : Set.InjOn f ↑(thick m h ×ˢ range (d+1)) := by
    rintro ⟨x,i⟩ hx ⟨y,j⟩ hy he
    obtain ⟨hx,hi⟩ := mem_product.mp hx
    obtain ⟨hy,hj⟩ := mem_product.mp hy
    obtain ⟨hx,h₁,_⟩ := mem_filter.mp hx
    obtain ⟨hy,h₂,_⟩ := mem_filter.mp hy
    have hl := mem_range.mp hi
    have hu := mem_range.mp hj
    have hv := deep_gt h₁
    change x-i = y-j at he
    rcases lt_trichotomy x y with hlt|hlt|hlt
    · have := spacing (mem_filter.mp hx).2.1 h₂ hlt
      omega
    · exact Prod.ext hlt (show i=j by omega)
    · have := spacing (mem_filter.mp hy).2.1 h₁ hlt
      omega
  have ht := card_le_card_of_injOn f hs hinj
  rwa [card_product,card_range] at ht

theorem ramp (m : ℕ) {h d : ℕ} (hd : d ≤ h) :
    (d+1)*(ordered m).card ≤ (ordered (m-d)).card +
      (d+1)*(2*(ordered (m+1)).card + (thin m h).card) := by
  have hs : ends m ⊆ thick m h ∪ thin m h := by
    intro x hx
    simp only [mem_union,thick,thin,mem_filter]
    tauto
  have hh := (card_le_card hs).trans (card_union_le ..)
  have ht := ends_cover m
  have hc : (ordered m).card ≤ (thick m h).card + (2*(ordered (m+1)).card + (thin m h).card) :=
    by omega
  linarith only [Nat.mul_le_mul_left (d+1) hc,many_prior (m := m) hd]
end A239428.Ramp
