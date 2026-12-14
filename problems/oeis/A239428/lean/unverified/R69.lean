import R68
namespace A239428.Near
open Finset

def close (X : Finset ℕ) (w : ℕ) :=
  (X ×ˢ X).filter fun z => z.1 < z.2 ∧ z.2 ≤ z.1+w

def together (X : Finset ℕ) (w : ℕ) :=
  (X ×ˢ X).filter fun z => z.1/w=z.2/w

theorem short {x y w : ℕ} (hw : 0 < w) (h : x/w=y/w) : y ≤ x+w := by
  have ht := Nat.div_mul_le_self x w
  have hu := Nat.lt_mul_div_succ y hw
  rw [← h,mul_add,mul_one,mul_comm w (x/w)] at hu
  omega

theorem together_bound (X : Finset ℕ) {w : ℕ} (hw : 0 < w) :
    (together X w).card ≤ X.card+2*(close X w).card := by
  let D := X.image fun x => (x,x)
  let R := (close X w).image Prod.swap
  have hs : together X w ⊆ D ∪ close X w ∪ R := by
    rintro ⟨x,y⟩ h
    obtain ⟨hh,he⟩ := mem_filter.mp h
    obtain ⟨hx,hy⟩ := mem_product.mp hh
    change x/w=y/w at he
    rcases lt_trichotomy x y with h|h|h
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hh,h,short hw he⟩))
    · subst y
      exact mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨x,hx,rfl⟩))
    · exact mem_union_right _ (mem_image.mpr ⟨(y,x),mem_filter.mpr
        ⟨mem_product.mpr ⟨hy,hx⟩,h,short hw he.symm⟩,rfl⟩)
  have ht := (card_le_card hs).trans
    ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _))
  have : D.card ≤ X.card := card_image_le
  have : R.card ≤ (close X w).card := card_image_le
  omega

def group (X : Finset ℕ) (w i : ℕ) := X.filter (fun x => x/w=i)

theorem grouped_square {X : Finset ℕ} {N : ℕ} (hx : ∀ x ∈ X, x ≤ 4*N)
    (w : ℕ) :
    (together X w).card = ∑ i ∈ range (4*N/w+1), (group X w i).card ^ 2 := by
  let f := fun z : ℕ × ℕ => z.1/w
  have ht : Set.MapsTo f ↑(together X w) ↑(range (4*N/w+1)) := by
    intro z hz
    exact mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (hx _ (mem_product.mp (mem_filter.mp hz).1).1)))
  rw [card_eq_sum_card_fiberwise ht]
  apply sum_congr rfl
  intro i _
  rw [sq,← card_product]
  congr 1
  ext ⟨x,y⟩
  simp only [f,together,group,mem_product,mem_filter]
  grind
end A239428.Near
