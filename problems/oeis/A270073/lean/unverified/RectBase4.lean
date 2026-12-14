import RectGap4
namespace FourSquareRefinement.BoxCount
open Finset
variable {L M R x y : ℕ}

lemma gap_nonneg (L : ℕ) : 0≤gap L := by
  by_cases hl : L<30
  · have h : ∀ x : Fin 30, 0≤gap x.val := by decide
    exact h ⟨L,hl⟩
  have h := gap_nonneg (L-30)
  simpa only [show ((L-30:ℕ):ℤ)+30=L by omega] using
    h.trans (increase _ (by positivity))
termination_by L

def grid (x y : ℕ) := range x ×ˢ range y
def multiples (d x y : ℕ) :=
  ((range x).filter fun i => d ∣ i+1) ×ˢ ((range y).filter fun i => d ∣ i+1)

def rect (x y : ℕ) := grid x y \ (multiples 2 x y ∪ multiples 3 x y)

lemma clean {i j : ℕ} : (i,j) ∈ rect x y ↔
    i<x ∧ j<y ∧ ¬(2 ∣ i+1 ∧ 2 ∣ j+1) ∧ ¬(3 ∣ i+1 ∧ 3 ∣ j+1) := by
  simp only [rect,grid,multiples,mem_sdiff,mem_union,mem_product,mem_filter,mem_range]
  tauto

lemma mult_size (d x y : ℕ) : #(multiples d x y) = (x/d)*(y/d) := by
  rw [multiples,card_product,Nat.card_multiples,Nat.card_multiples]

lemma rect_size (x y : ℕ) : (#(rect x y):ℤ) = P x y := by
  have he : multiples 2 x y ∩ multiples 3 x y=multiples 6 x y := by
    ext ⟨i,j⟩
    simp only [multiples,mem_inter,mem_product,mem_filter,mem_range]
    omega
  have h := card_union_add_card_inter (multiples 2 x y) (multiples 3 x y)
  rw [he,mult_size,mult_size,mult_size] at h
  have hs : multiples 2 x y ∪ multiples 3 x y ⊆ grid x y := by
    rintro ⟨i,j⟩
    simp only [multiples,mem_union,mem_product,mem_filter,mem_range,grid]
    tauto
  have hc := card_sdiff_add_card_eq_card hs
  change #(rect x y)+_= #(range x ×ˢ range y) at hc
  rw [card_product,card_range,card_range] at hc
  have hv : (#(rect x y):ℤ) = ((x*y:ℕ):ℤ)-((x/2*(y/2):ℕ):ℤ)-
      ((x/3*(y/3):ℕ):ℤ)+((x/6*(y/6):ℕ):ℤ) := by omega
  rw [hv,P]
  push_cast
  ring


end FourSquareRefinement.BoxCount
