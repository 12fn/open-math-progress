import GapC
namespace OMA.A274721.Gap
noncomputable section
open OMA.A274721.Interpolation OMA.A274721.Interpolation.PrimeFactor
open OMA.A274721.Bands (Rows E Cell index e_inj inj_index group place rows_card integral
  numerator common shared pay numerator_prod)
open OMA.A274721.Rotation (card_col)
variable {K Q p n : ℕ}

def live (i : ℕ) : Bool := decide (i ≤ 3 ∨ (88 ≤ i ∧ i < 92) ∨
  (7 ≤ i ∧ i ≤ 84 ∧ (i%8 ≤ 4 ∨ i%8 = 7)) ∨ (38 ≤ i ∧ i ≤ 53))

set_option maxHeartbeats 4000000 in
theorem table_live : ∀ i : Fin 92, live i.val → ∃ u : Cell, index u = i.val := by
  decide +kernel

theorem obtain_cell {i : ℕ} (h : live i) : ∃ u : Cell, index u = i := by
  have hi : i < 92 := by simp only [live,decide_eq_true_eq] at h; omega
  exact table_live ⟨i,hi⟩ h

def three (a u w b : ℕ) := live b && live (b+a+u) && live (b+2*a+w)
def count (a u w : ℕ) := Bands.sumN (fun b => if three a u w b then 1 else 0) 30

set_option maxHeartbeats 3000000 in
theorem table_count : ∀ i : Fin 11, ∀ j : Fin 2, ∀ k : Fin 3,
    j.val ≤ k.val → k.val ≤ j.val+1 → (i.val = 10 → k.val ≤ 1) →
    4 ≤ count (i.val+31) j.val k.val ∧
    76 ≤ count (i.val+31) j.val k.val + 2*(i.val+31) + k.val := by
  decide +kernel

theorem min_count {a u w : ℕ} (ha : 31 ≤ a) (ha' : a ≤ 41)
    (hu : u ≤ 1) (hw : u ≤ w) (hw' : w ≤ u+1) (he : a = 41 → w ≤ 1) :
    4 ≤ count a u w ∧ 76 ≤ count a u w + 2*a + w := by
  have h := table_count ⟨a-31,by omega⟩ ⟨u,by omega⟩ ⟨w,by omega⟩
  dsimp at h
  rw [Nat.sub_add_cancel ha] at h
  exact h hw hw' (by intro e;apply he;omega)

def bases (a u w : ℕ) : Finset ℕ := (Finset.range 30).filter fun b => three a u w b

theorem bases_card (a u w : ℕ) : (bases a u w).card = count a u w := by
  rw [bases,Finset.card_filter,count,← Bands.sumN_sum,Fin.sum_univ_eq_sum_range (fun b => if three a u w b then 1 else 0)]

end
end OMA.A274721.Gap
