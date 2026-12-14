import J127
namespace A239428.Local
open OMA.S_oeis_a239428 Finset Frequency Filter
open Triple (order)
open A239428.Basis (defect)
open Sift hiding cost
open Cyclic (Pack)
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M J q : ℕ} {A U : Finset ℕ}

def back (n x i : ℕ) := intervalCount (n-(x+i))

theorem back_step (hx : x+(j+1) < n) :
    back n x j ≤ back n x (j+1)+1 ∧ back n x (j+1) ≤ back n x j+1 := by
  let k := n-(x+(j+1))
  have h : 0 < k := by unfold k;omega
  unfold back
  rw [show n-(x+j) = k+1 by unfold k;omega]
  refine ⟨A239428.step k,?_⟩
  change intervalCount k ≤ intervalCount (k+1)+1
  have hs := step_eq k h
  split_ifs at hs <;> omega

theorem back_cross {i : ℕ} (hx : x+H < n) (hi : i ≤ H) (hj : j ≤ H)
    (hl : back n x j < p) (hu : p ≤ back n x i) :
    ∃ r ≤ H, back n x r = p := by
  by_contra! h
  have ht (r : ℕ) (hr : r ≤ H) : back n x r < p ↔ back n x 0 < p := by
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [← ih (by omega)]
      have := back_step (by omega : x+(r+1) < n)
      have ha := h r (by omega)
      have hb := h (r+1) hr
      omega
  exact hu.not_gt ((ht i hi).mpr ((ht j hj).mp hl))

def level (n x i : ℕ) := Nat.primeCounting (back n x i)

theorem back_le {i : ℕ} (hx : x+H < n) (hi : i ≤ H) (hj : j ≤ H) :
    level n x i ≤ level n x j + weight n x H := by
  let A := (offsets n x H).image (back n x)
  have hc : (back n x i).primesLE ⊆ (back n x j).primesLE ∪ A := by
    intro p hp
    obtain ⟨hu,hp⟩ := Nat.mem_primesLE.mp hp
    rcases le_or_gt p (back n x j) with hl|hl
    · exact mem_union_left _ (Nat.mem_primesLE.mpr ⟨hl,hp⟩)
    obtain ⟨r,hr,he⟩ := back_cross hx hi hj hl hu
    exact mem_union_right _ (mem_image.mpr
      ⟨r,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hr⟩,show (back n x r).Prime by rwa [he]⟩,he⟩)
  unfold level weight
  rw [← Nat.primesLE_card_eq_primeCounting,← Nat.primesLE_card_eq_primeCounting]
  exact (card_le_card hc).trans ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _))

end
end A239428.Local
