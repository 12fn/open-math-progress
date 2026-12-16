import J59
namespace A239428.Spread
open OMA.S_oeis_a239428 Finset Sift
open Triple (order)
open _root_.Nat hiding log
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C : ℕ} {A U : Finset ℕ}

theorem count_bound (_hk : 3 ≤ k) (hx : (2^k)^40 ≤ X) :
    primeCounting X*k ≤ 3*X := by
  have h := (Nat.mul_le_mul_left (2^k) (show k ≤ k^2 from Nat.le_self_pow
    (by decide) _)).trans (padding hx)
  linarith only [h,pi_upper X k]

theorem energy_bound (hk : 3 ≤ k) (hx : (2^k)^40 ≤ X) (hs : A ⊆ X.primesLE)
    (hw : k ≤ w) : A.addEnergy (range w)*k^2 ≤ 5000*X*w^2 := by
  have ht := (Nat.mul_le_mul_right k (count_bound hk hx)).trans (Nat.mul_le_mul_left _ hw)
  have hh := mean hk hx w
  have he := Nat.mul_le_mul_right (k^2) (energy hs w)
  linarith only [he,Nat.mul_le_mul_right w ht,Nat.mul_le_mul_right w hh,
    Nat.zero_le (X*w^2)]

theorem spread (hk : 3 ≤ k) (hx : (2^k)^40 ≤ X) (hw : k ≤ w)
    (hs : A ⊆ X.primesLE) (hu : ∀ p ∈ A, ∀ i < w, p+i ∈ U) :
    A.card^2*k^2 ≤ 5000*X*U.card := by
  have ht := card_sq_le_card_mul_addEnergy A (range w) U
  rw [filter_eq_self.mpr (by
    intro z hz
    obtain ⟨hp,hi⟩ := mem_product.mp hz
    exact hu _ hp _ (mem_range.mp hi)),card_product,card_range,mul_pow] at ht
  apply le_of_mul_le_mul_right _ (show 0 < w^2 from pow_pos (by omega) _)
  calc
    _ = (A.card^2*w^2)*k^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ ht
    _ = U.card * (A.addEnergy (range w)*k^2) := mul_assoc ..
    _ ≤ _ := Nat.mul_le_mul_left _ (energy_bound hk hx hs hw)
    _ = _ := by ring

end
end A239428.Spread
