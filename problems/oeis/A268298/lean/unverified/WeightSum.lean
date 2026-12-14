import WeightDrop
open Finset OMA.S_oeis_a268298
namespace A268298

lemma sum_at_multiples {f : ℕ → ℤ} {r u L : ℕ} {c z : ℤ}
    (hu : 0 < u) (hr : u*L ≤ r)
    (h0 : ∀ i, i ≤ r → (∀ j, j < L → i ≠ u*(j+1)) → f i ≡ 0 [ZMOD z])
    (h1 : ∀ j, j < L → f (u*(j+1)) ≡ c*↑(840/(j+1):ℕ) [ZMOD z]) :
    (∑ i ∈ range (r+1), f i) ≡ c*↑(∑ j ∈ range L, 840/(j+1):ℕ) [ZMOD z] := by
  let S := (range L).image (fun j => u*(j+1))
  have hs : S ⊆ range (r+1) := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (Nat.lt_succ_of_le ((Nat.mul_le_mul_left _ (mem_range.mp hj)).trans hr))
  have hh : (∑ i ∈ range (r+1), f i) ≡ ∑ i ∈ S, f i [ZMOD z] := by
    apply Int.ModEq.trans (b:= ∑ i ∈ range (r+1), if i ∈ S then f i else 0)
    · apply Int.ModEq.sum
      intro i hi
      split
      · exact Int.ModEq.refl _
      next hh =>
        exact h0 i (by have := mem_range.mp hi;omega)
          (fun j hj he => hh (mem_image.mpr ⟨j,mem_range.mpr hj,he.symm⟩))
    rw [← sum_filter,show (range (r+1)).filter (fun i => i ∈ S)=S by
      ext i;rw [mem_filter];exact and_iff_right_of_imp (fun h => hs h)]
  apply hh.trans
  unfold S
  rw [sum_image (by
    intro a _ b _ h
    exact Nat.succ.inj ((Nat.mul_left_cancel hu) h)),Nat.cast_sum,mul_sum]
  exact Int.ModEq.sum fun j hj => h1 j (mem_range.mp hj)

lemma sum_weights {L : ℕ} (h : L=6 ∨ L=8) : ¬9 ∣ ∑ j ∈ range L, 840/(j+1) := by
  rcases h with rfl|rfl <;> decide
