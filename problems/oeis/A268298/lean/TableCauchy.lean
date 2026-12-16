import TableMean
open Finset OMA.S_oeis_a268298
namespace A268298

lemma weighted_card (U : Finset ℕ) (W : ℕ → ℝ) (hw : ∀ n, 0 < W n) :
    (U.card:ℝ)^2 ≤ (∑ n ∈ U, W n)*(∑ n ∈ U, (W n)⁻¹) := by
  have h := sum_mul_sq_le_sq_mul_sq U (fun i => Real.sqrt (W i))
    (fun i => Real.sqrt (W i)⁻¹)
  have h1 (i : ℕ) : Real.sqrt (W i) * Real.sqrt (W i)⁻¹ = 1 := by
    rw [Real.sqrt_inv,mul_inv_cancel₀ (Real.sqrt_pos.2 (hw i)).ne']
  simp only [h1,Real.sq_sqrt (hw _).le,Real.sq_sqrt (inv_nonneg.mpr (hw _).le),
    sum_const,nsmul_eq_mul,mul_one] at h
  exact h

lemma weighted_image {α : Type*} (U : Finset α) (f : α → ℕ) (W : ℕ → ℝ) (hw : ∀ n, 0 ≤ W n) :
    ∑ n ∈ U.image f, W n ≤ ∑ i ∈ U, W (f i) := by
  rw [← sum_fiberwise_of_maps_to (g:=f) (t:=U.image f) (fun i hi => mem_image_of_mem f hi)]
  apply sum_le_sum
  intro n hn
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
  exact single_le_sum (f:=fun x => W (f x)) (fun j _ => hw (f j)) (mem_filter.mpr ⟨hi,rfl⟩)

def tableEntries (B : ℕ) := (range B ×ˢ range B).image (fun z => z.1*z.2)

lemma tableEntries_sub (B : ℕ) : tableEntries B ⊆ range (B^2) := by
  intro n hn
  obtain ⟨⟨x,y⟩,h,rfl⟩ := mem_image.mp hn
  obtain ⟨hx,hy⟩ := mem_product.mp h
  rw [sq]
  exact mem_range.mpr (Nat.mul_lt_mul_of_lt_of_lt (mem_range.mp hx) (mem_range.mp hy))

lemma tableEntries_weighted (B : ℕ) (W : ℕ → ℝ) (hw : ∀ n, 0 < W n) :
    ((tableEntries B).card:ℝ)^2 ≤
      (∑ n ∈ range (B^2), W n) * (∑ z ∈ range B ×ˢ range B, (W (z.1*z.2))⁻¹) := by
  apply (weighted_card _ _ hw).trans
  apply mul_le_mul
  · exact sum_le_sum_of_subset_of_nonneg (tableEntries_sub B) (fun x _ _ => (hw x).le)
  · exact weighted_image _ _ (fun n => (W n)⁻¹) (fun n => inv_nonneg.mpr (hw n).le)
  · exact sum_nonneg (fun n _ => inv_nonneg.mpr (hw n).le)
  exact sum_nonneg (fun n _ => (hw n).le)
#print axioms tableEntries_weighted
