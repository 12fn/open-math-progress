import D28
namespace A239428.Classes
open Finset Filter OMA.S_oeis_a239428 A239428.Sift A239428.Residues
open Real (log)
open scoped Classical


variable {A : Finset ℕ} {N K L Y q k p : ℕ} {R : ℕ → Finset ℕ} {c : ℝ}

theorem class_collisions (s : Setup A N K Y) (hq : 0 < q) (he : tax q ≤ 1/8) (hv : q ≤ Y)
    (hp : p ∈ primes K Y) (hu : ¬ p ∣ q) (hr : Avoid A R p) (a x : ℕ) :
    (((bucket A q a).filter (fun y => (x+y)%p ∈ collide R p)).card:ℝ) *
      (q*(factor K*log Y^2)) ≤ 128*(N:ℝ)/p := by
  let B := fun r => bucket (bucket A q a) p (back p r (x%p))
  have ht := (prime_info.mp hp).1.pos
  have hh : (bucket A q a).filter (fun y => (x+y)%p ∈ collide R p) ⊆
      (collide R p).biUnion B := by
    intro y h
    obtain ⟨h,h'⟩ := mem_filter.mp h
    exact mem_biUnion.mpr ⟨_,h',collide_fiber ht x _ (Nat.mod_lt _ ht) (mem_filter.mpr ⟨h,rfl⟩)⟩
  have hf := factor_pos K
  have hd : (collide R p).card ≤ 4 := card_image_le.trans (by rw [card_product,hr.1])
  have hc := (card_le_card hh).trans card_biUnion_le
  calc
    _ ≤ (∑ r ∈ collide R p, ((B r).card:ℝ))*(q*(factor K*log Y^2)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    _ ≤ ∑ _r ∈ collide R p, 32*(N:ℝ)/p := by
      rw [sum_mul]
      exact sum_le_sum fun r _ => double_bucket s hq he hv hp hu _ _
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      have hd' : ((collide R p).card:ℝ) ≤ 4 := by exact_mod_cast hd
      rw [show 128*(N:ℝ)/p = 4*(32*(N:ℝ)/p) by ring]
      exact mul_le_mul_of_nonneg_right hd' (by positivity)

noncomputable def cost (R : ℕ → Finset ℕ) (q L Y n : ℕ) :=
  ∑ p ∈ primes L Y \ q.primeFactors, if n%p ∈ collide R p then 4/(p:ℝ) else 0

theorem cost_nonneg (R : ℕ → Finset ℕ) (q L Y n : ℕ) : 0 ≤ cost R q L Y n := by
  apply sum_nonneg
  intro p hp
  split <;> positivity

theorem cost_cover (R : ℕ → Finset ℕ) (q L Y n : ℕ) :
    loss R L Y n ≤ cost R q L Y n + 2*tax q := by
  let f := fun p : ℕ => if n%p ∈ collide R p then 4/(p:ℝ) else 0
  have hs : primes L Y ⊆ (primes L Y \ q.primeFactors) ∪ q.primeFactors := by
    intro p hp
    by_cases h : p ∈ q.primeFactors
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hp,h⟩)
  apply le_trans (sum_le_sum_of_subset_of_nonneg (f := f) hs (by
    intro p _ _;unfold f;split <;> positivity))
  rw [sum_union (by exact sdiff_disjoint),tax,mul_sum]
  apply add_le_add le_rfl
  apply sum_le_sum
  intro p hp
  unfold f
  split
  · exact le_of_eq (by ring)
  · positivity

end A239428.Classes
