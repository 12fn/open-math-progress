import R42
namespace A239428.Collision
open A239428.Sift A239428.Translates
open Finset

def cutoff (s : ℕ) := 256*s^3

theorem combined {s Y : ℕ} {U D : Finset ℕ} (hs : 1 ≤ s)
    (hu : U.card = s) (hd : D ⊆ primes (cutoff s) Y) (hd' : D ⊆ divisors U)
    (h : ∀ x ∈ U, ∀ y ∈ U, weight (cutoff s) Y (x-y) ≤ (2:ℝ)^(16*s)) :
    (∑ p ∈ D, 4/(p:ℝ)) ≤ 1/2 := by
  let A := fun z : ℕ × ℕ => primes (cutoff s) Y ∩ (z.1-z.2).primeFactors
  have hh : D ⊆ (U ×ˢ U).biUnion A := by
    intro p hp
    obtain ⟨z,hz,h⟩ := mem_biUnion.mp (hd' hp)
    exact mem_biUnion.mpr ⟨z,hz,mem_inter.mpr ⟨hd hp,h⟩⟩
  have hk : (0:ℝ) < cutoff s := by unfold cutoff; positivity
  apply le_of_mul_le_mul_left _ hk
  refine le_trans (mul_le_mul_of_nonneg_left (union_bound _ _ _ hh
    (fun p => 4/(p:ℝ)) (fun p => by positivity)) hk.le) ?_
  rw [mul_sum]
  have hu' (z) (hz : z ∈ U ×ˢ U) :
      (cutoff s : ℝ) * (∑ p ∈ A z, 4/(p:ℝ)) ≤ 128*s :=
    individual (h _ (mem_product.mp hz).1 _ (mem_product.mp hz).2)
  apply le_trans (sum_le_sum hu')
  rw [sum_const,card_product,hu,nsmul_eq_mul,cutoff]
  push_cast
  exact le_of_eq (by ring)

def exclude (B U : Finset ℕ) :=
  U ∪ ((U ×ˢ B).image (fun z => z.1+z.2) ∪ (U ×ˢ B).image (fun z => z.1-z.2))

theorem exclude_card (B U : Finset ℕ) :
    (exclude B U).card ≤ U.card*(1+2*B.card) := by
  unfold exclude
  apply le_trans (card_union_le ..)
  have hh := (card_union_le ((U ×ˢ B).image (fun z => z.1+z.2))
    ((U ×ˢ B).image (fun z => z.1-z.2))).trans (Nat.add_le_add card_image_le card_image_le)
  rw [card_product] at hh
  linarith only [hh]

theorem excluded {x y : ℕ} {B U : Finset ℕ} (hx : x ∉ exclude B U)
    (hy : y ∈ U) (hB : 0 ∉ B) : x-y ∉ B ∧ y-x ∉ B := by
  constructor
  · intro h
    have : y ≤ x := by by_contra! h';exact hB (by rwa [Nat.sub_eq_zero_of_le h'.le] at h)
    exact hx (mem_union_right _ (mem_union_left _
      (mem_image.mpr ⟨(y,x-y),mem_product.mpr ⟨hy,h⟩,by dsimp;omega⟩)))
  · intro h
    have : x ≤ y := by by_contra! h';exact hB (by rwa [Nat.sub_eq_zero_of_le h'.le] at h)
    exact hx (mem_union_right _ (mem_union_right _
      (mem_image.mpr ⟨(y,y-x),mem_product.mpr ⟨hy,h⟩,by dsimp;omega⟩)))
end A239428.Collision
