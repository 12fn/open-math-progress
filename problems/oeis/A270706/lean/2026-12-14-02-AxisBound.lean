import Space
import Short
namespace A270706
namespace Curve
open Finset
noncomputable section

lemma sparse {σ : ℤ} {n X L : ℕ} {s : Finset ℕ} (hs : σ = 1 ∨ σ = -1)
    (hn : 3*X^4 ≤ n) (hl : 10*L^6 ≤ X) (ha : s ⊆ axial n X σ)
    (hc : ∀ i ∈ s, ∀ j ∈ s, j-i < L) : s.card ≤ 3 := by
  by_contra! h
  let g := s.orderEmbOfFin (rfl : s.card=s.card)
  let f (i : Fin 4) := g ⟨i.val,by omega⟩
  have mem (i : Fin 4) : f i ∈ s := s.orderEmbOfFin_mem rfl _
  have lt (i j : Fin 4) (h : i<j) : f i < f j := g.strictMono h
  choose p he hp using fun i => lift_point hs hn (ha (mem i))
  have h1 := lt 0 1 (by decide)
  have h2 := lt 1 2 (by decide)
  have h3 := lt 2 3 (by decide)
  have h4 : f 3 < L+f 0 := by have := hc _ (mem 0) _ (mem 3); omega
  apply spacing (L := (L:ℝ)) (p 0) (p 1) (p 2) (p 3) (by rcases hs with rfl|rfl <;> norm_num) (hp 0) (hp 1) (hp 2) (hp 3)
  · rw [he,he]; gcongr
  · rw [he,he]; gcongr
  · rw [he,he]; gcongr
  · rw [he,he]; linarith [show (f 3:ℝ) < L+(f 0:ℝ) by exact_mod_cast h4]
  · exact_mod_cast hl

theorem axial_bound {σ : ℤ} {n X L : ℕ} (hs : σ = 1 ∨ σ = -1)
    (hn : 3*X^4 ≤ n) (hl : 10*L^6 ≤ X) (hL : 0 < L) :
    (axial n X σ).card ≤ 3*(X/L+1) := by
  rw [←card_range (X/L+1)]
  apply card_le_mul_card_image_of_maps_to (f := fun i => i/L)
  · intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (mem_range.mp (mem_filter.mp hi).1).le))
  · intro k _
    apply sparse hs hn hl (filter_subset ..)
    intro i hi j hj
    have ei := (mem_filter.mp hi).2
    have ej := (mem_filter.mp hj).2
    have hi' := Nat.div_add_mod i L
    have hj' := Nat.div_add_mod j L
    rw [ei] at hi'
    rw [ej] at hj'
    have := Nat.mod_lt j hL
    omega

def start (σ : ℤ) (X : ℕ) : ℤ := if σ = 1 then 0 else -(X:ℤ)-1

lemma loc_mem {σ : ℤ} (hs : σ = 1 ∨ σ = -1) (X : ℕ) (x : ℤ) :
    x ∈ pointsIn (start σ X) X ↔ ∃ i ∈ range X, loc σ i = x := by
  simp only [pointsIn,mem_image,mem_range,loc,start]
  rcases hs with rfl|rfl
  · simp
  · simp only [show (-1:ℤ) ≠ 1 by decide,if_false,neg_one_mul]
    constructor <;> rintro ⟨i,hi,rfl⟩ <;> exact ⟨X-1-i,by omega,by omega⟩

lemma loc_image {σ : ℤ} (hs : σ = 1 ∨ σ = -1) (X : ℕ) :
    pointsIn (start σ X) X = (range X).image (loc σ) := by
  ext; rw [loc_mem hs,mem_image]

lemma axis_sum {σ : ℤ} (hs : σ = 1 ∨ σ = -1) (n X : ℕ) :
    ∑ x ∈ pointsIn (start σ X) X, axisCount (shift n x).toNat =
      ((axial n X σ).card:ℤ) := by
  rw [loc_image hs,sum_image,axial,card_filter,Nat.cast_sum]
  · refine sum_congr rfl fun i hi => ?_
    change axisCount (rawY n σ i) = _
    simp [axisCount]
  · intro i _ j _ h
    rcases hs with rfl|rfl <;> simp [loc] at h <;> omega

end
end Curve
end A270706
