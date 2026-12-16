import Collide
namespace A282161.Box
open Finset

lemma fixed {S : Finset Two} {R L g x y : ℕ} (hg : 0<g)
    (hS : ∀ v ∈ S, fits R L v.1 ∧ fits R L v.2 ∧ W v.1 = W v.2 ∧ G v=g ∧
      first v=x ∧ second v=y) : S.card ≤ 2*(L/g*(5*L+1)) := by
  apply both_sides S hg A B U V (6*((y:ℤ)^4-x^4))
  · intro v hv
    obtain ⟨h₁,h₂,h₃,h₄,rfl,rfl⟩ := hS v hv
    obtain ⟨a,b,c,d,e,f⟩ := limits v h₁ h₂
    exact ⟨h₄,a,b,c,d,e,f,equation v h₃⟩
  intro i hi j hj
  obtain ⟨-,-,-,-,h₁,h₂⟩ := hS _ hi
  obtain ⟨-,-,-,-,h₃,h₄⟩ := hS _ hj
  exact recover (h₁.trans h₃.symm) (h₂.trans h₄.symm)

lemma per_second {S : Finset Two} {R L g y d : ℕ} (hg : 0<g)
    (hd : 0<d) (hdR : d ≤ R) (hgd : 6*d^10 ≤ g ∨ d=1)
    (hS : ∀ v ∈ S, fits R L v.1 ∧ fits R L v.2 ∧ W v.1 = W v.2 ∧ G v=g ∧
      second v=y) :
    S.card ≤ 2*(L/g*(5*L+1))*(8*R/d) := by
  have hs : (S.image first).card ≤ 8*R/d := by
    rw [Nat.le_div_iff_mul_le hd]
    apply roots_count hd hdR hgd (t:=y)
    intro x h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    obtain ⟨h₁,-,he,rfl,rfl⟩ := hS v hv
    exact ⟨allowed _ he,h₁.1⟩
  refine le_trans ?_ (Nat.mul_le_mul_left _ hs)
  apply card_le_mul_card_image
  intro x _
  apply fixed (R:=R) (x:=x) (y:=y) hg
  intro v hv
  obtain ⟨hv,hx⟩ := mem_filter.mp hv
  obtain ⟨h₁,h₂,h₃,h₄,hy⟩ := hS v hv
  exact ⟨h₁,h₂,h₃,h₄,hx,hy⟩

lemma per_divisor {S : Finset Two} {R L g d : ℕ} (hg : 0<g)
    (hd : 0<d) (hdR : d ≤ R) (hgd : 6*d^10 ≤ g ∨ d=1)
    (hS : ∀ v ∈ S, fits R L v.1 ∧ fits R L v.2 ∧ W v.1 = W v.2 ∧ G v=g) :
    S.card*g*d ≤ 16*L*(5*L+1)*R^2 := by
  have hs : S.card ≤ 2*(L/g*(5*L+1))*(8*R/d)*(range R).card := by
    apply card_le_mul_card_image_of_maps_to (f:=second)
    · intro v hv
      exact mem_range.mpr (hS v hv).2.1.1
    intro y _
    apply per_second hg hd hdR hgd (y:=y)
    intro v hv
    obtain ⟨hv,hy⟩ := mem_filter.mp hv
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hS v hv
    exact ⟨h₁,h₂,h₃,h₄,hy⟩
  rw [card_range] at hs
  calc
    _ ≤ 2*(L/g*(5*L+1))*(8*R/d)*R*g*d := by gcongr
    _ = 2*(L/g*g)*(5*L+1)*(8*R/d*d)*R := by ring
    _ ≤ 2*L*(5*L+1)*(8*R)*R := by
      have h₁ := Nat.div_mul_le_self L g
      have h₂ := Nat.div_mul_le_self (8*R) d
      gcongr
    _ = _ := by ring

def collisions (S : Finset Triple) := (S ×ˢ S).filter (fun v => W v.1=W v.2)

lemma energy {S : Finset Triple} {R L : ℕ} (hr : 0<R) (hl : L ≤ R^10)
    (hS : ∀ v ∈ S, fits R L v) :
    (collisions S).card ≤ S.card+2053*(16*L*(5*L+1)*R^2) := by
  have h₀ : ∀ v ∈ collisions S, v.1 ∈ S ∧ fits R L v.1 ∧ fits R L v.2 ∧ W v.1=W v.2 := by
    intro v hv
    obtain ⟨h,he⟩ := mem_filter.mp hv
    obtain ⟨h₁,h₂⟩ := mem_product.mp h
    exact ⟨h₁,hS _ h₁,hS _ h₂,he⟩
  rw [← card_filter_add_card_filter_not (s:=collisions S) (fun v => G v=0)]
  apply Nat.add_le_add
  · apply card_le_card_of_injOn Prod.fst
    · exact fun i hi => (h₀ i (mem_filter.mp hi).1).1
    intro i hi j hj e
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    exact Prod.ext e (((diag i (h₀ _ hi).2.2.2 hi').symm.trans e).trans (diag j (h₀ _ hj).2.2.2 hj'))
  let E := (collisions S).filter fun v => ¬G v=0
  have hE : Set.MapsTo G (↑E) (↑(Ico 1 (L+1))) := by
    intro v hv
    obtain ⟨hv,hne⟩ := mem_filter.mp hv
    obtain ⟨-,h₁,h₂,-⟩ := h₀ v hv
    exact mem_Ico.mpr ⟨by omega,Nat.lt_succ_of_le (gcd_bound v h₁ h₂)⟩
  rw [card_eq_sum_card_fiberwise hE]
  apply total_divisors
  intro g hgl hg d hd hgd
  have hdR : d ≤ R := by
    rcases hgd with h|rfl
    · by_contra! e
      have : R^10<d^10 := by gcongr
      omega
    omega
  apply per_divisor hg hd hdR hgd
  intro v hv
  obtain ⟨hv,hgv⟩ := mem_filter.mp hv
  obtain ⟨-,h₁,h₂,he⟩ := h₀ v (mem_filter.mp hv).1
  exact ⟨h₁,h₂,he,hgv⟩

end A282161.Box
