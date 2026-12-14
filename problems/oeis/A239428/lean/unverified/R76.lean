import R75
namespace A239428.Near
open A239428.Grid
open Finset Filter
open Triple (order order_tends)
open scoped Classical

theorem falls_rare {A : ℝ} (ha : 0 < A) {D : ℕ} (hd : 0 < D) :
    ∀ᶠ N : ℕ in atTop, (falls A D N).card * saving (order N) ≤ 4*D*N := by
  let B := (2*D)^2
  let C := 4*A*B
  have hC : 0 < C := by unfold C B;positivity
  filter_upwards [rare hC B,order_tends.eventually (eventually_ge_atTop 1),
    (side_large.comp order_tends).eventually (eventually_ge_atTop (4*D)),
    eventually_gt_atTop 0] with N hr hk hs hn
  change 4*D ≤ side (order N) at hs
  let F := fun i => (restricted C B N i).image (·-i)
  let Z := Ioc (2*N-2*D) (2*N)
  have ht : falls A D N ⊆ Z ∪ (range (2*D)).biUnion F := by
    intro m hm
    by_cases h : m+2*D ≤ 2*N
    · obtain ⟨i,hi,he⟩ := offset ha hd hk hm h
      exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_range.mpr hi,
        mem_image.mpr ⟨m+i,he,Nat.add_sub_cancel m i⟩⟩)
    · have hu := mem_Ioc.mp (mem_filter.mp hm).1
      exact mem_union_left _ (mem_Ioc.mpr ⟨by omega,hu.2⟩)
  have h₀ : Z.card ≤ 2*D := by unfold Z; rw [Nat.card_Ioc];omega
  have h₁ (i) (hi : i ∈ range (2*D)) : (F i).card*saving (order N) ≤ N :=
    (Nat.mul_le_mul_right _ card_image_le).trans
      (hr i (by have := mem_range.mp hi;omega)).le
  have h₂ := sum_le_sum h₁
  rw [← sum_mul,sum_const,smul_eq_mul,card_range] at h₂
  have h₃ : saving (order N) ≤ N := by
    apply le_trans _ (Nat.pow_log_le_self 2 hn.ne')
    exact Nat.pow_le_pow_right (by decide)
      ((Nat.div_le_self _ 2).trans ((Nat.le_self_pow (by decide : 4 ≠ 0) _).trans (root_low hk)))
  have h₄ := (card_le_card ht).trans
    ((card_union_le ..).trans (Nat.add_le_add h₀ card_biUnion_le))
  linarith only [h₂,Nat.mul_le_mul_left (2*D) h₃,
    Nat.mul_le_mul_right (saving (order N)) h₄]
end A239428.Near
#print axioms A239428.Near.falls_rare
