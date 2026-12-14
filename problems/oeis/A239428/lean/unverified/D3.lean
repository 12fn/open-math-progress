import D2
namespace A239428.Triangle
open Finset Lag Edge Scale

theorem row {n h i : ℕ} (hn : n < h) (hi : i ≤ n/2) :
    (∑ k ∈ range (n/2+1), ((ordered k).card:ℤ)) ≤
      ∑ j ∈ range h, ((ordered (n-i-j)).card:ℤ) := by
  let I := range (n/2+1)
  let f := fun k => n-i-k
  have hf : I.image f ⊆ range h := by
    intro x hx
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
    rw [mem_range]
    unfold f
    omega
  have hinj : Set.InjOn f ↑I := by
    intro x hx y hy he
    have h₁ : x < n/2+1 := mem_range.mp hx
    have h₂ : y < n/2+1 := mem_range.mp hy
    unfold f at he
    omega
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hf (fun _ _ _ => by positivity))
  rw [sum_image hinj]
  apply le_of_eq
  apply sum_congr rfl
  intro k hk
  have := mem_range.mp hk
  rw [show n-i-f k=k by unfold f;omega]

theorem top {n h : ℕ} (hn : n < h) :
    (n/2+1:ℕ)*((good 0 (n/4)).card:ℤ)^2 ≤ T h n := by
  let j := Nat.log 2 (n/2)+1
  have hj : n/2 < 2^j := Nat.lt_pow_succ_log_self (by decide) _
  have hl := top_sum hj
  rw [Nat.div_div_eq_div_mul,show 2*2 = 4 by rfl,F,Nat.sub_eq_zero_of_le hj,
    show Icc 0 (n/2)=range (n/2+1) by ext; simp only [mem_Icc,mem_range];omega] at hl
  have he : ((good 0 (n/4)).card:ℤ)^2 ≤
      ∑ k ∈ range (n/2+1), ((ordered k).card:ℤ) := by exact_mod_cast hl
  rw [table]
  have hs : range (n/2+1) ⊆ range h := range_mono (by omega)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity))
  have ht := sum_le_sum (s := range (n/2+1)) (fun i hi =>
    he.trans (row hn (show i ≤ n/2 by have := mem_range.mp hi;omega)))
  simpa only [sum_const,card_range,nsmul_eq_mul] using ht

end A239428.Triangle
