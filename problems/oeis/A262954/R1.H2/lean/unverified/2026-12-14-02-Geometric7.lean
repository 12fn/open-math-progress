import Extract
namespace A262954.Wide
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
open Majority
open Wave (e e_add e_norm)
open Spectrum (bits)
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z : ℕ} {u v t z ε : ℝ}
theorem ratio_pos (n i : ℕ) : 0 ≤ (Local.ratio n 7 i:ℝ) := by
  unfold Local.ratio; positivity

theorem ratio_bound (n i j : ℕ) :
    (Local.ratio n 7 (4*j+i+1):ℝ) ≤ 4 / 7^(j+1) := by
  have hh := Local.root_bound (by decide : Nat.Prime 7) (by decide) n j
    (show 4*j+1≤4*j+i+1 by omega)
  unfold Local.ratio
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have ht := Nat.mul_le_mul_right (7^(j+1)) hh
  rw [mul_assoc,← pow_add,Nat.sub_add_cancel (by omega)] at ht
  exact_mod_cast ht

theorem ratio_block (n j k : ℕ) :
    (∑ i ∈ range (4*k), (Local.ratio n 7 (4*j+i+1):ℝ)) ≤ (8/3)/7^j := by
  induction k generalizing j with
  | zero => simp; positivity
  | succ k ih =>
    have h₁ : (∑ i ∈ range 4, (Local.ratio n 7 (4*j+i+1):ℝ)) ≤
        ∑ _i ∈ range 4, (4:ℝ)/7^(j+1) := sum_le_sum (fun i _ => ratio_bound ..)
    rw [Nat.mul_succ,add_comm (4*k),sum_range_add]
    simp_rw [show ∀ i,4*j+(4+i) = 4*(j+1)+i by intro;omega]
    apply (add_le_add h₁ (ih (j+1))).trans
    simp only [sum_const,card_range,nsmul_eq_mul,pow_succ]
    push_cast
    apply le_of_eq
    ring

theorem ratio_tail (n j k : ℕ) :
    (∑ i ∈ range k, (Local.ratio n 7 (4*j+i+1):ℝ)) ≤ (8/3)/7^j :=
  (sum_le_sum_of_subset_of_nonneg (range_mono (by omega : k ≤ 4*k))
    (fun i _ _ => ratio_pos n (4*j+i+1))).trans (ratio_block ..)

end
end A262954.Wide
