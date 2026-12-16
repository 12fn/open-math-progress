import J57
namespace A239428.Spread
open OMA.S_oeis_a239428 Finset Sift
open Triple (order)
open _root_.Nat hiding log
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C : ℕ} {A U : Finset ℕ}

theorem mean_price (hk : 3 ≤ k) (hx : (2^k)^40 ≤ X) (w : ℕ) :
    (∑ j ∈ range w, (large X (2^k) (j+1)).card)*k^2 ≤ 2400*X*w := by
  have ht := sum_le_sum (s:=range w) fun j _ => pair_price hk hx (Nat.succ_pos j)
  rw [← sum_mul,← mul_sum] at ht
  have hu := Collision.mean (by decide : 1 ≤ 8)
    (Nat.pow_le_pow_right (by decide : 0 < 2) hk : 8 ≤ 2^k) w
  have hv := ht.trans (mul_le_mul_of_nonneg_left hu (by positivity))
  rw [show (800:ℝ)*X*(w*3)=2400*X*w by ring] at hv
  exact_mod_cast hv

theorem padding (hx : (2^k)^40 ≤ X) : 2^k*k^2 ≤ X := by
  have ht : k ≤ 2^k := Nat.lt_two_pow_self.le
  calc
    _ ≤ 2^k*(2^k)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht _)
    _ = (2^k)^3 := (pow_succ' ..).symm
    _ ≤ _ := (Nat.pow_le_pow_right (by positivity) (by decide : 3 ≤ 40)).trans hx

theorem split_shift (X d Y : ℕ) :
    (shifts X d).card ≤ Y+(large X Y d).card := by
  have h : shifts X d ⊆ Ioc 0 Y ∪ large X Y d := by
    intro x hx
    have hp := (mem_primesLE.mp (mem_filter.mp hx).1).2
    rcases le_or_gt x Y with ht|ht
    · exact mem_union_left _ (mem_Ioc.mpr ⟨hp.pos,ht⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hx,ht⟩)
  simpa using (card_le_card h).trans (card_union_le ..)

theorem mean (hk : 3 ≤ k) (hx : (2^k)^40 ≤ X) (w : ℕ) :
    (∑ j ∈ range w, (shifts X (j+1)).card)*k^2 ≤ 2401*X*w := by
  have hs := sum_le_sum (s:=range w) fun j _ => split_shift X (j+1) (2^k)
  rw [sum_add_distrib,sum_const,card_range,smul_eq_mul] at hs
  have ht := Nat.mul_le_mul_right (k^2) hs
  rw [add_mul,mul_assoc] at ht
  linarith only [ht,Nat.mul_le_mul_left w (padding hx),mean_price hk hx w]

end
end A239428.Spread
