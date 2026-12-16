import PairDrops
namespace A262954.Wide
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
open Majority
open Wave (e e_add e_norm)
open Spectrum (bits)
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z : ℕ} {u v t z ε : ℝ}
theorem mass_identity (f : ℕ → ℝ) (h : a ≤ b) :
    (∑ d ∈ Icc a b, (f d - f (d+1))) = f a - f (b+1) := by
  have he := Finset.sum_Ico_sub f (h.trans (Nat.le_succ b))
  rw [show Ico a (b+1) = Icc a b by ext;simp] at he
  rw [← neg_inj,← sum_neg_distrib]
  simp only [neg_sub,he]

theorem mass_plus (ht : 2<T) (hr : R≤T^2) (m : ℕ) :
    (∑ d ∈ transition T, plusDrop T m d R) ≤ 2+peak m := by
  let l := start T 1
  have hh : l<2*T := (start_cut ht).2.2
  have he : transition T = insert l (Icc (l+1) (2*T)) := by
    ext d;unfold transition l;simp only [mem_insert,mem_Icc];unfold l at hh;omega
  rw [he,sum_insert (by simp)]
  have hu : (∑ d ∈ Icc (l+1) (2*T), plusDrop T m d R) =
      roll m (angle T R (l+1)) - roll m (angle T R (2*T+1)) := by
    rw [← mass_identity (fun d => roll m (angle T R d)) (show l+1 ≤ 2*T from hh)]
    exact sum_congr rfl fun d hd => by
      have hv := mem_Icc.mp hd
      rw [plusDrop,if_neg (by change d≠l;omega),dropAt]
  rw [hu,show plusDrop T m l R=2 by simp [plusDrop,l],add_le_add_iff_left]
  have h₁ := angle_in ht hr (show start T 1<l+1 from Nat.lt_succ_self _)
  rw [show angle T R (2*T+1) = 0 by simp [angle]]
  exact ((rising_roll m).lip le_rfl h₁.1 h₁.2).trans
    (mul_le_of_le_one_right (peak_nn m) (by simpa using h₁.2))

theorem mass_both (ht : 2<T) (hr : R≤T^2) (m : ℕ) :
    (∑ d ∈ transition T, (plusDrop T m d R + minusDrop T m d R)) ≤ 2+2*peak m := by
  have he : (∑ d ∈ transition T, (plusDrop T m d R - minusDrop T m d R)) = 2 := by
    unfold transition
    rw [sum_congr rfl (fun d hd => (paired ht (mem_Icc.mp hd).1 m R).symm)]
    rw [mass_identity (Majority.weight T m R) (start_cut ht).2.2.le,
      weight_stop m T R (2*T+1) (by omega),Majority.weight,if_pos (start_cut ht).1,sub_zero]
  rw [sum_sub_distrib] at he
  rw [sum_add_distrib]
  linarith only [he,mass_plus ht hr m]

end
end A262954.Wide
