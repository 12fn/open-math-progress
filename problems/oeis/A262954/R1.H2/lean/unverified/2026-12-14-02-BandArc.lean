import Lifting
namespace A262954.Window
open Finset Sift DivSum Mesh LogBound Bilinear MainWeight LowFreq
open Wide (shallow root_zero)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r Y Z g D x y : ℕ} {u v t z ε : ℝ}
open Wave (e e_add e_norm G G_bound G_period)
open Wide (sites tone grid height)
variable {P : ℕ}

theorem dist_half (hP : 0<P) (i a : ℕ) : 2*dist P i a ≤ P := by
  have h₁ := Int.le_bmod (x:=(i:ℤ)-a) hP
  have h₂ := Int.bmod_le (x:=(i:ℤ)-a) hP
  unfold dist center;omega

theorem arc_bound (hP : 0<P) (i a x y : ℕ) :
    ‖∑ h ∈ Ico x y, e (((i:ℝ)-a)*(h/(P:ℝ)))‖ * dist P i a ≤ P := by
  let t := ((i:ℝ)-a)/P
  have he : ∑ h ∈ Ico x y, e (((i:ℝ)-a)*(h/(P:ℝ))) = e (x*t)*G (y-x) t := by
    rw [sum_Ico_eq_sum_range,G,mul_sum]
    refine sum_congr rfl fun h _ => ?_
    rw [← e_add,Nat.cast_add]
    unfold t
    congr 1;ring
  rw [he,_root_.norm_mul,e_norm,one_mul]
  have ht : t = (↑((i:ℤ)-a):ℝ)/P := by simp [t]
  rw [ht,G_period hP]
  let z := center P i a
  have hd : (dist P i a:ℝ)=|(z:ℝ)| := by
    unfold dist z
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  have hu : 2*|(z:ℝ)/P| ≤ 1 := by
    rw [abs_div,Nat.abs_cast,← hd,← mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast dist_half hP i a
  have hv := G_bound (y-x) hu
  rw [abs_div,Nat.abs_cast,← hd,← mul_div_assoc,div_le_iff₀ (by positivity),one_mul] at hv
  exact hv

def amount (W P i a : ℕ) :=
  ‖∑ h ∈ band P W, e (((i:ℝ)-a)*(h/(P:ℝ)))‖ / (P:ℝ)

theorem amount_nn (W P i a : ℕ) : 0≤amount W P i a := by unfold amount;positivity

theorem amount_all (hP : 0<P) (hw : 0<W) (i a : ℕ) : amount W P i a ≤ 4/(W:ℝ) := by
  rw [amount,div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_trans _ (show ((band P W).card:ℝ)*W ≤ 4*P by exact_mod_cast band_size hw P)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (norm_sum_le ..).trans (by simp)

theorem amount_dist (hP : 0<P) (hw : 0<W) (hi : L≤dist P i a) (hl : 0<L) :
    amount W P i a ≤ 2/(L:ℝ) := by
  rw [amount,div_le_div_iff₀ (by positivity) (by positivity),band_union hP hw,
    sum_union (band_disjoint P W)]
  apply (mul_le_mul (norm_add_le ..) (Nat.cast_le.mpr hi) (by positivity) (by positivity)).trans
  rw [add_mul,two_mul]
  exact add_le_add (arc_bound hP i a _ _) (arc_bound hP i a _ _)

end
end A262954.Window
