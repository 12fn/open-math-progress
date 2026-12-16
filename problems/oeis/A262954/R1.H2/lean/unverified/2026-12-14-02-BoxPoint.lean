import BoxAbel
namespace A262954.Window
open Finset Sift DivSum Mesh LogBound Bilinear MainWeight LowFreq
open Wide (shallow root_zero)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r Y Z g D x y : ℕ} {u v t z ε : ℝ}
open Wave (e e_add e_norm G G_bound G_period)
open Wide (sites tone grid height)
open Majority (Poly coord)
variable {P : ℕ}

def fee (k : ℕ) := 128*((k:ℝ)+1)*(1/2:ℝ)^k
theorem fee_nn (k : ℕ) : 0≤fee k := by unfold fee; positivity

def trail (P W k i a : ℕ) :=
   ∑ h ∈ highBand W P, box P W h^k * e (((i:ℝ)-a)*(h/(P:ℝ)))

theorem trail_arc (hP : 0<P) (hw : 0<W) (hk : 3≤k) (i a : ℕ) :
    ‖trail P W k i a‖ * dist P i a ≤ fee k*P := by
  rcases (highBand W P).eq_empty_or_nonempty with hh|hh
  · simpa [trail,hh] using mul_nonneg (fee_nn k) (Nat.cast_nonneg (α:=ℝ) P)
  have he := high_interval hP hw
  generalize (2*P-1)/W+1=x at he
  generalize P-(2*P-1)/W=z at he
  rw [he] at hh
  obtain ⟨w,hwz⟩ := hh
  obtain ⟨hw₁,hw₂⟩ := mem_Ico.mp hwz
  obtain ⟨y,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : z≠0)
  have hl : x≤y := by omega
  have ht := box_total hP hw hk he.symm.subset
  have hb := box_small hP hw (h:=y) (he.symm.subset (mem_Ico.mpr ⟨hl,Nat.lt_succ_self _⟩))
  rw [trail,he]
  apply (parts_le (fun h => box P W h ^ k) (fun h => e (((i:ℝ)-a)*(h/(P:ℝ))))
    hl (Nat.cast_nonneg _) (arc_bound hP i a x)).trans
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [norm_pow]
  apply (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hb k) ht).trans
  unfold fee loss
  linarith only [show (0:ℝ)≤(1/2:ℝ)^k by positivity]

theorem trail_small (hP : 0<P) (hw : 0<W) (hk : 3≤k) (i a : ℕ) :
    ‖trail P W k i a‖ ≤ fee k*(P/(W:ℝ)) := by
  apply (norm_sum_le ..).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (box_mass hP hw) (fee_nn k))
  rw [mul_sum]
  apply sum_le_sum
  intro h hh
  rw [_root_.norm_mul,e_norm,mul_one,norm_pow]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2≤k)
  rw [pow_add,mul_comm]
  refine mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (norm_nonneg _) (box_small hP hw hh) j).trans
    ?_) (by positivity)
  unfold fee
  rw [pow_add,← mul_assoc]
  apply le_mul_of_one_le_left (by positivity)
  push_cast
  linarith [Nat.cast_nonneg (α:=ℝ) j]

def kernelCap (W P i a : ℕ) := if dist P i a = 0 then 4/(W:ℝ)
    else min (4/(W:ℝ)) (2/(dist P i a:ℝ))

theorem cap_nn (W P i a : ℕ) : 0≤kernelCap W P i a := by
  unfold kernelCap; split <;> positivity

theorem trail_bound (hP : 0<P) (hw : 0<W) (hk : 3≤k) (i a : ℕ) :
    ‖trail P W k i a‖ ≤ fee k*kernelCap W P i a*P := by
  have hh := fee_nn k
  have he : ‖trail P W k i a‖ ≤ fee k*(4/(W:ℝ))*P := by
    apply (trail_small hP hw hk i a).trans
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hh
    field_simp; linarith
  unfold kernelCap
  split
  · exact he
  rename_i hd
  rw [mul_min_of_nonneg _ _ hh, min_mul_of_nonneg _ _ (by positivity)]
  refine le_min he ?_
  have hx : 0<(dist P i a:ℝ) := by positivity
  rw [← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ hx]
  apply (trail_arc hP hw hk i a).trans
  nlinarith [mul_nonneg hh (Nat.cast_nonneg (α:=ℝ) P)]

end
end A262954.Window
