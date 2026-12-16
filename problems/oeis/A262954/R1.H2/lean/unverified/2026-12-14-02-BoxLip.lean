import BoxDecay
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

theorem box_step (hP : 0<P) (hw : 0<W) (h : ℕ) :
    ‖box P W (h+1) - box P W h‖ ≤ 8*W/(P:ℝ) := by
  rw [box,box,← sub_div,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity),mul_comm _ (W:ℝ)]
  unfold G
  rw [← sum_sub_distrib]
  apply LowFreq.range_norm
  intro i hi
  apply (Wave.e_lip ..).trans
  rw [show (i:ℝ)*(↑(h+1:ℕ)/P)-i*(h/(P:ℝ)) = i/(P:ℝ) by push_cast;ring,
    abs_of_nonneg (by positivity),← mul_div_assoc]
  have := hi.le
  gcongr

theorem pow_step {a b : ℂ} (ha : ‖a‖≤u) (hb : ‖b‖≤u) (j : ℕ) :
    ‖a^(j+1)-b^(j+1)‖ ≤ ‖a-b‖ * (j+1:ℝ) * u^j := by
  have hu := (norm_nonneg _).trans ha
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show a^(j+1+1)-b^(j+1+1)=(a^(j+1)-b^(j+1))*a + b^(j+1)*(a-b) by ring]
    apply (norm_add_le ..).trans
    rw [_root_.norm_mul,_root_.norm_mul,norm_pow]
    apply (add_le_add (mul_le_mul ih ha (norm_nonneg _) (by positivity))
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hb _) (norm_nonneg _))).trans_eq
    push_cast;ring

def loss (k : ℕ) := 64*(k:ℝ)*(1/2:ℝ)^k
theorem loss_nn (k : ℕ) : 0≤loss k := by unfold loss; positivity

theorem box_var (hP : 0<P) (hw : 0<W) (hk : 3≤k)
    (h₁ : h ∈ highBand W P) (h₂ : h+1 ∈ highBand W P) :
    ‖box P W (h+1)^k - box P W h^k‖ ≤
      loss k*(W/(P:ℝ))*(‖box P W (h+1)‖^2+‖box P W h‖^2) := by
  let a := box P W (h+1)
  let b := box P W h
  let m := max ‖a‖ ‖b‖
  have hm : m ≤ 1/2 := max_le (box_small hP hw h₂) (box_small hP hw h₁)
  have hm' : 0 ≤ m := (norm_nonneg a).trans (le_max_left ..)
  have he : m^2 ≤ ‖a‖^2+‖b‖^2 := by
    unfold m
    rcases le_total ‖a‖ ‖b‖ with h|h
    · rw [max_eq_right h]; exact le_add_of_nonneg_left (by positivity)
    rw [max_eq_left h];exact le_add_of_nonneg_right (by positivity)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show 3+j=j+2+1 by omega]
  apply (pow_step (a:=a) (b:=b) (le_max_left ..) (le_max_right ..) (j+2)).trans
  rw [pow_add]
  apply (mul_le_mul (mul_le_mul_of_nonneg_right (box_step hP hw h) (by positivity))
    (mul_le_mul (pow_le_pow_left₀ hm' hm j) he (by positivity) (by positivity))
    (by positivity) (by positivity)).trans_eq
  unfold loss a b
  push_cast;ring

end
end A262954.Window
