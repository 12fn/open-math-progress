import DoubleAbel
namespace A262954.Wide
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
open Majority
open Wave (e e_add e_norm)
open Spectrum (bits)
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z : ℕ} {u v t z ε : ℝ}
theorem cost_upper (n : ℕ) : cost n ≤ 20*Real.sqrt (bits n) := by
  have hb : (1:ℝ) ≤ bits n := by exact_mod_cast (show 1≤bits n by unfold bits;omega)
  have hh : (0:ℝ)≤bits n := by positivity
  have hr := Real.sq_sqrt hh
  have hp := peak_bound (12*bits n)
  push_cast at hp
  have hl : 1 ≤ Real.sqrt (bits n) := by nlinarith only [hr,hb,Real.sqrt_nonneg (bits n)]
  have he : peak (12*bits n) ≤ 9*Real.sqrt (bits n) := by nlinarith only [hl,hp,hr,hb]
  unfold cost
  linarith only [he,hl]

theorem measure_floor (hn : 40000000<n) (hr : r<height n) (he : 0≤ε) (hf : rectangles n ε) :
    -(20*Real.sqrt (bits n)*ε) ≤ measure n r (oscillatory n) := by
  apply smear_lower (grid_pos n) (by rw [zero_add,total])
  intro b hb
  have h := rect_bound hn hr he hf b (b+length n) (by omega) hb
  rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left] at h
  exact (neg_le_neg (mul_le_mul_of_nonneg_right (cost_upper n) he)).trans (abs_le.mp h).1

def targetSum (n : ℕ) (u : ℝ) := height n*u / (17280*Real.sqrt (bits n))

def surge (n : ℕ) (u : ℝ) := ∃ d ∈ transition (spanT n), ∃ a b, a<b ∧ b≤height n ∧
   targetSum n u < |∑ i ∈ Ico a b, front n i d|

theorem target_nn (n : ℕ) (hu : 0≤u) : 0 ≤ targetSum n u := by unfold targetSum;positivity

theorem detect (hn : 40000000<n) (hf : ¬GoalAt n) (hu : 0≤u)
    (ht : 3456 < (↑(8*n+1:ℕ):ℝ)*length n*u)
    (hm : ∀ i<height n, u ≤ (model n i).re) : surge n u := by
  by_contra hs
  unfold surge at hs
  push Not at hs
  have he := target_nn n hu
  have h : rectangles n (targetSum n u) := by
    intro d hd a b ha hb
    rcases ha.eq_or_lt with rfl | hl
    · simpa using he
    exact hs d hd a b hl hb
  obtain ⟨r,hr,_,h₁⟩ := defeat hn hf hu hm
  have h₂ := (measure_floor hn hr he h).trans h₁
  have hp : 0<bits n := by unfold bits;omega
  have hs' : 0<Real.sqrt (bits n) := by positivity
  have hh : 20*Real.sqrt (bits n)*targetSum n u = height n*u/864 := by
    unfold targetSum
    field_simp
    <;> ring
  rw [hh] at h₂
  have h₃ := mul_le_mul_of_nonneg_right (show (height n:ℝ)≤2*length n by
    exact_mod_cast length_large n) hu
  have h₄ : 8/(↑(8*n+1:ℕ):ℝ)<length n*u/432 := by
    rw [div_lt_iff₀ (by positivity)];linarith only [ht]
  linarith only [h₂,h₃,h₄]

end
end A262954.Wide
