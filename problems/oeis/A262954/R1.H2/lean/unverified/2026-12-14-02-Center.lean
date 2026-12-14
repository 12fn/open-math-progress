import Vote
namespace A262954.Majority
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r : ℕ} {u v t z ε : ℝ}

def pos (T R d : ℕ) : ℝ := (1+((R:ℝ)/d-d)/(2*T))/2
def weight (T m R d : ℕ) : ℝ :=
  if 2*d<T then 2 else if d≤2*T then vote m (pos T R d) else 0

theorem pos_pair (hp : 0<d) (hr : 0<r) (T : ℕ) :
    pos T (d*r) r = 1-pos T (d*r) d := by
  unfold pos
  rw [Nat.cast_mul,mul_div_cancel_right₀ _ (by positivity),
    mul_div_cancel_left₀ _ (by positivity)]
  ring

theorem small (ht : 0<T) (hl : 3*T^2 ≤ 4*(d*r)) (hd : 2*d<T) (m : ℕ) :
    |weight T m (d*r) d + weight T m (d*r) r - 2| ≤ 2*(3/4:ℝ)^m := by
  have hh : 3*T < 2*r := by
    by_contra! hh
    have : 4*(d*r) < 3*T^2 := by
      nlinarith only [Nat.mul_le_mul_left (2*d) hh,Nat.mul_lt_mul_of_pos_right hd (by omega : 0<3*T)]
    omega
  rw [weight,weight,if_pos hd,if_neg (by omega : ¬2*r<T),add_comm,add_sub_cancel_right]
  split
  · rename_i h
    have he : pos T (d*r) r = (1+((d:ℝ)-r)/(2*T))/2 := by
      rw [pos,Nat.cast_mul,mul_div_cancel_right₀ _ (by have : 0<r := (by omega);positivity)]
    have h₁ : 0 ≤ pos T (d*r) r := by
      rw [he]
      apply div_nonneg _ (by norm_num)
      rw [← neg_le_iff_add_nonneg,← neg_div,div_le_iff₀ (by positivity)]
      linarith only [show (r:ℝ) ≤ 2*T by exact_mod_cast h,Nat.cast_nonneg (α:=ℝ) d]
    have h₂ : pos T (d*r) r ≤ 1/4 := by
      rw [he,div_le_iff₀ (by positivity),← le_sub_iff_add_le',div_le_iff₀ (by positivity)]
      linarith only [show 2*(d:ℝ)<T by exact_mod_cast hd,show 3*(T:ℝ)<2*r by exact_mod_cast hh]
    have h₃ := vote_small h₁ h₂ m
    rw [abs_of_nonneg h₃.1]
    exact h₃.2
  · rw [abs_zero]
    positivity

theorem pair (ht : 0<T) (hl : 3*T^2 ≤ 4*(d*r)) (hu : d*r ≤ T^2) (m : ℕ) :
    |weight T m (d*r) d + weight T m (d*r) r - 2| ≤ 2*(3/4:ℝ)^m := by
  by_cases hd : 2*d<T
  · exact small ht hl hd m
  by_cases hr : 2*r<T
  · rw [mul_comm d r,add_comm]
    exact small ht (by rwa [mul_comm r d]) hr m
  have hd' : d≤2*T := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_left d (show T≤2*r by omega)]
  have hr' : r≤2*T := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_left r (show T≤2*d by omega)]
  rw [weight,weight,if_neg hd,if_neg hr,if_pos hd',if_pos hr',
    pos_pair (by omega) (by omega),complementary,sub_self,abs_zero]
  positivity

end
end A262954.Majority
