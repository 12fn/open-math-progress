import Increment
namespace A262954.Wide
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
open Majority
open Wave (e e_add e_norm)
open Spectrum (bits)
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z : ℕ} {u v t z ε : ℝ}
def angle (T R d : ℕ) := if d≤2*T then Majority.pos T R d else 0

theorem start_cut (ht : 2<T) : 2*start T 1<T ∧ T≤2*(start T 1+1) ∧ start T 1<2*T := by
  unfold start;omega

theorem angle_in (ht : 2<T) (hr : R≤T^2) (hd : start T 1 < d) :
    0 ≤ angle T R d ∧ angle T R d ≤ 1 := by
  have := start_cut ht
  rw [angle];split
  · exact pos_in (by omega) hr (by omega) (by assumption)
  norm_num

theorem angle_anti (ht : 2<T) (hr : R≤T^2) (hd : start T 1 < d) :
    angle T R (d+1) ≤ angle T R d := by
  by_cases h : d+1≤2*T
  · have hp := (start_pos T 1).trans hd
    unfold angle Majority.pos
    rw [if_pos h,if_pos (show d≤2*T by omega)]
    gcongr <;> first | positivity | omega
  rw [angle,if_neg h]
  exact (angle_in ht hr hd).1

theorem angle_mono (hu : U≤R) (T d : ℕ) :
    angle T U d ≤ angle T R d := by
  unfold angle Majority.pos
  split
  · gcongr
  exact le_rfl

theorem angle_gap (ht : 2<T) (hu : U≤R) (hd : start T 1 < d) :
    angle T U d - angle T U (d+1) ≤ angle T R d - angle T R (d+1) := by
  by_cases h : d+1≤2*T
  · have hp := (start_pos T 1).trans hd
    have hv : ((R:ℝ)-U)/(↑(d+1:ℕ):ℝ) ≤ ((R:ℝ)-U)/d := by
      have h' : (U:ℝ)≤R := by exact_mod_cast hu
      gcongr <;> first | positivity | omega | linarith
    have hh := div_le_div_of_nonneg_right hv (by positivity : (0:ℝ)≤2*T)
    rw [sub_div,sub_div (R:ℝ) _ (d:ℝ)] at hh
    unfold angle Majority.pos
    rw [if_pos h,if_pos h,if_pos (show d≤2*T by omega),if_pos (show d≤2*T by omega)]
    simp only [sub_div] at *
    linarith only [hh]
  rw [show angle T U (d+1)=0 by simp [angle,h], show angle T R (d+1)=0 by simp [angle,h]]
  exact sub_le_sub (angle_mono hu T d) le_rfl

theorem vote_zero (m : ℕ) : vote m 0 = 0 := by
  rw [vote_tail]
  simp [Majority.term]

theorem as_vote (ht : 2<T) (hd : start T 1 < d) (R m : ℕ) :
    Majority.weight T m R d = vote m (angle T R d) := by
  have := start_cut ht
  rw [Majority.weight,if_neg (by omega),angle]
  split
  · rfl
  exact (vote_zero _).symm

end
end A262954.Wide
