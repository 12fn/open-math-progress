import R5ax
open OMA.S_oeis_a262954
namespace A262954
namespace Formula
open Finset Sift SplitSieve Linear
open RedLog (pool mem_pool rate)
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M N U V : ℕ} {S T d : Finset ℕ}
variable {x y z u v t c W A η : ℝ} {h : Bool} {f : ℕ → ℝ}
variable {F : Pattern} {r₁ r₂ E₁ E₂ : ℝ}
open Linear (level)
variable {J : ℕ} {L : LocalWeights}
open Progressions (Plan Can Test reach initial factor quota prediction)

open Progressions (volume_hit volume_compare volume_same rate_le reach_div)
open Moments (seen signed rate_pos)
open Straight (w)
variable {C E : Finset (Finset ℕ)} {b₀ b₁ : ℕ → ℝ}
open Progressions (line compound load load_nn prediction_nn)
open Progressions (select Fair unit_fair)

def err (n H : ℕ) (d : Finset ℕ) := residue n H (fun _ => 1) H d

theorem ok_err (hw : (2*H)^4 ≤ n) (hd : d ⊆ primes N) (ha : (modulus d:ℝ) ≤ A) :
    |err n H d| ≤ A * w (rate n) d :=
  fair_bound hw (unit_fair H N ((Nat.cast_nonneg _).trans ha)) hd ha

theorem err_full (hw : (2*H)^4 ≤ n) (hc : OK N A C) (ha : 0 ≤ A) :
    ∑ d ∈ C, |err n H d| ≤ A * B N := by
  apply (sum_le_sum fun d hd => ok_err hw (hc d hd).1 (hc d hd).2).trans
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (mass_le hc n) ha

theorem signed_error (n H : ℕ) (C : Finset (Finset ℕ)) :
    total C n H (fun _ => 1) - (H:ℝ)*poly C (rate n) =
      ∑ d ∈ C, (-1:ℝ)^d.card * err n H d := by
  simp only [total,poly,signed,err,residue,mul_one,one_mul,mul_sub,mul_sum,sum_sub_distrib]
  rw [sum_comm (s:=range H)]
  simp only [mul_left_comm (H:ℝ)]

theorem center_base (hw : (2*H)^4 ≤ n) (hc : OK N A C) (ha : 0 ≤ A) :
    |total C n H (fun _ => 1) - (H:ℝ)*poly C (rate n)| ≤ A * B N := by
  rw [signed_error]
  apply (abs_sum_le_sum_abs ..).trans
  simpa only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul] using err_full hw hc ha

def rise (C : Finset (Finset ℕ)) (n H N U : ℕ) :=
  ∑ i ∈ range H, poly C (seen n i) * ∑ p ∈ pool N U, (seen n i p - rate n p)

theorem rise_eq (C : Finset (Finset ℕ)) (n H N U : ℕ) :
    rise C n H N U =
      total C n H (fun i => uses n i (pool N U)) -
      total C n H (fun _ => 1) * ∑ p ∈ pool N U, rate n p := by
  simp only [rise,total,uses,sum_sub_distrib,mul_sub,mul_one,sum_mul]

theorem rise_sum (C : Finset (Finset ℕ)) (n H N V X : ℕ) :
    (rise C n H N V + rise C n H N X)/2 =
    (gap C n H N V + gap C n H N X)/2 -
    (total C n H (fun _ => 1) - (H:ℝ)*poly C (rate n))*prediction n N V X := by
  rw [rise_eq,rise_eq,gap,gap,prediction]
  ring


theorem room_size (g₀ : Test n H Y J N V X W) :
    reach Y W * B N ≤ 0.001*(H:ℝ)*volume n N := by
  have hh := mul_le_mul_of_nonneg_right g₀.room (volume_pos n N).le
  have ha := mul_le_mul_of_nonneg_left (volume_lower n N)
    (mul_pos (mul_pos (Progressions.initial_pos Y) (Real.exp_pos W)) (B_pos N)).le
  change reach Y W * B N * 1 ≤ _ at ha
  unfold reach at *
  linarith only [hh,ha]

theorem total_err (hc : Chosen Y J N W C) (g₀ : Test n H Y J N V X W) :
    |total C n H (fun _ => 1) - (H:ℝ)*poly C (rate n)| ≤ 0.001*(H:ℝ)*volume n N :=
  (center_base g₀.fits hc.sizes
    (mul_pos (Progressions.initial_pos Y) (Real.exp_pos W)).le).trans (room_size g₀)

theorem rise_forced (hc : Chosen Y J N W C) (g₀ : Test n H Y J N V X W)
    (hf : ¬GoalAt n) :
    0.00038*(H:ℝ)*volume n N ≤ (rise C n H N V + rise C n H N X)/2 := by
  rw [rise_sum]
  have he := mul_le_mul (abs_le.mp (total_err hc g₀)).2 g₀.small (prediction_nn ..)
    (mul_nonneg (by positivity) (volume_pos ..).le)
  linarith only [he,large_gap hc g₀ hf,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) H) (volume_pos n N).le]

theorem one_rise (hc : Chosen Y J N W C) (g₀ : Test n H Y J N V X W)
    (hf : ¬GoalAt n) :
    ∃ U ∈ ({V,X} : Finset ℕ), 0.00038*(H:ℝ)*volume n N ≤ rise C n H N U := by
  by_contra! he
  linarith only [he V (by simp),he X (by simp),rise_forced hc g₀ hf]

end
end Formula


end A262954
