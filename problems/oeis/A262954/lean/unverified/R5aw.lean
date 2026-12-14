import R5av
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

def total (C : Finset (Finset ℕ)) (n H : ℕ) (f : ℕ → ℝ) :=
  ∑ i ∈ range H, poly C (seen n i) * f i

def gap (C : Finset (Finset ℕ)) (n H N U : ℕ) :=
  total C n H (fun i => uses n i (pool N U)) -
    (H:ℝ)*poly C (rate n)*(∑ p ∈ pool N U, rate n p)

theorem gap_sum (C : Finset (Finset ℕ)) (n H N V X : ℕ) :
    (gap C n H N V + gap C n H N X)/2 =
    total C n H (load n N V X) - (H:ℝ)*poly C (rate n)*prediction n N V X := by
  simp only [gap,total,load,prediction,← mul_div_assoc,mul_add,← sum_div,sum_add_distrib]
  ring

theorem upper_rate (hc : Chosen Y J N W C) (g₀ : Test n H Y J N V X W) :
    (H:ℝ)*poly C (rate n)*prediction n N V X ≤ 0.9557*(H:ℝ)*volume n N := by
  have he := mul_le_mul (poly_true hc g₀) g₀.small (prediction_nn ..)
    (mul_nonneg (by norm_num) (volume_pos ..).le)
  linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) H),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) H) (volume_pos n N).le]

theorem lower_total (hc : Chosen Y J N W C) (g₀ : Test n H Y J N V X W)
    (hf : ¬GoalAt n) :
    0.957*(H:ℝ)*volume n N ≤ total C n H (load n N V X) := by
  have hh := mul_le_mul_of_nonneg_right g₀.enough (volume_pos n N).le
  apply le_trans _ (Fence.total hc (load_nn n N V X) n H)
  apply le_trans _ (Progressions.load_min g₀.fits hf g₀.order g₀.covers N)
  linarith only [hh,g₀.lower,volume_lower n N]

theorem large_gap (hc : Chosen Y J N W C) (g₀ : Test n H Y J N V X W)
    (hf : ¬GoalAt n) :
    0.0013*(H:ℝ)*volume n N ≤ (gap C n H N V + gap C n H N X)/2 := by
  rw [gap_sum]
  linarith only [lower_total hc g₀ hf,upper_rate hc g₀]

def mass (C : Finset (Finset ℕ)) (n : ℕ) := ∑ d ∈ C, w (rate n) d

theorem mass_le (hc : OK N A C) (n : ℕ) : mass C n ≤ B N := by
  have hs : C ⊆ (primes N).powerset := fun d hd => mem_powerset.mpr (hc d hd).1
  rw [mass,B_prod]
  apply (sum_le_sum_of_subset_of_nonneg hs
    (fun d _ _ => prod_nonneg fun p _ => rate_pos n p)).trans
  simp only [← prod_one_add]
  apply prod_le_prod (fun p _ => add_nonneg zero_le_one (rate_pos ..))
  intro p hp
  exact add_le_add le_rfl ((rate_le hp n).trans
    ((log_odds_range hp).1.trans (log_odds_range hp).2))

end
end Formula


end A262954
