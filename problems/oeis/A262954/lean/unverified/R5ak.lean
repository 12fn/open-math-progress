import R5aj
open OMA.S_oeis_a262954
namespace A262954
namespace Progressions
open Finset Sift SplitSieve Linear
open RedLog (pool mem_pool rate)
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M N U V : ℕ} {S T d : Finset ℕ}
variable {x y z u v t c W A η : ℝ} {h : Bool} {f : ℕ → ℝ}
variable {F : Pattern} {r₁ r₂ E₁ E₂ : ℝ}
open Linear (level)
variable {J : ℕ} {L : LocalWeights}

structure Test (n H Y J N V X : ℕ) (W : ℝ) : Prop where
  fits : (2*H)^4 ≤ n
  order : V ≤ X
  covers : 8*n+1 ≤ V*X
  low : Plan false Y J N W
  high : Plan true Y J N W
  left : factor false Y J N W n ≤ 0.041
  right : factor true Y J N W n ≤ 0.041
  small : prediction n N V X ≤ 0.918
  enough : 1000*B N ≤ H
  room : 1000*reach Y W*B N^2 ≤ H

def quota (H N : ℕ) := (H:ℝ)/(1000*B N^2)

theorem quota_nn (H N : ℕ) : 0 ≤ quota H N := by unfold quota; positivity

theorem quota_eq (H N : ℕ) : quota H N * B N^2 = 0.001 * (H:ℝ) := by
  have hp := B_pos N
  rw [quota]
  field_simp
  ring

theorem Test.lower (g₀ : Test n H Y J N V X W) :
    0.958*(H:ℝ)*volume n N ≤ (clean n N H).card := by
  apply le_trans _ (unit_lower g₀.low g₀.fits)
  apply mul_le_mul_of_nonneg_right _ (volume_pos ..).le
  linarith only [g₀.room,mul_le_mul_of_nonneg_left g₀.left (Nat.cast_nonneg (α:=ℝ) H)]

theorem Test.upper (g₀ : Test n H Y J N V X W)
    (hf : Fair H N (load n N V X) ((H:ℝ)*prediction n N V X) (quota H N) (reach Y W)) :
    ∑ i ∈ clean n N H, load n N V X i ≤ 0.9567*(H:ℝ)*volume n N := by
  apply (load_upper g₀.high g₀.fits hf).trans
  apply mul_le_mul_of_nonneg_right _ (volume_pos ..).le
  have h₁ := mul_le_mul_of_nonneg_left g₀.right (prediction_nn n N V X)
  have h₂ : prediction n N V X * (1+factor true Y J N W n) ≤ 0.9557 := by
    linarith only [g₀.small,h₁]
  linarith only [quota_eq H N,mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) H)]

theorem Test.goal (g₀ : Test n H Y J N V X W)
    (hf : Fair H N (load n N V X) ((H:ℝ)*prediction n N V X) (quota H N) (reach Y W)) :
    GoalAt n := by
  by_contra hn
  have h₁ := load_min g₀.fits hn g₀.order g₀.covers N
  have h₂ := mul_le_mul_of_nonneg_right g₀.enough (volume_pos n N).le
  have he : 0 < (H:ℝ)*volume n N := by
    have := g₀.enough
    exact mul_pos (by linarith only [this,B_pos N]) (volume_pos ..)
  have h₃ := g₀.upper hf
  have h₄ := g₀.lower
  linarith only [h₁,h₂,h₄,h₃,he,volume_lower n N]


def delta (n H m r N U : ℕ) :=
  ∑ p ∈ pool N U, ((∑ j ∈ range (len m H r), Moments.seen n (r+m*j) p) -
    (H:ℝ)/m * rate n p)

theorem row_delta (hr : r < m) (n H N V X : ℕ) :
    row H m r (load n N V X) - (H:ℝ)*prediction n N V X/m =
      (delta n H m r N V + delta n H m r N X)/2 := by
  rw [row_as_sum hr]
  unfold load uses prediction delta
  simp only [← sum_div,sum_add_distrib,sum_sub_distrib,← mul_sum]
  rw [sum_comm (s:=range (len m H r)) (t:=pool N V),
    sum_comm (s:=range (len m H r)) (t:=pool N X)]
  ring

theorem Test.bad_row (g₀ : Test n H Y J N V X W) (hf : ¬GoalAt n) :
    ∃ d ⊆ primes N, (modulus d:ℝ) ≤ reach Y W ∧ ∃ r < modulus d,
    quota H N / (modulus d:ℝ) < |(delta n H (modulus d) r N V + delta n H (modulus d) r N X)/2| := by
  by_contra! ht
  apply hf
  apply g₀.goal
  refine ⟨fun _ => load_nn ..,mul_nonneg (Nat.cast_nonneg _) (prediction_nn ..),quota_nn ..,?_⟩
  intro d hd ha r hr
  rw [row_delta hr]
  exact ht d hd ha r hr

theorem Test.forced (g₀ : Test n H Y J N V X W) (hf : ¬GoalAt n) :
    ∃ d ⊆ primes N, (modulus d:ℝ) ≤ reach Y W ∧ ∃ r < modulus d,
    ∃ U ∈ ({V,X} : Finset ℕ), quota H N / (modulus d:ℝ) < |delta n H (modulus d) r N U| := by
  obtain ⟨d,hd,ha,r,hr,he⟩ := g₀.bad_row hf
  refine ⟨d,hd,ha,r,hr,?_⟩
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at he
  by_contra! hh
  linarith only [he,abs_add_le (delta n H (modulus d) r N V) (delta n H (modulus d) r N X),
    hh V (by simp),hh X (by simp)]

end
end Progressions



end A262954
