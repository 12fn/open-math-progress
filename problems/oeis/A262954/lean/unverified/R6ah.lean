import R6ag
open OMA.S_oeis_a262954
namespace A262954
namespace Joint
open Finset Sift SplitSieve Bilinear Straight
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s : ℕ}
variable {u v t h b δ : ℝ} {a f : ℕ → ℝ}
open DivSum (chi sigma)
variable {c : ℕ}
open MainWeight (roughSet repeated mem_rough mem_repeated lossFactor Fine)
open Bands (leftEnd rightEnd)
open MainWeight (root)
variable {R M A l : ℕ}
open Bands (overlap covers one_overlap)
open DivSum (eligible total)

theorem small_le (j : ℕ) : Bands.small j ≤ 1 := by
  rw [Bands.small]
  exact one_div_le_one_div_of_le (by norm_num : (0:ℚ) < 1)
    (one_le_pow₀ (by norm_num)) |>.trans (by norm_num)

theorem size_obs (hu : 8*n+1 ≤ Z^K) (hz : 1 < Z) (c X H : ℕ) :
    |∑ i ∈ range H, obs c n Z X i| ≤ H*2^K := by
  have h := (abs_sum_le_sum_abs ..).trans (sum_le_sum
    (fun i (_ : i ∈ range H) => obs_le hz hu c X i))
  rwa [sum_const,nsmul_eq_mul,card_range] at h

theorem q_bound (hh : 0 < H) (hu : 8*n+1 ≤ Z^K) (hz : 1 < Z)
    (hg : flat H Z (4*s) (weightFun c n Z X s) (Bands.small j)) :
    |modelQ c n Z X| ≤ 2^K+1 := by
  have hv := hg 1 (Nat.one_le_pow _ _ (by omega)) (fun p hp h => (hp.not_dvd_one h).elim)
    0 (by decide)
  have hl : line H 1 0 = range H := by ext; simp [line,Nat.mod_one]
  unfold weightFun contrast at hv
  rw [hl,← mul_sum,abs_mul,abs_of_pos (by positivity : (0:ℚ)<2^s),
    sum_sub_distrib,sum_const,nsmul_eq_mul,card_range,Nat.cast_one,div_one] at hv
  have h₁ := (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (by norm_num : (1:ℚ) ≤ 2))).trans
    (hv.trans (mul_le_of_le_one_right (by positivity) (small_le j)))
  have h₂ := size_obs hu hz c X H
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℚ) < H)
  rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℚ) H),← abs_mul,abs_le]
  rw [abs_of_nonneg (Nat.cast_nonneg (α:=ℚ) H)]
  constructor <;> linarith only [abs_le.mp h₁,abs_le.mp h₂]

theorem weight_bound (hh : 0 < H) (hu : 8*n+1 ≤ Z^K) (hz : 1 < Z)
    (hg : flat H Z (4*s) (weightFun c n Z X s) (Bands.small j)) (i : ℕ) :
    |weightFun c n Z X s i| ≤ 2^(s+(K+2)) := by
  rw [weightFun,contrast,abs_mul,abs_of_pos (by positivity : (0:ℚ) < 2^s),pow_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [pow_add]
  exact (abs_sub ..).trans (by
    linarith only [obs_le hz hu c X i,q_bound hh hu hz hg,one_le_pow₀ (by norm_num : (1:ℚ) ≤ 2) (n:=K)])

end
end Joint
namespace Joint
open Finset Sift SplitSieve Bilinear Straight
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s : ℕ}
variable {u v t h b δ : ℝ} {a f : ℕ → ℝ}
open DivSum (chi sigma)
variable {c : ℕ}
open MainWeight (roughSet repeated mem_rough mem_repeated lossFactor Fine)
open Bands (leftEnd rightEnd)
open MainWeight (root)
variable {R M A l : ℕ}
open Bands (overlap covers one_overlap)
open DivSum (eligible total)

set_option exponentiation.threshold 1024
structure Base (n H j K s : ℕ) : Prop where
  space : (4*(cutoff j*H))^4 ≤ n
  roof : 8*n+1 ≤ cutoff j ^ K
  room : cutoff j ^ (4*s+498) ≤ H
  high : 120*2^257+124 ≤ s
  limit : s+(K+2)+124 ≤ 256*s
  wide : fan K s ≤ cutoff j

theorem Base.room' (g : Base n H j K s) : cutoff j ^ 498 ≤ H :=
  (Nat.pow_le_pow_right (by have := cutoff_le j; omega) (by omega : 498 ≤ 4*s+498)).trans g.room

theorem Base.len (g : Base n H j K s) : 0 < H :=
  lt_of_lt_of_le (pow_pos (Nat.zero_lt_of_lt (cutoff_le j)) 498) g.room'

theorem Base.enough (g : Base n H j K s) : 32 ≤ (pool n H (cutoff j)).card*tol s := by
  have h : 32*2^s ≤ (pool n H (cutoff j)).card := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2*2^(120*j))
    apply le_trans _ (many_rough n j g.room')
    apply le_trans _ g.room'
    have hw := g.wide
    rw [fan,cutoff] at hw
    have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hw
    rw [cutoff,← pow_mul,show (32:ℕ)=2^5 by decide,← pow_succ',← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by have := Nat.lt_two_pow_self (n:=j);omega)
  rw [tol,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  exact_mod_cast h

theorem Base.flat_bound (g : Base n H j K s)
    (hg : flat H (cutoff j) (4*s) (weightFun c n (cutoff j) X s) (Bands.small j)) :
    |((∑ i ∈ pool n H (cutoff j), weightFun c n (cutoff j) X s i:ℚ):ℝ)| ≤
      ((pool n H (cutoff j)).card:ℝ)/8 := by
  have h₁ := Bands.multi_flat (by unfold Bands.small; positivity)
    (by positivity : (0:ℚ) ≤ 2^(s+(K+2))) (fun i _ => weight_bound g.len g.roof
      (cutoff_le j) hg i) hg g.room g.high n
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left (Bands.amount_flat n g.limit)
    (Nat.cast_nonneg H))
  have h₃ := MainWeight.count_half n j g.room'
  rw [← mul_assoc] at h₂
  unfold pool at *
  have hv := h₂.trans (mul_le_mul_of_nonneg_right h₃ (by positivity))
  have he := (Rat.cast_le (K:=ℝ)).mpr hv
  rw [Rat.cast_abs] at he
  apply he.trans
  push_cast
  linarith only [Nat.cast_nonneg (α:=ℝ) (candidates n H (primesTo (cutoff j))).card]

end
end Joint

end A262954
