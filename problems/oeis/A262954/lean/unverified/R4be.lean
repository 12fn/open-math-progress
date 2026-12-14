import R4bd
open OMA.S_oeis_a262954
namespace A262954
namespace Moments
open Finset Sift
open SplitSieve hiding scale
open Straight hiding pool scale
open RedLog (pool mem_pool pool_sub scale factors rate negRate mu)
open A262954.Uniform (roots roots_ok)
open scoped Classical
noncomputable section
variable {n i p q j k K J r H M X Y b W N : ℕ} {S T d e : Finset ℕ} {t u : ℝ}

def mesh (n J : ℕ) := 192*(J+1)*bits n

theorem mesh_pos (n J : ℕ) : 0 < mesh n J := by
  unfold mesh
  have := bits_pos n
  positivity

def slot (n J k p : ℕ) : ℕ := ⌊(mesh n J:ℝ)*Real.log p⌋₊ + if Even k then 1 else 0
def bin (n J k : ℕ) (d : Finset ℕ) := ∑ p ∈ d, slot n J k p
def approx (n J k : ℕ) (d : Finset ℕ) := (bin n J k d:ℝ)/mesh n J

theorem slot_range (hp : p ∈ ground n) (J k : ℕ) :
    let h := (mesh n J:ℝ)*Real.log p
    if Even k then h ≤ slot n J k p ∧ (slot n J k p:ℝ) ≤ h+1
    else h-1 ≤ slot n J k p ∧ (slot n J k p:ℝ) ≤ h := by
  dsimp only
  have he := Real.log_nonneg (by exact_mod_cast (mem_pool.mp hp).1.pos : (1:ℝ) ≤ p)
  have h₁ := Nat.floor_le (mul_nonneg (Nat.cast_nonneg (mesh n J)) he)
  have h₂ := Nat.lt_floor_add_one ((mesh n J:ℝ)*Real.log p)
  unfold slot
  split <;> push_cast <;> constructor <;> linarith

theorem bin_range (hd : d ⊆ ground n) (J k : ℕ) :
    let h := (mesh n J:ℝ) * height d
    if Even k then h ≤ bin n J k d ∧ (bin n J k d:ℝ) ≤ h + d.card
    else h - d.card ≤ bin n J k d ∧ (bin n J k d:ℝ) ≤ h := by
  dsimp only
  rw [bin,Nat.cast_sum,height,mul_sum]
  split
  next h =>
    have he (p : ℕ) (hp : p ∈ d) := if_pos h ▸ slot_range (hd hp) J k
    exact ⟨sum_le_sum (fun p hp => (he p hp).1),by
      simpa [sum_add_distrib] using sum_le_sum (fun p hp => (he p hp).2)⟩
  next h =>
    have he (p : ℕ) (hp : p ∈ d) := if_neg h ▸ slot_range (hd hp) J k
    exact ⟨by simpa [sum_sub_distrib] using sum_le_sum (fun p hp => (he p hp).1),
      sum_le_sum (fun p hp => (he p hp).2)⟩


def fee (n J : ℕ) := (J:ℝ)/mesh n J

theorem fee_nn (n J : ℕ) : 0 ≤ fee n J := by unfold fee; positivity

theorem fee_small (n J : ℕ) : fee n J * (192*bits n) ≤ 1 := by
  rw [fee,div_mul_eq_mul_div,div_le_one (by exact_mod_cast mesh_pos n J)]
  unfold mesh
  push_cast
  nlinarith [Nat.cast_nonneg (α:=ℝ) (bits n)]

theorem fee_le (n J : ℕ) : fee n J ≤ 1 := by
  have he : (1:ℝ) ≤ bits n := by exact_mod_cast bits_pos n
  exact (le_mul_of_one_le_right (fee_nn n J) (by linarith : (1:ℝ) ≤ 192*bits n)).trans
    (fee_small n J)

theorem approx_range (hd : d ∈ first (ground n) J) (k : ℕ) :
    if Even k then height d ≤ approx n J k d ∧ approx n J k d ≤ height d + fee n J
    else height d - fee n J ≤ approx n J k d ∧ approx n J k d ≤ height d := by
  obtain ⟨he,hl⟩ := first_mem.mp hd
  have h := bin_range he J k
  dsimp only at h
  have hp : (0:ℝ) < mesh n J := by exact_mod_cast mesh_pos n J
  have hc : (d.card:ℝ) ≤ J := by exact_mod_cast hl
  unfold approx fee
  split
  next h' =>
    rw [if_pos h'] at h
    rw [le_div_iff₀ hp,div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
    constructor <;> linarith [h.1,h.2]
  next h' =>
    rw [if_neg h'] at h
    rw [le_div_iff₀ hp,div_le_iff₀ hp,sub_mul,div_mul_cancel₀ _ hp.ne']
    constructor <;> linarith [h.1,h.2]

def cap (n J v : ℕ) := max (scale n - (v:ℝ)/mesh n J) 0

def price (n J : ℕ) (d : Finset ℕ) := cap n J (bin n J d.card d)

theorem price_error (hd : d ∈ first (ground n) J) :
    |price n J d - ramp (scale n) d| ≤ fee n J := by
  change |max (scale n - approx n J d.card d) 0 - _| ≤ _
  apply le_trans (abs_max_sub_max_le_abs ..)
  have h := approx_range hd d.card
  rw [abs_le]
  split at h <;> constructor <;> linarith [h.1,h.2,fee_nn n J]


theorem price_signed (hd : d ∈ first (ground n) J) :
    (-1:ℝ)^d.card * price n J d ≤ (-1:ℝ)^d.card * ramp (scale n) d := by
  have h := approx_range hd d.card
  rcases Nat.even_or_odd d.card with he|he
  · rw [if_pos he] at h
    rw [he.neg_one_pow,one_mul,one_mul]
    exact max_le_max (sub_le_sub_left h.1 _) le_rfl
  rw [if_neg (Nat.not_even_iff_odd.mpr he)] at h
  rw [he.neg_one_pow,neg_one_mul,neg_one_mul,neg_le_neg_iff]
  exact max_le_max (sub_le_sub_left h.2 _) le_rfl

def rounded (n J : ℕ) (a : ℕ → ℝ) :=
  ∑ d ∈ first (ground n) J, signed a d * price n J d

theorem seen_nn (n i : ℕ) (d : Finset ℕ) : 0 ≤ w (seen n i) d := by
  apply prod_nonneg
  intro p _
  unfold seen
  split <;> norm_num

theorem rounded_miss (hn : (2*H)^4 ≤ n) (hi : i ∈ live n 3 H)
    (hf : ¬∃ y, P n (point n i) y) (hj : Odd J) :
    rounded n J (seen n i) ≤ 0 := by
  apply le_trans _ (test_miss hn hi hf hj)
  refine sum_le_sum fun d hd => ?_
  rw [signed,mul_right_comm,mul_right_comm _ _ (ramp _ _)]
  exact mul_le_mul_of_nonneg_right (price_signed hd) (seen_nn ..)

theorem far_zero (hd : d ∈ first (ground n) J) (hl : 4*(8*n+1) < modulus d) :
    ramp (scale n) d = 0 ∧ price n J d = 0 := by
  have hs := ground_ps (first_mem.mp hd).1
  have hh := Real.log_le_log (by positivity : (0:ℝ) < 4*↑(8*n+1:ℕ))
    (by exact_mod_cast hl.le : (4:ℝ)*↑(8*n+1:ℕ) ≤ modulus d)
  rw [Real.log_mul (by norm_num) (by positivity),show (4:ℝ) = 2^2 by norm_num,
    Real.log_pow,Nat.cast_ofNat,← mod_height hs] at hh
  have he : scale n + 1 ≤ height d := by unfold scale; linarith [Real.log_two_gt_d9]
  refine ⟨max_eq_right (sub_nonpos.mpr (by linarith)),max_eq_right (sub_nonpos.mpr ?_)⟩
  change scale n ≤ approx n J d.card d
  have h := approx_range hd d.card
  split at h <;> linarith [h.1,fee_le n J]

end
end Moments


end A262954
