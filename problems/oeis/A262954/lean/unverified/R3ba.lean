import R3az
open OMA.S_oeis_a262954
namespace A262954

namespace Bands
open Finset Sift Bilinear
open SplitSieve (point)
noncomputable section
variable {S T V : Finset ℕ} {m r n H Y Z j h B L Q s p : ℕ} {f : ℕ → ℚ} {A M : ℚ}

open DivSum
variable {X K i b : ℕ}
open scoped Classical

def entry (b m : ℕ) : ℚ :=
  if m < b/m then (chi 1 m:ℚ) else if m = b/m then (chi 1 m:ℚ)/2 else 0

def beyond (n Z X i : ℕ) : ℚ :=
  ∑ m ∈ rdiv Z (Sift.residual n i) with X < m, entry (Sift.residual n i) m

theorem entry_le (b m : ℕ) : |entry b m| ≤ 1 := by
  have hh : |(chi 1 m:ℚ)| = 1 := by unfold chi; split <;> norm_num
  unfold entry
  split
  · exact hh.le
  split
  · rw [abs_div,hh]; norm_num
  · norm_num

theorem beyond_le (hz : 1 < Z) (hk : 8*n+1 ≤ Z^K) (X i : ℕ) :
    |beyond n Z X i| ≤ 2^K := by
  have hd := rdiv_card hz (SplitSieve.res_pos n i)
    (show Sift.residual n i ≤ Z^K by unfold Sift.residual; omega)
  apply le_trans (abs_sum_le_sum_abs ..)
  apply le_trans (sum_le_sum fun _ _ => entry_le ..)
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast (card_filter_le _ _).trans hd

theorem beyond_far (hn : (2*H)^4 ≤ n) (hi : i ∈ Straight.pool n H Z) (X : ℕ) :
    (beyond n Z X i:ℝ) = Straight.far X (Sift.residual n i) := by
  have he : rdiv Z (Sift.residual n i) = (Sift.residual n i).divisors :=
    filter_true_of_mem (fun _ hm => rough_of_dvd (Straight.pool_rough hn hi)
      (Nat.mem_divisors.mp hm).1)
  rw [beyond,he,Rat.cast_sum,Straight.far]
  exact sum_congr rfl fun _ _ => by simp [entry,Straight.halfVal,apply_ite (Rat.cast : ℚ → ℝ)]


theorem flat_small (hn : (2*H)^4 ≤ n) (hk : 8*n+1 ≤ (cutoff j)^K)
    (hs : 120*2^257+124 ≤ s) (hh : (cutoff j)^(4*s+498) ≤ H)
    (hl : K+124 ≤ 256*s)
    (hg : flat H (cutoff j) (4*s) (beyond n (cutoff j) X) (small j)) :
    |∑ i ∈ Straight.pool n H (cutoff j), Straight.far X (Sift.residual n i)| ≤
      Straight.scale n H (cutoff j) * (1/2^123) := by
  have ha : 0 ≤ small j := by unfold small; positivity
  have he := multi_flat ha (by positivity : (0:ℚ) ≤ 2^K)
    (fun i _ => beyond_le (cutoff_le j) hk X i) hg hh hs n
  have hv := he.trans (mul_le_mul_of_nonneg_left (amount_flat n hl) (by positivity))
  have hu := (Rat.cast_le (K:=ℝ)).mpr hv
  rw [Rat.cast_abs,Rat.cast_sum] at hu
  change |∑ i ∈ Straight.pool n H (cutoff j), (beyond n (cutoff j) X i:ℝ)| ≤ _ at hu
  rw [sum_congr rfl (fun i hi => beyond_far hn hi X)] at hu
  push_cast at hu
  unfold Straight.scale Straight.delta Straight.pool
  rw [mul_assoc]
  exact hu

theorem scale_lower (j n : ℕ) (hh : 2^(120*j+124) ≤ H) :
    (2:ℝ)^124 ≤ Straight.scale n H (cutoff j) := by
  have he := mul_le_mul_of_nonneg_right (Straight.delta_lower n j)
    (show (0:ℝ) ≤ 2^124 by positivity)
  rw [one_mul,mul_right_comm,← pow_add] at he
  exact he.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hh)
    (Straight.delta_pos n (cutoff j)).le)


theorem failure_line (hn : (4*H)^4 ≤ n) (hf : ¬GoalAt n)
    (hk : 8*n+1 ≤ (cutoff j)^K) (hs : 120*2^257+124 ≤ s)
    (hh : (cutoff j)^(4*s+498) ≤ H) (hl : K+124 ≤ 256*s)
    (hr : Straight.Ready j K) (hx : 0 < X) (hx' : X ≤ (cutoff j)^10) :
    ∃ m ≤ (cutoff j)^(4*s), smooth (cutoff j) m ∧ ∃ r < m,
      H/(m:ℚ) * small j < |∑ i ∈ line H m r, beyond n (cutoff j) X i| := by
  suffices h : ¬flat H (cutoff j) (4*s) (beyond n (cutoff j) X) (small j) by
    unfold flat at h
    push Not at h
    exact h
  intro hg
  have h₁ := (abs_le.mp (flat_small
    ((Nat.pow_le_pow_left (by omega : 2*H ≤ 4*H) 4).trans hn) hk hs hh hl hg)).1
  have hz := lt_trans Nat.zero_lt_one (cutoff_le j)
  have h₂ := Straight.interval_far hn hf
    ((Nat.pow_le_pow_right hz (by omega : 1010 ≤ 4*s+498)).trans hh) hr hk hx hx'
  have hb : 2^(120*j+124) ≤ H := by
    apply le_trans _ ((Nat.pow_le_pow_right hz (by omega : 498 ≤ 4*s+498)).trans hh)
    rw [cutoff,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by have := Nat.lt_two_pow_self (n:=j); omega)
  linarith only [h₁,h₂,scale_lower j n hb]

end
end Bands

end A262954
