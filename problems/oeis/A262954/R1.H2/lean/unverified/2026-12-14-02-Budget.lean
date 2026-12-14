import Hole
namespace A262954.Majority
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r : ℕ} {u v t z ε : ℝ}

open Spectrum (bits)
variable {B : ℕ}

theorem mass_bound (h : 2 ≤ B) (hm : M≤2^B) (ha : A≤2^B) :
    2*(M:ℝ)*(A*tax M (12*B)) ≤ 1 := by
  have hv : (2:ℝ)*M*(A*(2*M)) ≤ 2^(4*B) := by
    have h₁ : (M:ℝ) ≤ 2^B := by exact_mod_cast hm
    have h₂ : (A:ℝ) ≤ 2^B := by exact_mod_cast ha
    apply le_trans (b:=(2:ℝ)*2^B*(2^B*(2*2^B)))
    · gcongr
    rw [← pow_succ',← pow_add,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hh := mul_le_mul hv (decay (4*B)) (by positivity) (by positivity)
  rw [mul_one_div,div_self (by positivity)] at hh
  rw [tax,show 12*B=3*(4*B) by omega]
  exact le_trans (le_of_eq (by ring)) hh

theorem wave_bound (h : 2 ≤ B) (hm : M≤2^B) (ha : A≤2^B) (ht : T≤2^B) :
    2*(M:ℝ)*(A*toll T (12*B) (512*B)) ≤ 1 := by
  have hv : (2:ℝ)*M*(A*((2*(T:ℝ))^2*price (12*B))) ≤ 2^(60*B) := by
    have h₁ : (M:ℝ) ≤ 2^B := by exact_mod_cast hm
    have h₂ : (A:ℝ) ≤ 2^B := by exact_mod_cast ha
    have h₃ : (T:ℝ) ≤ 2^B := by exact_mod_cast ht
    rw [price,show (4:ℝ)=2^2 by norm_num,← pow_mul]
    apply le_trans (b:=(2:ℝ)*2^B*(2^B*((2*2^B)^2*(2*2^(2*N (12*B)))) ))
    · gcongr
    rw [← pow_succ' (2:ℝ) B,← pow_mul,← pow_succ',← pow_add,← pow_add,← pow_add]
    apply pow_le_pow_right₀ (by norm_num)
    unfold N
    omega
  have hp : (3/4:ℝ)^(512*B) ≤ 1/2^(60*B) :=
    (pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤3/4) (by norm_num)
      (show 3*(60*B)≤512*B by omega)).trans (decay (60*B))
  have hh := mul_le_mul hv hp (by positivity) (by positivity)
  rw [mul_one_div,div_self (by positivity)] at hh
  rw [toll]
  exact le_trans (le_of_eq (by ring)) hh

theorem budget (hn : 40000000<n) :
    lenA n*tax (8*n+1) (12*bits n)+lenA n*toll (spanT n) (12*bits n) (512*bits n)
      ≤ 1/(↑(8*n+1:ℕ):ℝ) := by
  have h : 2≤bits n := Nat.succ_le_succ
    (Nat.le_log_of_pow_le (by decide : 1<2) (by omega : 2^1 ≤ 8*n+1))
  have ha : lenA n ≤ 2^bits n := le_trans (by have := length_le n;omega) (precision n)
  have h₁ := mass_bound h (precision n) ha
  have h₂ := wave_bound h (precision n) ha ((span_upper hn).trans (precision n))
  rw [le_div_iff₀ (by positivity)]
  linarith only [h₁,h₂]

end
end A262954.Majority
