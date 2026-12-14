import Ribbon
namespace A262954.Majority
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r : ℕ} {u v t z ε : ℝ}

open Spectrum (bits)
def lenA (n : ℕ) := n.sqrt.sqrt/8
def spanT (n : ℕ) := (8*n+1).sqrt + 1

theorem length_four (n : ℕ) : (8*lenA n)^4 ≤ n := by
  rw [show (4:ℕ)=2*2 by rfl,pow_mul,← Nat.le_sqrt',← Nat.le_sqrt',mul_comm]
  exact Nat.div_mul_le_self _ _

theorem length_upper (n : ℕ) : n < (8*(lenA n+1))^4 := by
  rw [show (4:ℕ)=2*2 by rfl,pow_mul,← Nat.sqrt_lt',← Nat.sqrt_lt']
  exact Nat.lt_mul_div_succ _ (by decide)

theorem length_pos (hn : 40000000<n) : 9 ≤ lenA n := by
  rw [lenA,Nat.le_div_iff_mul_le (by decide),Nat.le_sqrt',Nat.le_sqrt']
  omega

theorem box (hn : 40000000<n) : Box n (2*lenA n) (spanT n) := by
  have h₁ := Nat.sqrt_lt'.mp (Nat.lt_succ_self (8*n+1).sqrt)
  have h₂ := Nat.le_sqrt'.mp (le_refl (8*n+1).sqrt)
  have h₃ : 100 ≤ (8*n+1).sqrt := Nat.le_sqrt'.mpr (by omega)
  have h₄ : 16*(2*(2*lenA n))^4 ≤ n := by
    convert length_four n using 1
    ring
  refine ⟨Nat.succ_pos _,h₁.le,?_,by omega⟩
  unfold spanT
  nlinarith only [h₂,h₃,h₄]

theorem span_upper (hn : 40000000<n) : spanT n ≤ 8*n+1 := by
  have h₁ := Nat.le_sqrt'.mp (le_refl (8*n+1).sqrt)
  unfold spanT
  have h₂ : 2 ≤ (8*n+1).sqrt := Nat.le_sqrt'.mpr (by omega)
  nlinarith

theorem decay (b : ℕ) : (3/4:ℝ)^(3*b) ≤ 1/2^b := by
  rw [pow_mul,← show (1:ℝ)^b=1 by rw [one_pow],← div_pow]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

theorem precision (n : ℕ) : 8*n+1 ≤ 2^(bits n) :=
  (Nat.lt_pow_succ_log_self (by decide) _).le

theorem length_le (n : ℕ) : 2*lenA n ≤ 8*n+1 := by
  have hh : 8*lenA n ≤ (8*lenA n)^4 := Nat.le_self_pow (by decide) _
  have := length_four n
  omega

theorem tax_le (n : ℕ) : lenA n*tax (8*n+1) (6*bits n) ≤ 1 := by
  let B := bits n
  have h₁ : 2*(lenA n:ℝ) ≤ 2^B := by exact_mod_cast (length_le n).trans (precision n)
  have h₂ : (↑(8*n+1:ℕ):ℝ) ≤ 2^B := by exact_mod_cast precision n
  have h₃ := mul_le_mul h₁ h₂ (Nat.cast_nonneg _) (by positivity)
  have h₄ := mul_le_mul h₃ (decay (2*B)) (by positivity) (by positivity)
  rw [show 2*B=B+B by omega,pow_add (2:ℝ),mul_one_div,div_self (by positivity)] at h₄
  unfold tax
  rw [show 6*bits n=3*(B+B) by unfold B;omega]
  linarith only [h₄]

theorem toll_le (hn : 40000000<n) : lenA n*toll (spanT n) (6*bits n) (216*bits n) ≤ 1 := by
  let B := bits n
  have hp : 1 ≤ B := Nat.succ_pos _
  have h₁ : (lenA n:ℝ) ≤ 2^B := by
    exact_mod_cast le_trans (by have := length_le n;omega : lenA n ≤ 8*n+1) (precision n)
  have h₂ : (spanT n:ℝ) ≤ 2^B := by exact_mod_cast (span_upper hn).trans (precision n)
  have h₃ : (lenA n:ℝ)*((2*(spanT n:ℝ))^2*price (6*bits n)) ≤ 2^(72*B) := by
    rw [price,show (4:ℝ)=2^2 by norm_num,← pow_mul]
    apply le_trans (b:=(2:ℝ)^B*((2*2^B)^2*(2*2^(2*N (6*bits n)))))
    · gcongr
    rw [← pow_succ',← pow_mul,← pow_succ',← pow_add,← pow_add]
    apply pow_le_pow_right₀ (by norm_num)
    unfold N
    unfold B at *
    omega
  have h₄ := mul_le_mul h₃ (decay (72*B)) (by positivity) (by positivity)
  rw [mul_one_div,div_self (by positivity)] at h₄
  unfold toll
  rw [← mul_assoc,show 216*bits n=3*(72*B) by unfold B;omega]
  exact h₄

end
end A262954.Majority
