import R5x
open OMA.S_oeis_a262954
namespace A262954
namespace RootMoment
open Finset Sift SplitSieve
open RedLog (pool mem_pool rate)
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M N P₀ Q U L d s : ℕ} {S T : Finset ℕ}
variable {x y z u v w t c W : ℝ}
open Shield (weight weight_nonneg weight_total weighted_major)

def rem (x y : ℝ) (m : ℕ) :=
  (x+y)^(m+2) - x^(m+2) - ((m:ℝ)+2)*x^(m+1)*y

def C : ℕ → ℝ
  | 0 => 1
  | m+1 => 2*C m + (m+2:ℝ)

theorem C_pos (m : ℕ) : 0 < C m := by
  induction m with
  | zero => norm_num [C]
  | succ m ih => rw [C]; positivity

theorem rem_step (x y : ℝ) (m : ℕ) :
    rem x y (m+1) = (x+y)*rem x y m + ((m:ℝ)+2)*x^(m+1)*y^2 := by
  unfold rem
  push_cast
  ring

theorem rem_bound (x y : ℝ) (m : ℕ) :
    |rem x y m| ≤ C m * (max |x| |y|)^m * y^2 := by
  induction m with
  | zero =>
    have h : rem x y 0 = y^2 := by unfold rem; norm_num; ring
    rw [h,abs_of_nonneg (sq_nonneg _),C,pow_zero,one_mul,one_mul]
  | succ m ih =>
    rw [rem_step,C]
    conv_rhs => rw [add_mul,add_mul]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul,abs_mul,abs_pow,abs_of_nonneg (sq_nonneg y),
      abs_of_nonneg (show (0:ℝ) ≤ m+2 by positivity)]
    apply add_le_add
    · have hl : |x+y| ≤ 2*max |x| |y| :=
        (abs_add_le ..).trans (by linarith [le_max_left |x| |y|,le_max_right |x| |y|])
      exact (mul_le_mul hl ih (abs_nonneg _) (by positivity)).trans_eq (by ring)
    gcongr
    exact le_max_left ..

theorem grow (k : ℕ) (x y z : ℝ) (hy : |y| ≤ z) :
    (x+y)^(2*(k+1)) ≤ x^(2*(k+1)) + ((2:ℝ)*k+2)*(x^(2*k+1)*y) +
      C (2*k) * z^2 * (x^(2*k)+(z^2)^k) := by
  have he := (le_abs_self _).trans (rem_bound x y (2*k))
  have ha : (max |x| |y|)^(2*k) ≤ x^(2*k)+(z^2)^k := by
    have h₁ : |x|^(2*k) = x^(2*k) := by rw [← abs_pow,abs_of_nonneg
      ((even_two_mul k).pow_nonneg _)]
    have h₂ : |y|^(2*k) ≤ (z^2)^k := by
      rw [← pow_mul]
      exact pow_le_pow_left₀ (abs_nonneg _) hy _
    rcases le_total |x| |y| with h|h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_of_le ((even_two_mul k).pow_nonneg _) h₂
    rw [max_eq_left h,h₁]
    exact le_add_of_nonneg_right (by positivity)
  have hb : y^2 ≤ z^2 := by
    rw [← sq_abs y]
    exact pow_le_pow_left₀ (abs_nonneg _) hy _
  have hc := mul_le_mul (mul_le_mul_of_nonneg_left ha (C_pos (2*k)).le) hb
    (sq_nonneg y) (mul_nonneg (C_pos (2*k)).le (add_nonneg ((even_two_mul _).pow_nonneg _)
    (by positivity)))
  unfold rem at he
  push_cast at he
  rw [Nat.mul_add,Nat.mul_one]
  linarith only [he,hc]


def entry (p : ℕ) : ℝ := (1/(p:ℝ))^2

def variance (S : Finset ℕ) := ∑ p ∈ S, entry p

def moment (U k : ℕ) (S : Finset ℕ) :=
  ∑ n ∈ range (points U), weight (points U) U.factorial n * drift S n ^ (2*k)

def overall (U : ℕ) : ℝ := (points U:ℝ) * U.factorial

theorem overall_nn (U : ℕ) : 0 ≤ overall U := by unfold overall; positivity

theorem entry_nn (p : ℕ) : 0 ≤ entry p := sq_nonneg _

theorem var_nn (S : Finset ℕ) : 0 ≤ variance S := sum_nonneg fun _ _ => entry_nn _

theorem all_weight (hu : 0 < U) :
    ∑ n ∈ range (points U), weight (points U) U.factorial n = overall U :=
  weight_total (points_pos hu) (Nat.le_mul_of_pos_left _ (by positivity : 0 < 16*U))

theorem moment_zero (hu : 0 < U) (S : Finset ℕ) :
    moment U 0 S = overall U := by simp [moment,all_weight hu]

theorem moment_empty (U k : ℕ) : moment U (k+1) ∅ = 0 := by
  simp [moment,drift]

theorem moment_add (hg : Grid Q U (2*(k+1))) (hp : p ∈ primes Q)
    (hs : S ⊆ primes Q) (he : p ∉ S) :
    moment U (k+1) (insert p S) ≤ moment U (k+1) S +
      C (2*k)*entry p * (moment U k S + overall U * entry p ^ k) := by
  let W := weight (points U) U.factorial
  have ha (n : ℕ) (_ : n ∈ range (points U)) :
      W n * drift (insert p S) n^(2*(k+1)) ≤
      W n * drift S n ^ (2*(k+1)) +
      ((2:ℝ)*k+2)*(W n*(drift S n^(2*k+1)*bias p n)) +
      C (2*k)*entry p*(W n*drift S n^(2*k)+W n*entry p^k) := by
    rw [show drift (insert p S) n = drift S n + bias p n by rw [drift,drift,sum_insert he,add_comm]]
    exact (mul_le_mul_of_nonneg_left (grow k (drift S n) _ _ (bias_bound hp n))
      (show 0 ≤ W n from weight_nonneg ..)).trans_eq (by unfold entry; ring)
  have hl := sum_le_sum ha
  unfold W at hl
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,linear_zero hg
    (show 2*k+1+1 ≤ 2*(k+1) by omega) hp hs he,mul_zero,add_zero,
    ← mul_sum,sum_add_distrib,← sum_mul,all_weight hg.pos] at hl
  exact hl

end
end RootMoment



end A262954
