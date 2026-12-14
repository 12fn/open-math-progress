import V12
open OMA.S_oeis_a262954
namespace A262954.Shorten
open Finset Sift SplitSieve Linear
open RedLog (pool mem_pool rate)
open Moments (seen)
open scoped Classical
noncomputable section
variable {n H i j p q k m r a b X Y Z M N U V d s t L : ℕ} {S T : Finset ℕ}
variable {A K R : ℕ} {v w u z : ℝ}
open RootMoment (Grid drift bias coef coef_pos variance entry major var_nn)

theorem Scale.var (h : Scale A t) :
    variance (sector A t) * ((t:ℝ)^3 * Real.log t) ≤ 5*Real.log A := by
  rw [← mul_assoc, mul_comm _ (Real.log t)]
  apply le_trans _ h.weight.2
  apply mul_le_mul_of_nonneg_left _ h.log.le
  rw [variance,sum_mul]
  apply sum_le_sum
  intro p hp
  have ht : (t:ℝ)^3 ≤ p := by exact_mod_cast (mem_pool.mp hp).2.2.2.le
  have hh : 0 < (p:ℝ) := by exact_mod_cast (mem_pool.mp hp).1.pos
  rw [entry]
  field_simp
  exact ht

theorem Scale.rl (h : Scale A t) (hl : A*t ≤ r) (hu : r < 2*A*t) :
    Real.log t ≤ Real.log r ∧ Real.log r ≤ 3*Real.log t := by
  have ht := h.tp
  have ha := h.pos
  have hb : t ≤ r := (Nat.le_mul_of_pos_left _ ha).trans hl
  have hr := ht.trans_le hb
  have hh := Real.log_le_log (by exact_mod_cast hr : (0:ℝ) < r)
    (by exact_mod_cast hu.le : (r:ℝ) ≤ 2*A*t)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) (by positivity)] at hh
  exact ⟨Real.log_le_log (by exact_mod_cast ht) (by exact_mod_cast hb),
    by linarith only [h.order,h.lo,hh,Real.log_two_lt_d9]⟩

theorem Scale.heightM (h : Scale A t) (hl : A*t ≤ r) (hu : r < 2*A*t) (hi : first n r) :
    Real.log (↑(8*n+1:ℕ):ℝ) ≤ (t:ℝ)^3 := by
  have hr := (Nat.mul_pos h.pos h.tp).trans_le hl
  have hh : 8*n+1 ≤ 2^55*r^48 := by
    have ha := hi.2.trans_le (Nat.mul_le_mul_left 16
      (Nat.pow_le_pow_left (show r+1 ≤ 2*r by omega) 48))
    rw [mul_pow] at ha
    norm_num at ha ⊢; omega
  have he := Real.log_le_log (by positivity : (0:ℝ) < ↑(8*n+1:ℕ))
    (by exact_mod_cast hh : _ ≤ (2:ℝ)^55*r^48)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,
    Nat.cast_ofNat,Nat.cast_ofNat] at he
  have ht : (100:ℝ) ≤ t := by exact_mod_cast h.big.trans h.le
  have ht' : 10000*(t:ℝ) ≤ (t:ℝ)^3 := by
    rw [show 3=2+1 by decide,pow_succ]
    exact mul_le_mul_of_nonneg_right (by norm_num; nlinarith only [ht,pow_le_pow_left₀ (by norm_num) ht 2]) (by positivity)
  linarith only [he,(h.rl hl hu).2,Real.log_two_lt_d9,ht,ht',
    Real.log_le_sub_one_of_pos (by exact_mod_cast h.tp : (0:ℝ)<t)]

theorem Scale.few (h : Scale A t) (hl : A*t ≤ r) (hu : r < 2*A*t)
    (hf : ¬plentiful A n r) :
    6*Real.log t*(available n r).card ≤ (t:ℝ)^3 := by
  have ha : (r:ℝ)^3 ≤ (2*A*(t:ℝ))^3 := by exact_mod_cast Nat.pow_le_pow_left hu.le 3
  have hb := mul_le_mul_of_nonneg_right (h.rl hl hu).1 (by positivity :
    (0:ℝ) ≤ (A:ℝ)^3*(available n r).card)
  have hc := mul_nonneg h.log.le (by positivity : (0:ℝ) ≤ (A:ℝ)^3*(available n r).card)
  apply le_of_mul_le_mul_left _ (by have := h.pos;positivity : 0 < (A:ℝ)^3)
  unfold plentiful at hf
  linarith only [ha,hb,hc,lt_of_not_ge hf]

end
end A262954.Shorten
