import R4aa
open OMA.S_oeis_a262954
namespace A262954
namespace RedCut
open RedLog
open Finset Sift
open SplitSieve hiding scale
open Straight hiding pool scale
open scoped Classical
noncomputable section
variable {n N H m i r p q K X Y Z M b : ℕ} {S T d : Finset ℕ} {u v t : ℝ} {a : ℕ → ℝ}
open Local Bilinear LowFreq
open scoped ComplexConjugate
variable {x y b₁ b₂ c l h j W A L : ℕ}

structure Setup (j : ℕ) : Prop where
  ready : RedLog.Ready j
  power : B (size j)^7 ≤ (j:ℝ)^13
  low : 1 ≤ j*floorWeight 17

theorem setup_eventually : ∃ J, ∀ j ≥ J, Setup j := by
  obtain ⟨J,hJ⟩ := RedLog.ready_eventually
  have hf := floor_pos (by decide : 0 < 17)
  apply Filter.eventually_atTop.mp
  filter_upwards [Filter.eventually_ge_atTop J,
    tendsto_natCast_atTop_atTop.eventually (Filter.eventually_ge_atTop (Real.exp (9*C)^7)),
    tendsto_natCast_atTop_atTop.eventually (Filter.eventually_ge_atTop (1/floorWeight 17))]
    with j hj h₁ h₂
  have hr := hJ j hj
  have hp := hr.big
  have hh : 1 ≤ (j:ℝ) := by exact_mod_cast (show 1 ≤ j by omega)
  refine ⟨hr,?_,(div_le_iff₀ hf).mp h₂⟩
  have hb := (B_logarithmic hr.fine.1).trans
    (mul_le_mul_of_nonneg_left (size_log j) (Real.exp_pos _).le)
  apply (pow_le_pow_left₀ (B_pos _).le hb 7).trans
  rw [mul_pow,show 13=6+7 by decide,pow_add]
  exact mul_le_mul_of_nonneg_right (le_trans h₁ (le_self_pow₀ hh (by decide : 6 ≠ 0)))
    (by positivity)

def price (j m : ℕ) := (span j:ℝ)/m/(10000*(j:ℝ)^15)

theorem price_le (hj : Setup j) (g : RedLog.Range n (size j) (span j) 17)
    (hs : Covers n (size j) S) (m : ℕ) :
    10*price j m ≤ targetSize (size j) (span j) (meanValue n S) / m := by
  have hp := hj.ready.big
  have ht : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
  have hb := B_pos (size j)
  have hl : 0 < Real.log (size j) := lt_of_lt_of_le (by norm_num) hj.ready.fine.2.1
  have h₁ := mul_le_mul_of_nonneg_left (mean_bounds g hs).1 ht.le
  have h₂ := hj.low.trans h₁
  have h₃ := mul_le_mul (size_log j) hj.power (by positivity) ht.le
  rw [price,show 10*((span j:ℝ)/m/(10000*(j:ℝ)^15)) =
      ((span j:ℝ)/(1000*(j:ℝ)^15))/m by ring,targetSize]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ = (span j:ℝ)*1000 * (Real.log (size j) * B (size j)^7) := by ring
    _ ≤ (span j:ℝ)*1000 * (j*j^13) := mul_le_mul_of_nonneg_left h₃ (by positivity)
    _ ≤ (span j:ℝ)*1000 * (j*j^13) * (j*meanValue n S) :=
      le_mul_of_one_le_right (by positivity) h₂
    _ = _ := by ring


theorem box_price (hj : Setup j) (hp : 0 < m) : iter j*(box j m:ℝ) ≤ price j m := by
  have ht : (640000:ℝ) ≤ j := by exact_mod_cast (show 640000 ≤ j by have := hj.ready.big; omega)
  have hh : (0:ℝ) < j := by linarith
  have hb : (box j m:ℝ)*((m:ℝ)*j^17) ≤ span j := by exact_mod_cast box_upper j m
  rw [price,le_div_iff₀ (by positivity),le_div_iff₀ (by positivity),iter]
  push_cast
  apply le_trans _ hb
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_left ht (by positivity : (0:ℝ) ≤ (box j m:ℝ)*m*j^16) |>.trans_eq
      (by ring))

theorem high_price (hj : Setup j) (g : RedLog.Range n (size j) (span j) 17)
    (hr : r < m) (hm : m ≤ size j^3) :
    ((8*n+1:ℕ):ℝ)^2 * (room j m r*(1/2)^iter j) ≤ price j m := by
  have hl := hj.ready.big
  have ht : (j:ℝ) ≤ scale n := by
    have hh := hj.ready.fine.1
    have hv : 4*Real.log (size j) ≤ scale n := by
      have he : size j^4 ≤ 8*n+1 := by
        have h₁ : span j ≤ n := (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans
          ((Nat.le_self_pow (by decide : 4 ≠ 0) _).trans g.fits)
        change size j ^ 4 ≤ n at h₁
        omega
      have hu := Real.log_le_log (by positivity : (0:ℝ) < ↑(size j ^ 4))
        (by exact_mod_cast he : _ ≤ ((8*n+1:ℕ):ℝ))
      rwa [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] at hu
    rw [RedLog.size,Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] at hv
    linarith only [hv,mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg j)]
  have hh : 0 < (j:ℝ) := by exact_mod_cast (by omega : 0 < j)
  apply le_of_mul_le_mul_left _ hh
  apply le_trans _ ((tail_cost hj.ready g hr hm).trans_eq
    (show unitCost j m = j*price j m by unfold unitCost price; field_simp))
  rw [mul_left_comm,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by positivity)) (by positivity)


def mainSum (n j m r : ℕ) (S : Finset ℕ) :=
  sumOver (thin (box j m)) n m r (box j m) (room j m r) (iter j) S

theorem main_error (hj : Setup j) (g : RedLog.Range n (size j) (span j) 17)
    (hs : Covers n (size j) S) (hu : smooth (size j) m) (hr : r < m) (hm : m ≤ size j^3) :
    |row (span j) m r (fluct n S) - (mainSum n j m r S).re| ≤ 2*price j m := by
  rw [two_mul]
  exact (sum_error g hs hu hr (box_pos hj.ready hm (by omega)) (room_eq hj.ready hr)).trans
    (add_le_add (box_price hj (by omega)) (high_price hj g hr hm))

def Large (n j : ℕ) (S : Finset ℕ) :=
  ∃ s ⊆ primes (size j), modulus s ≤ size j^3 ∧ ∃ r < modulus s,
    8*price j (modulus s) < |(mainSum n j (modulus s) r S).re|

theorem forced (hj : Setup j) (g : RedLog.Range n (size j) (span j) 17)
    (hf : ¬GoalAt n) (hs : Covers n (size j) S) : Large n j S := by
  have ht := hj.low.trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast size_ge j : (j:ℝ) ≤ size j) (floor_pos (by decide : 0 < 17)).le)
  obtain ⟨U,hU,hm,r,hr,he⟩ := cut_row g hf hs ht
  refine ⟨U,hU,hm,r,hr,?_⟩
  have hu := (price_le hj g hs _).trans_lt he
  have hw := (abs_sub_abs_le_abs_sub ..).trans (main_error hj g hs (smooth_modulus hU) hr hm)
  linarith only [hu,hw]

theorem all_cutoffs :
    ∃ J, ∀ n ≥ bottom J, ¬GoalAt n →
      ∃ j ≥ J, bottom j ≤ n ∧ n < bottom (j+1) ∧ Setup j ∧
        ∀ S, Covers n (size j) S → Large n j S := by
  obtain ⟨J,hJ⟩ := setup_eventually
  refine ⟨J,fun n hn hf => ?_⟩
  obtain ⟨j,hj,hl,hu⟩ := greedy_step bottom bottom_ge hn
  exact ⟨j,hj,hl,hu,hJ j hj,fun S => forced (hJ j hj)
    (good_range (hJ j hj).ready hl hu) hf⟩

end
end RedCut


end A262954
