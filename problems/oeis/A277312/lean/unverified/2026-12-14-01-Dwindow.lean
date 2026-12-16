import Doverlap
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

structure Horizon (n T : ℕ) (b : ℝ) : Prop where
  large : 1000 ≤ n
  nt : n ≤ T
  ok : ∀ R ≥ n, Ready R
  pos : 0 < b
  small : b ≤ n
  charge : (T:ℝ) * (stepCost * (1 / b^2)) ≤ overlapCap
  enough : 1 ≤ tolerance debit * T
  error : b + 10000 * ((T:ℝ)/256) ≤ (n:ℝ)^2
  slope : b * Real.log T ≤ T

def Under (T : ℕ) (W : Finset ℕ) :=
  ∀ S ⊆ W, Independent S → Real.exp (mass S) ≤ T / (256 : ℝ)

def Spread (W : Finset ℕ) (T r : ℕ) (b : ℝ) (F : ℕ → Finset ℕ) :=
  (∀ i ∈ range (T^2), Stage W r (F i)) ∧
  (∀ i ∈ range (T^2), ∀ j ∈ range (T^2), i ≠ j →
    mass (F i ∩ F j) ≤ r * (stepCost * (1 / b^2)))

lemma Spread.cap {W : Finset ℕ} {n T r : ℕ} {b : ℝ} {F : ℕ → Finset ℕ}
    (hs : Spread W T r b F) (hu : Horizon n T b) (ht : r ≤ T)
    {i j : ℕ} (hi : i ∈ range (T^2)) (hj : j ∈ range (T^2)) (hne : i ≠ j) :
    mass (F i ∩ F j) ≤ overlapCap :=
  (hs.2 i hi j hj hne).trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht)
    (mul_nonneg stepCost_pos.le (by positivity))).trans hu.charge)

lemma Spread.prepare {W : Finset ℕ} {n T r : ℕ} {b : ℝ} {F : ℕ → Finset ℕ}
    (hs : Spread W T r b F) (hu : Horizon n T b) {w : ℕ → ℕ}
    (hw : Protected w W T) (ht : r+1 ≤ T) (hc : Under T W) :
    Balanced (universeAt (r+1)) (range (T^2)) F (tolerance debit) := by
  have hp := tolerance_pos debit_pos
  have ht0 : 0 < T := by omega
  refine ⟨hp,by rw [card_range]; positivity,?_,?_,?_⟩
  · intro i hi
    have ha := (hs.1 i hi).mono (Nat.le_succ _)
    apply ha.universe
    refine ⟨ha.1,fun p h => ⟨ha.2.2 p h,?_⟩⟩
    have hh := hw.big p (ha.2.1 h)
    exact lt_of_le_of_lt (((Nat.sqrt_le_self _).trans ht).trans
      (Nat.le_self_pow (by decide) _)) hh
  · intro i hi
    rw [card_range,Nat.cast_pow]
    refine (subsetSum_bound (le_refl _)).trans
      ((hc _ (hs.1 i hi).2.1 (hs.1 i hi).1).trans ?_)
    nlinarith only [mul_le_mul_of_nonneg_right hu.enough (Nat.cast_nonneg (α:=ℝ) T),
      Nat.cast_nonneg (α:=ℝ) T]
  · intro i hi j hj hne
    refine (subsetSum_bound (hs.cap hu (by omega) hi hj hne)).trans ?_
    rw [overlapCap,Real.exp_log (by positivity)]

lemma Horizon.energy_le {n T : ℕ} {b : ℝ} (hu : Horizon n T b)
    {S W : Finset ℕ} (hc : Under T W) (hs : S ⊆ W) (hi : Independent S) :
    energy b S ≤ 41 * (T:ℝ) := by
  have ht : 0 < T := lt_of_lt_of_le (lt_of_lt_of_le (by decide) hu.large) hu.nt
  have he := hc S hs hi
  have hm : mass S ≤ Real.log T := Real.exp_le_exp.mp (by
    rw [Real.exp_log (by positivity)]
    linarith [Nat.cast_nonneg (α:=ℝ) T])
  have h1 := (mul_le_mul_of_nonneg_left hm hu.pos.le).trans hu.slope
  unfold energy
  linarith [Nat.cast_nonneg (α:=ℝ) T]
#print axioms Spread.prepare
end OMA.A277312
