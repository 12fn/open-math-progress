import Cpair
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

structure Setup (n T : ℕ) : Prop where
  large : 1000 ≤ n
  bound : n ≤ T
  ok : ∀ R ≥ n, Ready R
  small : stepCost * (1 / (n:ℝ)) ≤ overlapCap
  enough : 1 ≤ tolerance debit * T
  upper : ∀ R ≥ n, R ≤ T → ∀ S, TailSet R S → 10000 * subsetSum S ≤ R

lemma Stage.tail {n T R : ℕ} (_hu : Setup n T) {W S : Finset ℕ} {w : ℕ → ℕ}
    (hw : Protected w W T) (hs : Stage W R S) (hrt : R ≤ T) :
    TailSet R S := by
  refine ⟨hs.1, fun p hp => ⟨hs.2.2 p hp,?_⟩⟩
  have h : R.sqrt ≤ T^10 := ((Nat.sqrt_le_self R).trans hrt).trans (Nat.le_self_pow (by decide) T)
  exact h.trans_lt (hw.big p (hs.2.1 hp))

lemma Stage.mono {W S : Finset ℕ} {r R : ℕ} (hs : Stage W r S) (h : r ≤ R) :
    Stage W R S := ⟨hs.1,hs.2.1,fun p hp => (hs.2.2 p hp).trans h⟩

lemma Stage.universe {W S : Finset ℕ} {R : ℕ} (hs : Stage W R S)
    (ht : TailSet R S) : S ⊆ universeAt R :=
  Finset.subset_sdiff.mpr ⟨hs.1.bounded hs.2.2,disjoint_left.mpr
    fun p hp h => (ht.2 p hp).2.not_ge (small_mem.mp h).2.1⟩

def InRange (W : Finset ℕ) (n T r : ℕ) (F : ℕ → Finset ℕ) :=
  (∀ i ∈ range (T^2), Stage W r (F i)) ∧
  (∀ i ∈ range (T^2), ∀ j ∈ range (T^2), i ≠ j →
    mass (F i ∩ F j) ≤ stepCost * (1 / (n:ℝ) - 1 / (r:ℝ)))

lemma InRange.cap {W : Finset ℕ} {n T r : ℕ} {F : ℕ → Finset ℕ} (hs : InRange W n T r F)
    (hu : Setup n T) {i j : ℕ} (hi : i ∈ range (T^2)) (hj : j ∈ range (T^2)) (hne : i ≠ j) :
    mass (F i ∩ F j) ≤ overlapCap :=
  (hs.2 i hi j hj hne).trans ((mul_le_mul_of_nonneg_left
    (sub_le_self _ (by positivity)) stepCost_pos.le).trans hu.small)

lemma InRange.prepare {W : Finset ℕ} {n T r : ℕ} {F : ℕ → Finset ℕ} (hs : InRange W n T r F)
    (hu : Setup n T) {w : ℕ → ℕ} (hw : Protected w W T) (hr : n ≤ r) (ht : r+1 ≤ T) :
    Balanced (universeAt (r+1)) (range (T^2)) F (tolerance debit) ∧
      ∀ i ∈ range (T^2), share (r+1) (F i) ≤ 1 := by
  have hb (i : ℕ) (hi : i ∈ range (T^2)) : TailSet (r+1) (F i) :=
    ((hs.1 i hi).mono (Nat.le_succ _)).tail hu hw ht
  have hc (i : ℕ) (hi : i ∈ range (T^2)) :=
    hu.upper (r+1) (by omega) ht (F i) (hb i hi)
  have ht0 : 0 < T := by omega
  have hp := tolerance_pos debit_pos
  refine ⟨⟨hp,by rw [card_range]; positivity,?_,?_,?_⟩,?_⟩
  · exact fun i hi => ((hs.1 i hi).mono (Nat.le_succ _)).universe (hb i hi)
  · intro i hi
    rw [card_range,Nat.cast_pow]
    have hle : ((r+1:ℕ):ℝ) ≤ T := by exact_mod_cast ht
    nlinarith only [hc i hi,hle,subsetSum_nonneg (F i),
      mul_le_mul_of_nonneg_right hu.enough (Nat.cast_nonneg (α:=ℝ) T)]
  · intro i hi j hj hne
    refine (subsetSum_bound (hs.cap hu hi hj hne)).trans ?_
    rw [overlapCap,Real.exp_log (by positivity)]
  · intro i hi
    exact (div_le_one (by positivity)).mpr (hc i hi)

lemma charge_step {r : ℕ} (hr : 0 < r) (n : ℕ) :
    stepCost * (1 / (n:ℝ) - 1 / (r:ℝ)) + stepCost * (1 / ((r+1:ℕ):ℝ)^2) ≤
      stepCost * (1 / (n:ℝ) - 1 / ((r+1:ℕ):ℝ)) := by
  rw [← mul_add,Nat.cast_add_one]
  apply mul_le_mul_of_nonneg_left _ stepCost_pos.le
  have h : 1 / ((r:ℝ)+1)^2 ≤ 1/(r:ℝ) - 1/((r:ℝ)+1) := by
    field_simp
    linarith
  linarith
#print axioms InRange.prepare
