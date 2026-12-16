import Bbudget
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

structure Ready (R : ℕ) : Prop extends High R where
  large : 1 ≤ Real.log (sizeR R)
  skip : ∀ Y : ℕ, sizeR (R-1) ≤ Y → Y ≤ sizeR R →
    2 * (R:ℝ)^2 * Real.log (sizeR R) * (skipK R Y).card ≤ Y
  err : 2*(R:ℝ)^3 * Real.log (sizeR R) ≤ (levelR R:ℝ)^10

lemma ready_top : ∀ᶠ R : ℕ in atTop, Ready R := by
  filter_upwards [high_top,log_size_top.eventually (eventually_ge_atTop 1),
    skip_light 2 (by norm_num),level_error (C:=2) (by norm_num)] with R hr hl hs he
  refine ⟨hr,hl,hs,?_⟩
  have hrv : (R:ℝ) ≤ levelR R := by
    have h0 := Nat.lt_two_pow_self (n := 4*(R+1))
    have h1 := Nat.lt_two_pow_self (n := 2^(4*(R+1)))
    exact_mod_cast (show R ≤ levelR R by unfold levelR; omega)
  have hv : (1:ℝ) < levelR R := by exact_mod_cast level_ge R
  refine le_trans ?_ (pow_le_pow_right₀ hv.le (by decide : 5 ≤ 10))
  rw [show 5 = 3+2 from rfl,pow_add,mul_comm 2,mul_assoc]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) hrv _) he
    (by have := log_nat_nonneg (sizeR R); positivity) (by positivity)

noncomputable def selected (R Y : ℕ) (A : ℕ → Finset ℕ) :=
  skipK R Y ∪ (Icc 1 R).biUnion fun i => preciseCover R Y (lev R i) (A i)

lemma budget_total {R Y : ℕ} (hr : Ready R) (hY : sizeR (R-1) ≤ Y) (hy : Y ≤ sizeR R)
    {d : ℝ} (hd : 0 ≤ d) {A : ℕ → Finset ℕ}
    (ha : ∀ i ∈ Icc 1 R, A i ⊆ fullPool R Y i ∧ Budget R i d (A i)) :
    Real.log (sizeR R) * ((selected R Y A).card:ℝ) ≤
      (2 * cellCost * d + 1/(R:ℝ)^2) * Y := by
  let L := Real.log (sizeR R)
  let E := L*((Y:ℝ)/(levelR R:ℝ)^10)
  let B (i : ℕ) := preciseCover R Y (lev R i) (A i)
  have hL : 0 ≤ L := log_nat_nonneg _
  have hR : (0:ℝ) < R := by exact_mod_cast (show 0 < R by have := hr.hr; omega)
  have hV := level_ge R
  have herr : (R:ℝ) * E ≤ Y/(2 * (R:ℝ)^2) := by
    unfold E L
    rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hr.err (Nat.cast_nonneg (α:=ℝ) Y)]
  have hs : L * (skipK R Y).card ≤ Y/(2 * (R:ℝ)^2) := by
    rw [le_div_iff₀ (by positivity)]
    unfold L
    linarith only [hr.skip Y hY hy]
  have hsum : L * (((Icc 1 R).biUnion B).card:ℝ) ≤
      cellCost * Y * d * 2 + (R:ℝ) * E := by
    refine (mul_le_mul_of_nonneg_left (card_biUnion_real _ _) hL).trans ?_
    rw [mul_sum]
    refine (sum_le_sum (fun i hi =>
      budget_cell hr.toHigh hi hY hy hd (ha i hi).1 (ha i hi).2)).trans ?_
    rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
    exact add_le_add (mul_le_mul_of_nonneg_left (half_series R) (by
      have := cellCost_pos; positivity)) le_rfl
  have hu : ((selected R Y A).card:ℝ) ≤
      ((skipK R Y).card:ℝ) + (((Icc 1 R).biUnion B).card:ℝ) := by
    exact_mod_cast card_union_le (skipK R Y) ((Icc 1 R).biUnion B)
  refine (mul_le_mul_of_nonneg_left hu hL).trans ?_
  rw [mul_add]
  refine (add_le_add hs hsum).trans ?_
  have heq : (2 * cellCost * d + 1/(R:ℝ)^2) * Y =
      Y/(2*(R:ℝ)^2) + (cellCost * Y * d * 2 + Y/(2*(R:ℝ)^2)) := by ring
  rw [heq]
  exact add_le_add le_rfl (add_le_add le_rfl herr)

#print axioms budget_total
