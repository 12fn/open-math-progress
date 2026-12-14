import Bpool
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

noncomputable def cellCost := 4 * feeCost^3 * Real.exp 10 * 4000^2

lemma cellCost_pos : 0 < cellCost := by
  have := feeCost_pos
  unfold cellCost
  positivity

lemma exp_three (i : ℕ) : (i:ℝ)^2 * Real.exp (-(3*(i:ℝ))) ≤ (1/2:ℝ)^i := by
  have h1 : (i:ℝ) ≤ 2^i := by exact_mod_cast (Nat.lt_two_pow_self (n := i)).le
  have h2 : Real.exp 3 ≥ 8 := by
    apply (Real.log_le_iff_le_exp (by norm_num : (0:ℝ) < 8)).mp
    rw [show (8:ℝ) = 2^3 by norm_num,Real.log_pow]; push_cast
    linarith [Real.log_two_lt_d9]
  rw [Real.exp_neg,mul_comm 3,Real.exp_nat_mul,← div_eq_mul_inv]
  calc
    _ ≤ ((2:ℝ)^i)^2/8^i := by gcongr
    _ = _ := by rw [← pow_mul,mul_comm i,pow_mul,← div_pow]; norm_num

def Budget (R i : ℕ) (d : ℝ) (A : Finset ℕ) :=
  Real.exp (mass (smallMods R)) * mass A ≤ d * Real.exp (-(3*(i:ℝ))) * Real.log (sizeR R)

lemma budget_numeric {R i : ℕ} (hr : High R) (hi : i ∈ Icc 1 R)
    {Y : ℕ} {d : ℝ} (hd : 0 ≤ d) {A : Finset ℕ} (hb : Budget R i d A) :
    Real.log (sizeR R) * (4 * Y * fiberW R * (∑ m ∈ A, (m:ℝ)⁻¹) /
      (Real.log (lev R i))^2) ≤ cellCost * Y * d * (1/2:ℝ)^i := by
  let M := mass (smallMods R)
  let V := Real.log (lev R i)
  let L := Real.log (sizeR R)
  have hv : 0 < V := Real.log_pos (by exact_mod_cast ((level_ge R).trans (lev_bounds hi).1))
  have hl : 0 ≤ L := log_nat_nonneg _
  have hcost := feeCost_pos
  have hw := fiberW_bound hr
  have hlog : L ≤ (4000*i:ℝ) * V := log_lev hi
  have h1 : mass A = ∑ m ∈ A, (m:ℝ)⁻¹ := by simp [mass,one_div]
  have h2 := mass_nonneg A
  rw [← h1]
  calc
    _ ≤ L * (4 * Y * (feeCost^3 * Real.exp 10 * Real.exp M) * mass A / V^2) := by
      apply mul_le_mul_of_nonneg_left _ hl
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw (by positivity)) h2) (sq_nonneg _)
    _ = L * (4 * Y * (feeCost^3 * Real.exp 10) * (Real.exp M * mass A) / V^2) := by ring
    _ ≤ (4000*i:ℝ) * V * (4 * Y * (feeCost^3 * Real.exp 10) *
        (d * Real.exp (-(3*(i:ℝ))) * ((4000*i:ℝ)*V)) / V^2) := by
      have h3 : Real.exp M * mass A ≤ d * Real.exp (-(3*(i:ℝ))) * ((4000*i:ℝ)*V) :=
        le_trans hb (mul_le_mul_of_nonneg_left hlog (by positivity))
      gcongr
    _ = cellCost * Y * d * ((i:ℝ)^2 * Real.exp (-(3*(i:ℝ)))) := by
      unfold cellCost
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (exp_three i)
      (by have := cellCost_pos; positivity)

lemma budget_cell {R Y i : ℕ} (hr : High R) (hi : i ∈ Icc 1 R)
    (hY : sizeR (R-1) ≤ Y) (hy : Y ≤ sizeR R) {d : ℝ} (hd : 0 ≤ d)
    {A : Finset ℕ} (ha : A ⊆ fullPool R Y i) (hb : Budget R i d A) :
    Real.log (sizeR R) * ((preciseCover R Y (lev R i) A).card:ℝ) ≤
      cellCost * Y * d * (1/2:ℝ)^i + Real.log (sizeR R) * ((Y:ℝ)/(levelR R:ℝ)^10) := by
  classical
  have hu := (level_ge R).trans (lev_bounds hi).1
  have hr' := hr.hr
  have hY2 : 2 ≤ Y := by have := block_lower (show 1 ≤ R by omega); have := level_ge R; omega
  have hτ : ∀ m ≤ Y, (divs Y m).card ≤ lev R i ^ 350 := fun m h =>
    (card_le_card (divs_mono hy)).trans ((divs_uniform hr.hr (h.trans hy)).trans
      (Nat.pow_le_pow_left (lev_bounds hi).1 _))
  have hmc : A ⊆ multiCo (smallMods R) R Y i := ha.trans (filter_subset _ _)
  have ho (m : ℕ) (hm : m ∈ A) := (mem_filter.mp (hmc hm)).2.2.2.2.2
  have hu' := preciseCover_count hY2 hu hτ (hmc.trans (filter_subset _ _)) ho hy hr
    (fun _ h => (mem_filter.mp (ha h)).2)
  have hL := log_nat_nonneg (sizeR R)
  refine (mul_le_mul_of_nonneg_left hu' hL).trans ?_
  rw [mul_add]
  have := level_ge R
  exact add_le_add (budget_numeric hr hi hd hb)
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (lev_bounds hi).1) _)) hL)
#print axioms budget_cell
