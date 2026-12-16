import Wmass
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


def tileWidth (R : ℕ) := 2^(R^2 : ℕ)
def layerTest (P : ℕ → Prop) (D k : ℕ) := P k ∧ layers k = D
noncomputable def tileOut (P : ℕ → Prop) (R Y : ℕ) :=
  (Icc 1 (peers R)).biUnion fun D =>
    (failedTiles (R/10) (layerTest P D) (tileWidth R) Y).image gapPrime

lemma tileWidth_pos (R : ℕ) : 0 < tileWidth R := by unfold tileWidth; positivity

lemma tile_budget {R Y : ℕ} (hr : 100 ≤ R) (hy : Y ≤ sizeR R)
    (hx : 1 ≤ Real.log (sizeR R)) (hu : logScale R ≤ 5*R) (h0 : 1 ≤ Y) :
    Real.exp (10*R)*peers R*(2*(1+Real.log Y)) ≤ (tileWidth R:ℝ) := by
  have h1 : 0 < 1+Real.log Y := by linarith [log_nat_nonneg Y]
  have hh := Real.log_le_log (by positivity : (0:ℝ) < Y) (Nat.cast_le.mpr hy)
  have he := (Real.log_le_log h1 (add_le_add_right hh 1)).trans (log_add_le hx)
  change _ ≤ 1+logScale R at he
  have hr' : (100:ℝ) ≤ R := by exact_mod_cast hr
  have hp := peers_pos R
  unfold tileWidth
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) (by positivity),
    Nat.cast_pow,Real.log_pow,Real.log_exp]
  push_cast
  nlinarith only [hr',hu,he,Real.log_two_lt_d9,(log_peers (by omega : 20 ≤ R)).2,
    mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (sq_nonneg (R:ℝ))]

lemma tileOut_sum (P : ℕ → Prop) {R Y : ℕ} (hw : 2*(1+Real.log Y) ≤ (tileWidth R:ℝ)) :
    ((tileOut P R Y).card:ℝ)*tileWidth R ≤ peers R * (2*Y*(1+Real.log Y)) := by
  have hh := tileWidth_pos R
  have hl := log_nat_nonneg Y
  refine union_with_cost (by positivity) (by positivity) (by simp [Nat.card_Icc]) ?_
  intro D _
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_image_le)
    (Nat.cast_nonneg _)).trans (failedTiles_count _ _ hw)

lemma tileOut_light (P : ℕ → Prop) : Light (tileOut P) := by
  intro C hc
  filter_upwards [light_factor hc,loglog_upper,
    log_size_top.eventually (eventually_ge_atTop 1),eventually_ge_atTop 100]
    with R hf hu hx hr Y hY hy
  have h0 : 1 ≤ Y := by have := level_ge R; have := block_lower (by omega : 1 ≤ R); omega
  have he := tile_budget hr hy hx hu h0
  have hP : (1:ℝ) ≤ peers R := by exact_mod_cast peers_pos R
  have h1 : 1 ≤ Real.exp (10*R) := Real.one_le_exp (by positivity)
  have hl := log_nat_nonneg Y
  have hw : 2*(1+Real.log Y) ≤ (tileWidth R:ℝ) :=
    le_trans (le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le h1 hP)) he
  have ht := tileOut_sum P hw
  refine (mul_le_mul_of_nonneg_right hf (Nat.cast_nonneg _)).trans ?_
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr (tileWidth_pos R) : (0:ℝ)<tileWidth R)
  linarith only [mul_le_mul_of_nonneg_left ht (Real.exp_pos (10*R)).le,
    mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) Y)]
#print axioms tileOut_light
end OMA.A277312
