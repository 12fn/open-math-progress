import AAprice
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


noncomputable def scalePrice (R : ℕ) : ℝ := holePrice (boostMod * R)

lemma boost_top : Tendsto (fun R : ℕ => boostMod*R) atTop atTop :=
  tendsto_atTop_mono (f:=id) (fun _ => Nat.le_mul_of_pos_left _ boostMod_pos) tendsto_id

set_option maxRecDepth 5000 in
lemma price_bounds :
    ∀ᶠ R : ℕ in atTop, 1 ≤ scalePrice R ∧ scalePrice R ≤ reserve R := by
  filter_upwards [boost_top.eventually (eventually_ge_atTop 2),
    boost_top.eventually (log_error (c:=1/256^2) (by norm_num) 0)] with R h he
  let Z := boostMod*R
  have hz : (2:ℝ) ≤ Z := by exact_mod_cast h
  have hl := Real.log_le_log (by norm_num : (0:ℝ) < 2) hz
  have h0 : (0:ℝ) ≤ Z := Nat.cast_nonneg _
  change 10*Real.log Z+0 ≤ (1:ℝ)/256^2 * Z at he
  rw [reserve,← Nat.cast_mul]
  change 1 ≤ 2*256^2 * (Z:ℝ) * Real.log Z ∧
    2*256^2 * (Z:ℝ) * Real.log Z ≤ 2*(Z:ℝ)^2
  constructor
  · have hh : (1:ℝ)/2 ≤ Real.log Z := by linarith [Real.log_two_gt_d9]
    linarith only [mul_le_mul hz hh (by norm_num) h0]
  · linarith only [mul_le_mul_of_nonneg_left he h0,sq_nonneg (Z:ℝ)]

set_option maxRecDepth 5000 in
lemma many_small_progressions :
    ∀ᶠ R : ℕ in atTop, ∀ q ∈ holeWindow (boostMod*R),
      mass (apPrimes (sizeR R) q) ≤ 1/4 := by
  filter_upwards [ap_initial] with R ha q hq
  obtain ⟨hl,_,hp⟩ := holeWindow_spec.mp hq
  refine (ha q hp.pos (Nat.coprime_one_right _)).trans ?_
  rw [Nat.totient_prime hp]
  have h1 : 400*(bandBase:ℝ)*R ≤ ((q-1:ℕ):ℝ) := by
    rw [boostMod] at hl
    exact_mod_cast (show 400*bandBase*R ≤ q-1 by omega)
  have hqp := Nat.sub_pos_of_lt hp.one_lt
  rw [div_le_iff₀ (by positivity)]
  linarith only [h1]

set_option maxRecDepth 5000 in
lemma window_fits :
    ∀ᶠ R : ℕ in atTop, (256*(boostMod*R))^2 ≤ smoothCap R := by
  filter_upwards [eventually_ge_atTop ((256*boostMod)^2),eventually_ge_atTop 1]
    with R hr hr1
  rw [← mul_assoc,mul_pow]
  exact (Nat.mul_le_mul_right _ hr).trans
    ((show R*R^2 = R^3 by ring).le.trans
      ((Nat.pow_le_pow_right hr1 (by decide : 3 ≤ 5)).trans
        (Nat.lt_two_pow_self (n:=R^5)).le))

lemma packed_many :
    ∀ᶠ R : ℕ in atTop, mass (packed (sizeR R) (smoothCap R)) +
        Real.log (sizeR R) / scalePrice R ≤
      1 + Real.log (sizeR R) + Real.log (smoothCap R) := by
  filter_upwards [boost_top.eventually (eventually_ge_atTop 2),
    boost_top.eventually window_upper,boost_top.eventually window_lower,
    size_tendsto.eventually (eventually_ge_atTop 1),window_fits,many_small_progressions]
    with R hz hu hl hx hm ha
  exact allHoles_packed hz hx hu.1 hl hm ha
#print axioms packed_many
end OMA.A277312
