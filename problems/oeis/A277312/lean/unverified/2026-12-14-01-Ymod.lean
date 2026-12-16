import Yloss
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


def boostMod : ℕ := 400*bandBase
def smoothCap (R : ℕ) := 2^(R^5 : ℕ)
noncomputable def reserve (R : ℕ) : ℝ := 2*((boostMod:ℝ)*R)^2

lemma boostMod_pos : 0 < boostMod := by unfold boostMod; have := base_ge; omega
lemma smoothCap_pos (R : ℕ) : 0 < smoothCap R := by unfold smoothCap; positivity
lemma reserve_ge {R : ℕ} (hr : 1 ≤ R) : 1 ≤ reserve R := by
  have h : (1:ℝ) ≤ (boostMod:ℝ)*R := by exact_mod_cast Nat.mul_pos boostMod_pos hr
  unfold reserve
  nlinarith

set_option maxRecDepth 5000 in
lemma select_modulus : ∀ᶠ R : ℕ in atTop,
    ∃ q : ℕ, q.Prime ∧ q ≤ boostMod * R ∧ mass (apPrimes (sizeR R) q) ≤ 1/2 := by
  filter_upwards [ap_initial,eventually_ge_atTop 1] with R ha hr
  have hb : 0 < bandBase := by have := base_ge; omega
  obtain ⟨q,hq,hl,hu⟩ := Nat.exists_prime_lt_and_le_two_mul
    (200*bandBase*R) (by positivity)
  refine ⟨q,hq,by rw [boostMod]; linarith only [hu],?_⟩
  refine (ha q hq.pos (Nat.coprime_one_right _)).trans ?_
  rw [Nat.totient_prime hq]
  have h1 : 200*(bandBase:ℝ)*R ≤ ((q-1:ℕ):ℝ) := by
    exact_mod_cast (show 200*bandBase*R ≤ q-1 by omega)
  have hqp : 0 < q-1 := Nat.sub_pos_of_lt hq.one_lt
  rw [div_le_iff₀ (by positivity)]
  linarith only [h1]

lemma reserve_upper {R : ℕ} (hr : 2*boostMod^2 ≤ R) :
    reserve R ≤ (R:ℝ)^3 := by
  have hc : 2*(boostMod:ℝ)^2 ≤ R := by exact_mod_cast hr
  unfold reserve
  linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg (R:ℝ))]

lemma smoothCap_large {R : ℕ} (hr : 2*boostMod^2 ≤ R) (hr1 : 1 ≤ R) :
    (boostMod*R)^2 ≤ smoothCap R := by
  have he : (boostMod*R)^2 ≤ R^3 := by
    rw [mul_pow,show R^3 = R*R^2 by ring]
    exact Nat.mul_le_mul_right _ (by omega)
  exact he.trans ((Nat.pow_le_pow_right hr1 (by decide : 3 ≤ 5)).trans
    (Nat.lt_two_pow_self (n:=R^5)).le)

lemma packed_reserve :
    ∀ᶠ R : ℕ in atTop, mass (packed (sizeR R) (smoothCap R)) +
        Real.log (sizeR R) / reserve R ≤
      1 + Real.log (sizeR R) + Real.log (smoothCap R) := by
  filter_upwards [select_modulus,eventually_ge_atTop (2*boostMod^2),
    eventually_ge_atTop 1,size_tendsto.eventually (eventually_ge_atTop 1)]
    with R hm hr hr1 hx
  obtain ⟨q,hq,hu,hh⟩ := hm
  refine le_trans ?_ (packed_loss hx hq ((Nat.pow_le_pow_left hu _).trans
    (smoothCap_large hr hr1)) hh)
  have := hq.pos
  refine add_le_add le_rfl (div_le_div_of_nonneg_left (log_nat_nonneg _) (by positivity) ?_)
  unfold reserve
  exact_mod_cast Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hu 2)
#print axioms packed_reserve
end OMA.A277312
