import R22
namespace A239428.Frequency
open OMA.S_oeis_a239428 A239428.Sift
open Triple (order depth large)
open Filter Finset
open Real (log)

theorem optimize {N E G F k : ℕ} (hn : 0 < N) (hk : 1 ≤ k) (he : N ≤ 8*k^2*E)
    (hg : E ≤ G) (hf : G ≤ 2*F)
    (hs : ∀ H : ℕ, H ≤ k → 2*G < H*E →
      (N:ℝ) ≤ coef*F*(H:ℝ)^2 * weight k^4) :
    (N:ℝ)^3 ≤ (32^3+48^2*coef) * (F:ℝ)^3 * (k:ℝ)^4 * weight k^4 := by
  have hp : 0 < E := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,mul_zero] at he
    omega
  have hw := weight_ge k
  have hc := coef_pos
  let H := 2*G/E+1
  rcases le_or_gt H k with hh|hh
  · have ha : 2*G < H*E := by
      unfold H
      rw [mul_comm _ E]
      exact Nat.lt_mul_div_succ _ hp
    have hl : H*E ≤ 3*G := by
      unfold H
      rw [add_mul,mul_comm (2*G/E),one_mul]
      have ht := Nat.mul_div_le (2*G) E
      omega
    have hx : H*N ≤ 48*F*k^2 := by
      linarith only [Nat.mul_le_mul_left H he,Nat.mul_le_mul_right (k^2) hl,
        Nat.mul_le_mul_right (k^2) hf]
    have hu : (H:ℝ)*N ≤ 48*F*(k:ℝ)^2 := by exact_mod_cast hx
    have ht := pow_le_pow_left₀ (by positivity) hu 2
    linarith only [mul_le_mul_of_nonneg_right (hs H hh ha) (sq_nonneg (N:ℝ)),
      mul_le_mul_of_nonneg_left ht (show 0 ≤ coef*F*weight k^4 by positivity),
      show 0 ≤ (F:ℝ)^3*(k:ℝ)^4*weight k^4 by positivity]
  · have hs : k*E ≤ 2*G := (Nat.le_div_iff_mul_le hp).mp (by unfold H at hh;omega)
    have ht : N ≤ 32*F*k := by
      linarith only [he,Nat.mul_le_mul_right k hs,Nat.mul_le_mul_right k hf]
    have hu : (N:ℝ) ≤ 32*F*(k:ℝ) := by exact_mod_cast ht
    have hm : (1:ℝ) ≤ k := by exact_mod_cast hk
    have hw' := one_le_pow₀ hw (n := 4)
    have hx := pow_le_pow_right₀ hm (by decide : 3 ≤ 4)
    linarith only [pow_le_pow_left₀ (by positivity) hu 3,
      mul_le_mul_of_nonneg_left hx (show 0 ≤ (F:ℝ)^3 by positivity),
      mul_le_mul_of_nonneg_left hw' (show 0 ≤ (F:ℝ)^3*(k:ℝ)^4 by positivity),
      show 0 ≤ coef*(F:ℝ)^3*(k:ℝ)^4*weight k^4 by positivity]

theorem frequency :
    ∀ᶠ N : ℕ in atTop, (N:ℝ)^3 ≤
      (32^3+48^2*coef) * ((targets N).card:ℝ)^3 * (order N:ℝ)^4 * weight (order N)^4 := by
  filter_upwards [enough,Triple.order_tends.eventually (eventually_ge_atTop 1600),
    eventually_gt_atTop 0] with N he hk hn
  apply optimize hn (by omega) he (card_le_card (enters_sub N)) (population_le hn he)
  intro H hh ha
  have hs := short_count hn (hh.trans (Nat.log_le_self _ _)) ha
  apply squeeze hk hh
  linarith only [he,Nat.mul_le_mul_left ((order N)^2) hs]
end A239428.Frequency
#print axioms A239428.Frequency.frequency
