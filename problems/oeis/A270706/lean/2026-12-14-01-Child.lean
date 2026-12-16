import Movement
namespace A270706.Level
open Finset Real Filter Moment
set_option exponentiation.threshold 5000
noncomputable section
open scoped Classical

open Grid
def Claim (E : Finset ℕ) (X D R B i : ℕ) := ∀ d : ℕ, 0 < d → d ≤ R →
    d.Coprime 5 → (∀ p ∈ small B, d.Coprime p) →
    (idx i:ℝ)*log B ≤ 40*log ((R:ℝ)/d) →
    ∀ up : Bool, drift up E X D d B ≤ mass E X d B * loss up i

lemma start {t H R D i B : ℕ} (E : Finset ℕ) (X : ℕ) (ht : 1 < t)
    (hD : R*(t^(3*H))^240 ≤ D) (hi : 2 ≤ i) (hh : i ≤ 435)
    (hB : 7 ≤ B) (h : B ≤ t^(3*H) ∨ i = 435) : Claim E X D R B i := by
  intro d hd hdR hc5 hc hz up
  have hRD : R ≤ D :=
    (Nat.le_mul_of_pos_right _ (by positivity : 0 < (t^(3*H))^240)).trans hD
  have hw := window_small hB
  have hN : (B:ℝ)^240 ≤ (D:ℝ)/d := by
    rcases h with h|rfl
    · rw [le_div_iff₀ (by positivity : (0:ℝ) < d),mul_comm]
      exact_mod_cast (Nat.mul_le_mul hdR (Nat.pow_le_pow_left h 240)).trans hD
    have hr : 0 < R := hd.trans_le hdR
    apply le_trans _ (div_le_div_of_nonneg_right (by exact_mod_cast hRD : (R:ℝ) ≤ D) (by positivity))
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow]
    rw [show idx 435 = 9600 by decide] at hz
    push_cast at hz ⊢
    linarith

  have hf := (prelim_small hw hN).trans (loss_min hi hh up)
  have ha := (preliminary E X D _ B hw d hd (hdR.trans hRD) hc5 hc).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hf (M_nn (wa hw) E X d)))
  rw [drift]
  dsimp only [mass,primes]
  split <;> linarith [abs_le.mp ha]

lemma lag_bounds {i : ℕ} (hi : 42 ≤ i) (hh : i < 435) :
    2 ≤ lag i ∧ lag i ≤ 435 ∧ idx (lag i) + 40 = idx i := by
  unfold lag idx
  split_ifs <;> omega

lemma child {E : Finset ℕ} {X R D i B p d : ℕ} (up : Bool) (hi : 42 ≤ i) (hh : i < 435)
    (hp : p+1 ∈ small B) (hd : 0 < d) (hdR : d ≤ R) (hc5 : d.Coprime 5)
    (hc : ∀ q ∈ small B, d.Coprime q)
    (hz : (idx i:ℝ)*log B ≤ 40*log ((R:ℝ)/d)) (h : Claim E X D R p (lag i)) :
    drift up E X D (d*(p+1)) p ≤ mass E X (d*(p+1)) p * loss up (lag i) := by
  obtain ⟨hl,hi',h5⟩ := small_spec.mp hp
  have hR := hd.trans_le hdR
  have hp0 : 0 < p := by omega
  have h1 : log p ≤ log (↑(p+1:ℕ):ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ p)
  have h2 : log (↑(p+1:ℕ):ℝ) ≤ log B :=
    Real.log_le_log (by positivity) (by exact_mod_cast hl)
  have h3 := Real.log_nonneg (show (1:ℝ) ≤ B by exact_mod_cast (show 1 ≤ B by omega))
  rw [←(lag_bounds hi hh).2.2,Nat.cast_add,Nat.cast_ofNat] at hz
  have h4 : log (↑(p+1:ℕ):ℝ) ≤ log ((R:ℝ)/d) := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (idx (lag i))) h3]
  have h6 := (Real.log_le_log_iff (by positivity) (by positivity)).mp h4
  rw [le_div_iff₀ (by positivity),mul_comm] at h6
  refine h _ (by positivity) (by exact_mod_cast h6)
    (Nat.coprime_mul_iff_left.mpr ⟨hc5,(Nat.coprime_primes hi'.1 (by decide : Nat.Prime 5)).mpr h5.ne'⟩)
    ?_ ?_ up
  · intro q hq
    have hq' := small_spec.mp hq
    exact Nat.coprime_mul_iff_left.mpr ⟨hc q (small_mono (by omega) hq),
      (Nat.coprime_primes hi'.1 hq'.2.1.1).mpr (by omega)⟩
  · rw [Nat.cast_mul,←div_div,Real.log_div (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_left (h1.trans h2) (Nat.cast_nonneg (α := ℝ) (idx (lag i)))]

end
end A270706.Level
