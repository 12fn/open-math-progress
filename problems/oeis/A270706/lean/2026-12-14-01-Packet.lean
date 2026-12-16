import FewX
namespace A270706.Pocket
open Finset Real Filter Smooth Average Curve
open scoped Topology
set_option exponentiation.threshold 5000
noncomputable section
open scoped Classical

def ceilingK (B : ℕ) := B^rangePower
structure Large (B : ℕ) : Prop where
  hb : 12000 ≤ B
  hS : Slow B
  hF : ∀ X ≥ B, Flat X
  hP : 1 ≤ penalty B
  hp : 128 * penalty B ≤ B
  hK : penalty (ceilingK B) ≤ B

lemma penalty_sq : ∀ᶠ B : ℕ in atTop, (penalty B)^2 ≤ B := by
  filter_upwards [scaled_log 38403 (degree*2)] with B h
  rw [pow_mul] at h
  exact h

lemma large_late : ∀ᶠ B : ℕ in atTop, Large B := by
  obtain ⟨x₀,h₀⟩ := eventually_atTop.mp flat_late
  filter_upwards [slow_late,eventually_ge_atTop x₀,eventually_ge_atTop (128^2),
    penalty_sq, Fourier.scaled_penalty rangePower] with b hs hb hh hp hk
  have hv : (128:ℝ)^2 ≤ b := by exact_mod_cast hh
  have he := log_large (by omega : 7 ≤ b)
  refine ⟨by omega,hs,fun X hX => h₀ X (hb.trans hX),?_,?_,hk⟩
  · exact one_le_pow₀ (by linarith : 1 ≤ 38403*log b)
  · nlinarith [sq_nonneg (128-penalty b)]

lemma K_ge {B : ℕ} (hb : 1 ≤ B) : B^7 ≤ ceilingK B :=
  Nat.pow_le_pow_right hb (by decide)

lemma setup {B X : ℕ} (hB : Large B) (hx : (ceilingK B)^2 ≤ X) :
    Scope B X ∧ 10*B^6 ≤ X ∧ 3840*B^2 ≤ ceilingK B ∧ ceilingK B ≤ X ∧
    2 ≤ ceilingK B := by
  have hb := hB.hb
  have h0 : 0 < B := by omega
  have hK := K_ge h0
  have hKX := (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans hx
  have h2 : B^2 ≤ ceilingK B := (Nat.pow_le_pow_right h0 (by decide : 2 ≤ 7)).trans hK
  have h1 := (Nat.le_self_pow (by decide : 2 ≠ 0) B).trans h2
  refine ⟨⟨by omega,hB.hS,hB.hF X (by omega),h2.trans hKX,by omega⟩,?_,?_,hKX,by omega⟩
  · apply le_trans _ (hK.trans hKX)
    rw [show 7=6+1 by decide,pow_succ' B 6]
    exact Nat.mul_le_mul_right _ (by omega)
  · apply le_trans _ hK
    rw [show 7=5+2 by decide,pow_add]
    exact Nat.mul_le_mul_right _ (le_trans (by omega : 3840 ≤ B)
      (Nat.le_self_pow (by decide) _))


lemma debit_small {B X : ℕ} (hB : Large B) (hx : (ceilingK B)^2 ≤ X) :
    16*penalty B * debit X B (ceilingK B) ≤ 2*X := by
  obtain ⟨_,h1,h2,h3,h4⟩ := setup hB hx
  have hb := hB.hb
  have h0 : (0:ℝ) < B := by positivity
  have h5 : (B:ℝ)*↑(X/B:ℕ) ≤ X := by exact_mod_cast Nat.mul_div_le X B
  have h6 : (B:ℝ) ≤ X := by
    exact_mod_cast (show B ≤ X from
      (Nat.le_self_pow (by decide : 6 ≠ 0) B).trans (by omega))
  have h7 : (3840:ℝ)*B^2 ≤ ceilingK B := by exact_mod_cast h2
  have h8 : (ceilingK B:ℝ)^2 ≤ X := by exact_mod_cast hx
  have hh : (B:ℝ)*(3840*ceilingK B*penalty (ceilingK B)) ≤ X := by
    apply le_trans _ h8
    linarith [mul_le_mul_of_nonneg_right h7 (Nat.cast_nonneg (α:=ℝ) (ceilingK B)),
      mul_le_mul_of_nonneg_left hB.hK (by positivity : 0 ≤ (3840:ℝ)*B*ceilingK B)]
  have hs : 0 ≤ debit X B (ceilingK B) := by
    have := penalty_pos h4
    unfold debit Smooth.loss
    positivity
  have hr := mul_le_mul_of_nonneg_right hB.hp hs
  unfold debit Smooth.loss at *
  linarith

lemma gain {B X D : ℕ} (hB : Large B) (hx : (ceilingK B)^2 ≤ X)
    (hD : 0 < D) {u : Finset ℕ} {n : ℕ}
    (he : 1 ≤ 2*(∑ q ∈ u, coeffMean n q)*penalty B) :
    2*((X:ℝ)/(16*penalty B)) + debit X B (ceilingK B) ≤ X * lead D u n := by
  have hp : 0 < penalty B := by linarith [hB.hP]
  have hm : 0 ≤ ∑ q ∈ u, coeffMean n q := by
    by_contra! h
    linarith [mul_nonpos_of_nonpos_of_nonneg h.le hp.le]
  have hh := (mul_le_mul_of_nonneg_right (weight_interval hD).1 hm)
  have h1 := mul_le_mul_of_nonneg_right hh hp.le
  have h2 : 1 ≤ lead D u n * (4*penalty B) := by unfold lead;linarith
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 16*penalty B)
  rw [add_mul,mul_assoc (2:ℝ),div_mul_cancel₀ _ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) X),debit_small hB hx]

end
end A270706.Pocket
