import R90
namespace A239428.Fan
open OMA.S_oeis_a239428
open Finset Filter
open Triple (order count)

theorem chord {n u v w : ℕ} (hu : u ≤ v) (hv : v ≤ w) (hw : w ≤ n) :
    (w-u)*(ordered (n-v)).card ≤
      (w-v)*((ordered (n-u)).card+cost n u) +
      (v-u)*((ordered (n-w)).card+cost n w) +
      (w-u)*(v+1)*(ordered n).card := by
  have h₀ := Nat.mul_le_mul_left (w-u) (upper (hv.trans hw))
  have h₁ := Nat.mul_le_mul_left (w-v) (lower (hu.trans (hv.trans hw)))
  have h₂ := Nat.mul_le_mul_left (v-u) (lower hw)
  linarith only [h₀,h₁,h₂,convex n hu hv]

noncomputable def excess (n u v w : ℕ) :=
    ((w:ℝ)-u)*count (n-v)-((w:ℝ)-v)*count (n-u)-((v:ℝ)-u)*count (n-w)

theorem below_chord {A : ℝ} (ha : 0 < A) :
    ∀ᶠ n : ℕ in atTop, a n ≤ 1 → ∀ u v w : ℕ, u ≤ v → v ≤ w → w^4 ≤ order n →
      A*(order n:ℝ)^2*excess n u v w ≤ ((w:ℝ)-u)*n := by
  filter_upwards [approx (by positivity : 0 < 2*A)] with n h
  intro hn u v w hu hv hw
  have h₁ : (u:ℝ) ≤ v := by exact_mod_cast hu
  have h₂ : (v:ℝ) ≤ w := by exact_mod_cast hv
  let B := A*(order n:ℝ)^2
  have hb : 0 ≤ B := by unfold B;positivity
  have he (i : ℕ) (hi : i ≤ w) :
      -(n:ℝ) ≤ 2*B*(count (n-i)-profile n i) ∧ 2*B*(count (n-i)-profile n i) ≤ n := by
    rw [← abs_le,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*B)]
    unfold B
    rw [← mul_assoc 2 A]
    exact h hn i ((Nat.pow_le_pow_left hi 4).trans hw)
  have he₁ := mul_le_mul_of_nonneg_left (he u (hu.trans hv)).1 (sub_nonneg.mpr h₂)
  have he₂ := mul_le_mul_of_nonneg_left (he v hv).2 (sub_nonneg.mpr (h₁.trans h₂))
  have he₃ := mul_le_mul_of_nonneg_left (he w le_rfl).1 (sub_nonneg.mpr h₁)
  change B * _ ≤ _
  unfold excess
  linarith only [he₁,he₂,he₃,mul_le_mul_of_nonneg_left (convex_real n hu hv) hb]
end A239428.Fan
#print axioms A239428.Fan.below_chord
