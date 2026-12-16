import D65
namespace A239428.Spectrum
open Finset Filter Moment
open Triple (base base_pos)
open Real (log)
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset ℕ} {N Y K v r : ℕ}


open Classes
variable {ι : Type} {I : Finset ι} {τ : ℝ} {w k : ι → ℕ} {s : ℕ}
  {J : ℕ → ℕ} {f : ∀ k, ℕ → Fin (J k)}

def rate (k : ℕ) : ℝ := (1/2:ℝ)^k

theorem rate_pos (k : ℕ) : 0 < rate k := by unfold rate; positivity

structure Pattern {J : ℕ → ℕ} (f : ∀ k, ℕ → Fin (J k))
    (I : Finset ι) (w k : ι → ℕ) (s : ℕ) : Prop where
  anchor : ∃ i ∈ I, w i = s
  cost : ∑ i ∈ I, rate (k i) ≤ 1
  periods : ∀ i ∈ I, ∃ x y j : ℕ, j ≤ k i+1 ∧ f (k i) x = f (k i) y ∧ s+j*y = w i+j*x

def Stable {J : ℕ → ℕ} (f : ∀ k, ℕ → Fin (J k)) (A : ℕ → Finset ℕ) (τ : ℝ) :=
  ∀ k x y, f k x = f k y →
    ∀ᶠ Y in scales, Calm (A Y) Y (width Y) (k+1) (τ^2*rate k) x y

theorem stable_supply {A : ℕ → Finset ℕ} {H : ℕ} {c : ℝ} (h : Supply A H c)
    (ht : 0 < τ) : ∃ J : ℕ → ℕ, ∃ f : ∀ k, ℕ → Fin (J k), Stable f A τ := by
  have hh (k : ℕ) := fixed_colors h (mul_pos (pow_pos ht 2) (rate_pos k)) (k+1)
  choose J f hf using hh
  exact ⟨J,f,hf⟩

theorem pattern_error {A : ℕ → Finset ℕ} (hf : Stable f A τ)
    (h : Pattern f I w k s) :
    ∀ᶠ Y in scales, ∑ i ∈ I, err (A Y) Y (shifts (width Y) w s i) ≤ width Y*τ^2 := by
  have he : ∀ᶠ Y in scales, ∀ i ∈ I,
      err (A Y) Y (shifts (width Y) w s i) ≤ (width Y:ℝ)*(τ^2*rate (k i)) := by
    apply (eventually_all_finset I).mpr
    intro i hi
    obtain ⟨x,y,j,hj,heq,ha⟩ := h.periods i hi
    filter_upwards [hf _ _ _ heq] with Y hy
    have hw : shifts (width Y) w s i =
        (j:ZMod (width Y))*((y:ZMod (width Y))-(x:ZMod (width Y))) := by
      have h' := congrArg (Nat.cast : ℕ → ZMod (width Y)) ha
      simp only [Nat.cast_add,Nat.cast_mul] at h'
      unfold shifts
      linear_combination -h'
    rw [hw]
    exact hy j hj
  filter_upwards [he] with Y hy
  apply (sum_le_sum hy).trans
  rw [← mul_sum,← mul_sum,← mul_assoc]
  exact mul_le_of_le_one_right (by positivity) h.cost

end

end A239428.Spectrum
