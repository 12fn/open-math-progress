import D64
namespace A239428.Spectrum
open Finset Filter Moment
open Triple (base base_pos)
open Real (log)
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset ℕ} {N Y K v r : ℕ}


open Classes

def width (Y : ℕ) := max 1 (5*Y^200)

instance width_ne (Y : ℕ) : NeZero (width Y) :=
  ⟨by unfold width;omega⟩

theorem width_eq : ∀ᶠ Y : ℕ in scales, width Y = 5*Y^200 := by
  apply Eventually.filter_mono scales_le
  filter_upwards [eventually_gt_atTop 0] with Y hy
  exact max_eq_right (show 0 < 5*Y^200 by positivity)

theorem select {α : Type} {Q : ℕ → α → Prop}
    (h : ∀ᶠ Y : ℕ in scales, ∃ x, Q Y x) :
    ∃ f : ℕ → α, ∀ᶠ Y in scales, Q Y (f Y) := by
  obtain ⟨Y,x,_⟩ := h.exists
  let f := fun y => if he : ∃ x, Q y x then he.choose else x
  refine ⟨f,?_⟩
  filter_upwards [h] with y hy
  simpa [f,hy] using hy.choose_spec

theorem freeze {J : ℕ} (f : ℕ → ℕ → Fin J) :
    ∃ c : ℕ → Fin J, ∀ x, ∀ᶠ Y in scales, f Y x = c x := by
  have h (x : ℕ) : ∃ i : Fin J, ∀ᶠ Y in scales, f Y x = i := by
    by_contra h
    have he : ∀ᶠ Y in scales, ∀ i, ¬f Y x = i :=
      eventually_all.mpr fun i => scales_neg (fun hi => h ⟨i,hi⟩)
    obtain ⟨Y,hY⟩ := he.exists
    exact hY _ rfl
  exact Classical.axiomOfChoice h

def Supply (A : ℕ → Finset ℕ) (H : ℕ) (c : ℝ) :=
  ∀ᶠ Y in scales, ∃ v ≤ H, Gate (A Y) (Y^200) Y v ∧ c*↑(Y^200:ℕ) ≤ (A Y).card*log Y^2

theorem fixed_colors {A : ℕ → Finset ℕ} {H : ℕ} {c γ : ℝ}
    (h : Supply A H c) (hg : 0 < γ) (D : ℕ) :
    ∃ (J : ℕ) (f : ℕ → Fin J), ∀ x y, f x = f y →
      ∀ᶠ Y in scales, Calm (A Y) Y (width Y) D γ x y := by
  obtain ⟨J,hJ⟩ := coloring hg D H
  have hf : ∀ᶠ Y in scales, ∃ f : ℕ → Fin J, ∀ x y, f x = f y →
      Calm (A Y) Y (width Y) D γ x y := by
    filter_upwards [h,hJ.filter_mono scales_le,width_eq] with Y hh hc hp
    obtain ⟨v,hv,g,_⟩ := hh
    exact hc _ hp _ v g hv
  obtain ⟨f,hf⟩ := select hf
  obtain ⟨u,hu⟩ := freeze f
  refine ⟨J,u,?_⟩
  intro x y he
  filter_upwards [hf,hu x,hu y] with Y hc hx hy
  exact hc _ _ (hx.trans (he.trans hy.symm))

end

end A239428.Spectrum
