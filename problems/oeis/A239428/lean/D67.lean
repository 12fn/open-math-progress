import D66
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

theorem scale_level (ht : 0 < τ) (M : ℕ) :
    ∀ᶠ Y : ℕ in scales, 2*(M:ℝ)*log Y^4 ≤ τ*width Y := by
  filter_upwards [fixed_level ht (2*M),width_eq,
    (eventually_gt_atTop 0).filter_mono scales_le] with Y h hp hy
  rw [Nat.cast_mul,Nat.cast_ofNat] at h
  refine h.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ?_) ht.le)
  rw [hp]
  exact (Nat.pow_le_pow_right hy (by decide : 100 ≤ 200)).trans (Nat.le_mul_of_pos_left _ (by decide))

theorem pattern_mass {A : ℕ → Finset ℕ} {H : ℕ} {c : ℝ} (ha : Supply A H c)
    (hc : 0 < c) (hf : Stable f A (c^2/100))
    (h : Pattern f I w k s) (M : ℕ) :
    ∀ᶠ Y in scales, (c^2/100)^2/budget H * ↑(3*Y^200:ℕ) ≤
      ((active (Y^200) (3*Y^200) M I w).card:ℝ) := by
  have ht : 0 < c^2/100 := by positivity
  have hw : ∀ᶠ Y in scales, ∀ i ∈ I, w i < Y^200 :=
    (eventually_all_finset I).mpr fun i _ =>
      ((tendsto_pow_atTop (by decide : 200 ≠ 0)).eventually
        (eventually_gt_atTop (w i))).filter_mono scales_le
  filter_upwards [ha,hw,pattern_error hf h,width_eq,scale_level ht M,
    (eventually_ge_atTop (H+48)).filter_mono scales_le,
    (negligible H 2).filter_mono scales_le] with Y hy hh he hp hm hk h2
  obtain ⟨v,hv,g,hs⟩ := hy
  have hb := power_mass g hp hv hk (Nat.pow_le_pow_right (by omega) (by decide)) h2
  have hl := many_origins ht (first_moment hc hp hs) hb he
  refine le_trans ?_ (hl.trans (Nat.cast_le.mpr (transfer g hp ht hm hh h.anchor)))
  have := budget_pos H
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) (by positivity)

structure Law {J : ℕ → ℕ} (f : ∀ k, ℕ → Fin (J k)) (δ : ℝ)
    (b L : ℕ → ℕ) : Prop where
  pos : 0 < δ
  start : Tendsto b scales atTop
  length : Tendsto L scales atTop
  high : ∀ (I : Finset ℕ) (w k : ℕ → ℕ) (s : ℕ), Pattern f I w k s → ∀ M : ℕ,
    ∀ᶠ Y in scales, δ * L Y ≤ ((active (b Y) (L Y) M I w).card:ℝ)

end

end A239428.Spectrum
