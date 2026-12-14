import D58
namespace A239428.Spectrum
open Finset Filter Moment
open Triple (base base_pos)
open Real (log)
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset ℕ} {N Y K v r : ℕ}


theorem tolerance {γ : ℝ} (hg : 0 < γ) (D H : ℕ) :
    ∃ ρ ε : ℝ, 0 < ρ ∧ 0 < ε ∧ budget H * ((D:ℝ)*ρ)^2 + 8*ε ≤ γ := by
  have h : Tendsto (fun x : ℝ => budget H * ((D:ℝ)*x)^2 + 8*x) (nhdsWithin 0 (Set.Ioi 0))
      (nhds 0) := by
    have hc : Continuous (fun x : ℝ => budget H * ((D:ℝ)*x)^2 + 8*x) := by fun_prop
    simpa using (hc.continuousWithinAt (x:=0) (s:=Set.Ioi 0)).tendsto
  obtain ⟨x,hx,h'⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and (h.eventually (gt_mem_nhds hg))).exists
  exact ⟨x,x,hx,hx,h'.le⟩

def Calm (A : Finset ℕ) (Y P D : ℕ) [NeZero P] (γ : ℝ) (x y : ℕ) :=
  ∀ j : ℕ, j ≤ D → err A Y ((j:ZMod P)*((y:ZMod P)-(x:ZMod P))) ≤ P*γ

theorem coloring {γ : ℝ} (hg : 0 < γ) (D H : ℕ) :
    ∃ J : ℕ, ∀ᶠ Y : ℕ in atTop,
    ∀ (P : ℕ) [NeZero P], P = 5*Y^200 →
    ∀ (A : Finset ℕ) (v : ℕ), Gate A (Y^200) Y v → v ≤ H →
      ∃ f : ℕ → Fin J, ∀ x y, f x = f y → Calm A Y P D γ x y := by
  obtain ⟨ρ,ε,hr,he,hm⟩ := tolerance hg D H
  obtain ⟨s,K,_,hk,hk',hfac⟩ := beats_factorial he H
  obtain ⟨J,hJ⟩ := phase_coloring hr ⌈s*budget H/ε⌉₊
  refine ⟨J,?_⟩
  filter_upwards [eventually_ge_atTop K,eventually_ge_atTop (H+48),
    negligible H 2,negligible H (2*s)] with Y hy hy' h2 hs
  intro P _ hp A v g hv
  have hn : Y^160 ≤ Y^200 := Nat.pow_le_pow_right (by omega) (by decide)
  have hb := power_mass g hp hv hy' hn h2
  have ht := small_mass he hfac g hp (by omega) hy hn (by omega) hk'
    ((mul_le_mul_of_nonneg_right
      (show (v:ℝ)+1 ≤ H+1 by exact_mod_cast Nat.succ_le_succ hv) (by positivity)).trans hs)
  obtain ⟨f,hf⟩ := hJ P (heavy A Y s ε P)
    (Nat.cast_le.mp ((heavy_size he hb).trans (Nat.le_ceil _)))
  refine ⟨f,?_⟩
  intro x y hxy j hj
  exact (period_bound hb ht (hf x y hxy) hj).trans (mul_le_mul_of_nonneg_left hm (by positivity))

end

end A239428.Spectrum
