import D67
namespace A239428.Spectrum
open Finset Filter Moment
open Triple (base base_pos)
open Real (log)
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset ℕ} {N Y K v r : ℕ}


open Classes Sift

theorem law :
    ∃ (δ : ℝ) (J : ℕ → ℕ) (f : ∀ k, ℕ → Fin (J k)) (b L : ℕ → ℕ), Law f δ b L := by
  by_cases h : Sift.Runs
  · choose b hb hh using fun Y : ℕ => many_adjacent h Y (Y+Y) Y
    have ht : Tendsto id scales atTop := scales_le
    refine ⟨1,fun _ => 1,fun _ _ => 0,b,id,one_pos,
      tendsto_atTop_mono (fun Y => (hb Y).le) ht,ht,?_⟩
    intro I w k s _ M
    filter_upwards [(eventually_ge_atTop M).filter_mono scales_le,
      (eventually_ge_atTop (I.sup w)).filter_mono scales_le] with Y hy hw
    rw [one_mul]
    apply Nat.cast_le.mpr
    have he : (Ioc (b Y) (b Y+Y)).card = Y := by simp
    apply le_trans he.ge
    apply card_le_card
    intro n hn
    refine mem_filter.mpr ⟨hn,?_⟩
    intro i hi
    have hl := mem_Ioc.mp hn
    have hu := (le_sup hi (f:=w)).trans hw
    exact hy.trans_lt (hh Y _ (mem_Ioc.mpr ⟨by omega,by omega⟩))
  obtain ⟨H,c,hc,he⟩ := eventual_gate h
  obtain ⟨A,hA⟩ := select (he.filter_mono scales_le)
  have ha : Supply A H c := hA
  obtain ⟨J,f,hf⟩ := stable_supply ha (show 0 < c^2/100 by positivity)
  have ht : Tendsto (fun Y : ℕ => Y^200) scales atTop :=
    (tendsto_pow_atTop (by decide)).mono_left scales_le
  have := budget_pos H
  exact ⟨(c^2/100)^2/budget H,J,f,fun Y => Y^200,fun Y => 3*Y^200,by positivity,ht,
    tendsto_atTop_mono (fun Y => Nat.le_mul_of_pos_left _ (by decide : 0 < 3)) ht,
    fun _ _ _ _ hp M => pattern_mass ha hc hf hp M⟩

end

end A239428.Spectrum
