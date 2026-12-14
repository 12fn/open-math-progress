import Reciprocal

namespace PiPrefix
open Polynomial OMA.S_oeis_a175799

noncomputable def complexPrefix (n : ℕ) : ℂ[X] := (P n).map (algebraMap ℚ ℂ)

theorem complexPrefix_eq (n : ℕ) :
    complexPrefix n = (integerPrefix n).map (Int.castRingHom ℂ) := by
  rw [complexPrefix, ← integerPrefix_map, Polynomial.map_map]
  rfl

theorem square_factor_root {F H : ℤ[X]} (hd : H * H ∣ F) {z : ℂ}
    (hz : (H.map (Int.castRingHom ℂ)).IsRoot z) :
    (F.map (Int.castRingHom ℂ)).IsRoot z ∧ (F.map (Int.castRingHom ℂ)).derivative.IsRoot z := by
  obtain ⟨J, rfl⟩ := hd
  simp only [IsRoot] at hz ⊢
  simp [Polynomial.map_mul, derivative_mul, hz]

theorem unit_disk_root {H : ℤ[X]} (hdeg : H.natDegree ≠ 0) (hc : (H.coeff 0).natAbs = 1) :
    ∃ z : ℂ, (H.map (Int.castRingHom ℂ)).IsRoot z ∧ ‖z‖ ≤ 1 := by
  let ι := Int.castRingHom ℂ
  let G := H.map ι
  have hi : Function.Injective ι := Int.cast_injective
  have hg0 : H ≠ 0 := fun h => hdeg (by simp [h])
  have hG0 : G ≠ 0 := (Polynomial.map_ne_zero_iff hi).mpr hg0
  have splits := IsAlgClosed.splits G
  have hne : G.roots ≠ 0 := splits.roots_ne_zero (by
    simpa [G, natDegree_map_eq_of_injective hi] using hdeg)
  by_contra! hh
  have hlarge (z : ℂ) (hz : z ∈ G.roots) : (1 : ℝ) < ‖(0 : ℂ) - z‖ := by
    simpa using hh z ((mem_roots hG0).mp hz)
  have hp := Multiset.prod_map_lt_prod_map hne (Function.const ℂ (1 : ℝ))
    (fun z : ℂ => ‖(0 : ℂ) - z‖) (by simp [Function.const]) hlarge
  rw [Multiset.map_const, Multiset.prod_replicate, one_pow] at hp
  have hval : G.eval 0 = (H.coeff 0 : ℂ) := by simp [G, ι, ← coeff_zero_eq_eval_zero]
  have hc' : ‖G.eval 0‖ = 1 := by
    rw [hval, Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs, hc]
    norm_num
  have hl : 1 ≤ ‖G.leadingCoeff‖ := by
    rw [show G = H.map ι by rfl, leadingCoeff_map_of_injective hi]
    change 1 ≤ ‖(H.leadingCoeff : ℂ)‖
    rw [Complex.norm_intCast, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.mpr hg0)
  rw [splits.eval_eq_prod_roots 0, norm_mul] at hc'
  have hn := map_multiset_prod (normHom (α := ℂ)) (G.roots.map ((0 : ℂ)-·))
  change ‖(G.roots.map ((0 : ℂ)-·)).prod‖ = _ at hn
  rw [hn, Multiset.map_map] at hc'
  change ‖G.leadingCoeff‖ * (G.roots.map (fun z : ℂ => ‖(0 : ℂ)-z‖)).prod = 1 at hc'
  have hle := le_mul_of_one_le_left (le_trans zero_le_one hp.le) hl
  linarith

theorem inseparable_has_common_zero_in_unit_disk {n : ℕ} (hn : ¬ (P n).Separable) :
    ∃ z : ℂ, ‖z‖ ≤ 1 ∧ (complexPrefix n).IsRoot z ∧ (complexPrefix n).derivative.IsRoot z := by
  rw [← integerPrefix_map] at hn
  obtain ⟨H, _, hdeg, hd⟩ := square_factor_of_inseparable (integerPrefix_ne_zero n) hn
  obtain ⟨z, hz, hsmall⟩ := unit_disk_root hdeg (square_factor_constant hd)
  rw [complexPrefix_eq]
  exact ⟨z, hsmall, square_factor_root hd hz⟩

end PiPrefix
