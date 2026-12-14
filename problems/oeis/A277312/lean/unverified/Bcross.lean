import Bvalue
namespace OMA.A277312
open Finset Filter ArithmeticFunction DirichletCharacter

noncomputable def cross {l k : ℕ} (χ : DirichletCharacter ℂ l) (ψ : DirichletCharacter ℂ k) :
    DirichletCharacter ℂ (l*k) :=
  χ.changeLevel (l.dvd_mul_right k) * ψ.changeLevel (k.dvd_mul_left l)

lemma cross_ne {l k : ℕ} [NeZero l] (hc : l.Coprime k)
    {χ : DirichletCharacter ℂ l} (hχ : χ ≠ 1) (ψ : DirichletCharacter ℂ k) :
    cross χ ψ ≠ 1 := by
  intro h
  have h' : χ.changeLevel (l.dvd_mul_right k) = (ψ⁻¹).changeLevel (k.dvd_mul_left l) := by
    rw [map_inv]
    exact eq_inv_of_mul_eq_one_left h
  have hh := χ.factorsThrough_gcd (ψ⁻¹) h'
  rw [hc.gcd_eq_one] at hh
  obtain ⟨hd,φ,he⟩ := hh
  apply hχ
  rw [he,level_one φ,map_one]

lemma cross_apply {l k : ℕ} (χ : DirichletCharacter ℂ l) (ψ : DirichletCharacter ℂ k)
    (n : ℕ) : cross χ ψ n = χ n * ψ n := by
  by_cases hu : n.Coprime (l*k)
  · have h1 := changeLevel_eq_cast_of_dvd χ (l.dvd_mul_right k) (ZMod.unitOfCoprime n hu)
    have h2 := changeLevel_eq_cast_of_dvd ψ (k.dvd_mul_left l) (ZMod.unitOfCoprime n hu)
    simp only [ZMod.coe_unitOfCoprime, dvd_mul_right, dvd_mul_left,ZMod.cast_natCast] at h1 h2
    rw [cross,MulChar.mul_apply,h1,h2]
  · rw [MulChar.map_nonunit (cross χ ψ) (mt (ZMod.isUnit_iff_coprime _ _).mp hu)]
    by_cases h : n.Coprime l
    · have h' : ¬n.Coprime k := fun hh => hu (h.mul_right hh)
      rw [MulChar.map_nonunit ψ (mt (ZMod.isUnit_iff_coprime _ _).mp h'),mul_zero]
    rw [MulChar.map_nonunit χ (mt (ZMod.isUnit_iff_coprime _ _).mp h),zero_mul]

lemma cross_positive {l k : ℕ} (χ : DirichletCharacter ℂ l) (ψ : DirichletCharacter ℂ k)
    (n : ℕ) :
    0 ≤ 1 + (χ n).re + (ψ n).re + ((cross χ ψ n).re + (cross χ (ψ⁻¹) n).re) / 2 := by
  have h1 : 0 ≤ 1 + (χ n).re := by
    linarith [neg_le_abs (χ n).re,Complex.abs_re_le_norm (χ n),χ.norm_le_one n]
  have h2 : 0 ≤ 1 + (ψ n).re := by
    linarith [neg_le_abs (ψ n).re,Complex.abs_re_le_norm (ψ n),ψ.norm_le_one n]
  have he : (ψ⁻¹) n = star (ψ n) := by rw [← MulChar.star_eq_inv]; rfl
  rw [cross_apply,cross_apply,he,Complex.star_def,Complex.mul_re,Complex.mul_re,
    Complex.conj_re,Complex.conj_im]
  nlinarith [mul_nonneg h1 h2]

#print axioms cross_ne
#print axioms cross_positive
