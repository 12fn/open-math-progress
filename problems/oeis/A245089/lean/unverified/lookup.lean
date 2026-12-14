import Mathlib

namespace A245089

theorem denominator_coprime_of_dvd_num {p : ℕ} {b : ℚ}
    (h : (p : ℤ) ∣ b.num) : p.Coprime b.den :=
  Nat.Coprime.coprime_dvd_left (Int.natAbs_dvd_natAbs.mpr h) b.reduced

theorem dvd_num_iff_zero_residue {p : ℕ} [hp : Fact p.Prime] (b : ℚ) :
    (p : ℤ) ∣ b.num ↔ (b.den : ZMod p) ≠ 0 ∧
      (b.num : ZMod p) / (b.den : ZMod p) = 0 := by
  constructor
  · intro h
    have hd := hp.out.coprime_iff_not_dvd.mp (denominator_coprime_of_dvd_num h)
    exact ⟨fun hz => hd ((ZMod.natCast_eq_zero_iff ..).mp hz),
      by rw [(ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr h, zero_div]⟩
  · rintro ⟨hd, h⟩
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp ((div_eq_zero_iff.mp h).resolve_right hd)

/-- Cancel the factors in the denominator-cleared cubic congruence. -/
theorem cube_dvd_sub_one_of_congruence {p : ℕ} (hp : p.Prime) (h3 : 3 < p)
    (b : ℚ) (t ε : ℤ) (hb : (p : ℤ) ∣ b.num)
    (h : 6 * (b.den : ℤ) * (t - 1) ≡ (p : ℤ)^2 * ε * b.num [ZMOD (p : ℤ)^3]) :
    (p : ℤ)^3 ∣ t - 1 := by
  have h6 : p.Coprime 6 := by
    change p.Coprime (2 * 3)
    exact Nat.coprime_mul_iff_right.mpr
      ⟨hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)),
       hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) h3)⟩
  have hunit : IsCoprime (p : ℤ) (6 * (b.den : ℤ)) :=
    h6.isCoprime.mul_right (denominator_coprime_of_dvd_num hb).isCoprime
  apply hunit.pow_left.dvd_of_dvd_mul_left
  apply h.dvd_iff.mpr
  obtain ⟨u, hu⟩ := hb
  exact ⟨ε * u, by rw [hu]; ring⟩

noncomputable abbrev bernAtThird (p : ℕ) : ℚ :=
  (Polynomial.bernoulli (p - 2)).eval (1 / 3 : ℚ)

theorem unbounded_zero_residues
    (h : Set.Infinite {p : ℕ | p.Prime ∧ 3 < p ∧ (p : ℤ) ∣ (bernAtThird p).num})
    (N : ℕ) : ∃ p > N, ∃ _hp : Fact p.Prime, 3 < p ∧
      ((bernAtThird p).den : ZMod p) ≠ 0 ∧
      ((bernAtThird p).num : ZMod p) / ((bernAtThird p).den : ZMod p) = 0 := by
  obtain ⟨p, ⟨hp, h3, hb⟩, hN⟩ := h.exists_gt N
  let : Fact p.Prime := ⟨hp⟩
  exact ⟨p, hN, inferInstance, h3, (dvd_num_iff_zero_residue _).mp hb⟩

noncomputable def centralTrinomial (n : ℕ) : ℤ :=
  (((Polynomial.X : Polynomial ℤ)^2 + Polynomial.X + 1)^n).coeff n

/-- The first hypothesis is the cleared form of Sun's Theorem 1.3(i), (1.16). -/
theorem infinitely_many_cubic_of_congruence
    (hSun : ∀ p : ℕ, p.Prime → 3 < p →
      6 * ((bernAtThird p).den : ℤ) * (centralTrinomial p - 1) ≡
        (p : ℤ)^2 * (if p % 3 = 1 then 1 else -1) * (bernAtThird p).num
          [ZMOD (p : ℤ)^3])
    (h : Set.Infinite {p : ℕ | p.Prime ∧ 3 < p ∧ (p : ℤ) ∣ (bernAtThird p).num}) :
    Set.Infinite {p : ℕ | p.Prime ∧ 3 < p ∧ (p : ℤ)^3 ∣ centralTrinomial p - 1} := by
  apply h.mono
  rintro p ⟨hp, h3, hb⟩
  exact ⟨hp, h3, cube_dvd_sub_one_of_congruence hp h3 _ _ _ hb (hSun p hp h3)⟩

end A245089
#print axioms A245089.unbounded_zero_residues
#print axioms A245089.infinitely_many_cubic_of_congruence
