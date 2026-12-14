
namespace ModThreeSpread
theorem sorted_norm_span (a b c : ℤ) :
    ∃ x y z : ℤ, 0 ≤ z ∧ z ≤ y ∧ y ≤ x ∧ x^2+y^2+z^2=a^2+b^2+c^2 ∧ x-z=span a b c := by
  let n := a^2+b^2+c^2
  have he : a^2+b^2+c^2=n := rfl
  have hw : span a b c=span a b c := rfl
  have ha : 0 ≤ |a| := abs_nonneg a
  have hb : 0 ≤ |b| := abs_nonneg b
  have hc : 0 ≤ |c| := abs_nonneg c
  have he' : |a|^2+|b|^2+|c|^2=n := by simpa only [sq_abs] using he
  rcases le_total |a| |b| with hab | hba
  · rcases le_total |b| |c| with hbc | hcb
    · refine ⟨|c|,|b|,|a|,ha,hab,hbc,by nlinarith only [he'],?_⟩
      simpa [span, max_eq_right hab, max_eq_right hbc,
        min_eq_left hab, min_eq_left hbc, max_eq_right (hab.trans hbc),
        min_eq_left (hab.trans hbc)] using hw
    · rcases le_total |a| |c| with hac | hca
      · refine ⟨|b|,|c|,|a|,ha,hac,hcb,by nlinarith only [he'],?_⟩
        simpa [span, max_eq_right hab, max_eq_left hcb,
          min_eq_left hac, min_eq_right hcb] using hw
      · refine ⟨|b|,|a|,|c|,hc,hca,hab,by nlinarith only [he'],?_⟩
        simpa [span, max_eq_right hab, max_eq_left hcb,
          min_eq_right hca, min_eq_right hcb] using hw
  · rcases le_total |a| |c| with hac | hca
    · refine ⟨|c|,|a|,|b|,hb,hba,hac,by nlinarith only [he'],?_⟩
      simpa [span, max_eq_right (hba.trans hac), max_eq_right hac,
        min_eq_left (hba.trans hac), min_eq_right hba] using hw
    · rcases le_total |b| |c| with hbc | hcb
      · refine ⟨|a|,|c|,|b|,hb,hbc,hca,by nlinarith only [he'],?_⟩
        simpa [span, max_eq_right hbc, max_eq_left hca,
          min_eq_left hbc, min_eq_right hba] using hw
      · refine ⟨|a|,|b|,|c|,hc,hcb,hba,he',?_⟩
        simpa [span, max_eq_left hba, max_eq_left hcb,
          min_eq_right (hcb.trans hba), min_eq_right hcb] using hw



end ModThreeSpread
