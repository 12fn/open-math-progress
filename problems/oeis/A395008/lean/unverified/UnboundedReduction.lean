
namespace ThreeSquareSpread
open OMA.S_oeis_a395008
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0ceef4d7562c48ef85a787340a06b931720e9cb8/reductions/oeis-a395008.R1.H2.R1.lean (via LTS Wiki)
theorem bound_from_nonmultiples
    (hfree : ∀ n, 445 < n → ¬ 4 ∣ n → ¬ Record n) :
    OMA.R_oeis_a395008_R1.H2 := by
  intro k hk
  constructor
  · intro hr
    have hd : 4 ∣ k := by
      by_contra hn
      exact hfree k hk hn hr
    obtain ⟨m,rfl⟩ := hd
    obtain ⟨hp,hl⟩ := (record_iff (by omega : 0 < 4*m)).mp hr
    rw [width_four] at hp hl
    refine ⟨m,by omega,(record_iff (by omega)).mpr ⟨by omega,?_⟩,rfl⟩
    intro i hi hm
    have h := hl (4*i) (by omega) (by omega)
    rw [width_four] at h
    omega
  · rintro ⟨m,hm,hr,rfl⟩
    obtain ⟨hp,hl⟩ := (record_iff (by omega : 0 < m)).mp hr
    have h8 := hl 64 (by omega) (by omega)
    rw [show width 64=8 by simpa using width_power_four 3] at h8
    have h17 : ∀ i, 0 < i → i ≤ 445 → width i < 18 :=
      ((peak_lt 445 18).mp (by rw [F_445]; decide)).2
    apply (record_iff (by omega)).mpr
    rw [width_four]
    refine ⟨by omega,?_⟩
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi hi4
      by_cases hsmall : i ≤ 445
      · have h := h17 i hi hsmall
        omega
      by_cases hdiv : 4 ∣ i
      · obtain ⟨j,rfl⟩ := hdiv
        rw [width_four]
        have h := hl j (by omega) (by omega)
        omega
      · by_contra! hbig
        apply hfree i (by omega) hdiv
        apply (record_iff hi).mpr
        refine ⟨by omega,fun j hj hjr => ?_⟩
        have h := ih j hjr hj (by omega)
        omega


end ThreeSquareSpread
