import Prices
open Finset
namespace OrdinalSched
variable {X : Input}

theorem pack4 {t : Schedule 4} (g : Good X) (f : fits t X) :
    4 * price X 2 + price X 11 ≤ 21/5 := by
  by_contra! h
  have e1 := pay g f (by decide : 1 ≤ 2)
  have e2 := ordered g (by decide : 2 ≤ 11)
  have bound (i) : t.c i 11 + 3 * t.c i 2 ≤ 4 := by
    have inc := t.mono i (by decide : 2 ≤ 11)
    by_cases e : 5 ≤ t.c i 11
    · have := single g f e
      norm_num at this
      linarith
    by_cases q : 1 ≤ t.c i 2 ∧ 2 ≤ t.c i 11
    · have := two g f q.1 (show 1+1 ≤ t.c i 11 from q.2) (by decide)
      norm_num at this
      linarith
    omega
  have := budget _ bound
  simp [sum_add_distrib, ← mul_sum, t.total] at this

theorem pack5 {t : Schedule 5} (g : Good X) (f : fits t X) :
    9*price X 1 + price X 10 + price X 19 + 2*price X 27 ≤ 48/5 := by
  by_contra! h
  have vol : price X 1 + 9*price X 10 + 9*price X 19 + 8*price X 27 ≤ volume X := by
    have e : ev X (unitAt 1 + (9:ℝ) • unitAt 10 + (9:ℝ) • unitAt 19 +
        (8:ℝ) • unitAt 27) ≤ volume X := by
      apply eval_mono g
      intro k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, unitAt, rank]
      split_ifs <;> norm_num <;> omega
    simpa only [price,map_add,map_smul,smul_eq_mul] using e
  have a := pay g f (by decide : 1 ≤ 1)
  have v := bulk f
  norm_num at v
  have z : 7/50 < price X 27 := by linarith
  have az : 1 < price X 1 + price X 27 := by linarith
  have d (i) : t.c i 27 ≤ 7 := by
    by_contra! e
    have := single g f (show 8 ≤ t.c i 27 by omega)
    norm_num at this
    linarith
  have iso (i) : 1 ≤ t.c i 1 → t.c i 27 ≤ 1 := by
    intro e
    by_contra! q
    have := two g f e (show 1+1 ≤ t.c i 27 by omega) (by decide)
    norm_num at this
    linarith
  have z7 : 7*price X 27 ≤ 1 := by
    by_contra! he
    have b (i) : t.c i 27 + 5*t.c i 1 ≤ 6 := by
      have := t.mono i (by decide : 1 ≤ 27)
      by_cases q : 7 ≤ t.c i 27
      · have := single g f q
        norm_num at this
        linarith
      specialize iso i
      omega
    have := budget _ b
    simp [sum_add_distrib, ← mul_sum, t.total] at this
  have y : 3*price X 19 + 4*price X 27 ≤ 1 := by
    by_contra! he
    have b (i) : t.c i 19 + 4*t.c i 27 + 25*t.c i 1 ≤ 30 := by
      have := t.mono i (by decide : 1 ≤ 19)
      have := t.mono i (by decide : 19 ≤ 27)
      by_cases q : 3 ≤ t.c i 19 ∧ 7 ≤ t.c i 27
      · have := two g f q.1 (show 3+4 ≤ t.c i 27 from q.2) (by decide)
        norm_num at this
        linarith
      specialize iso i
      specialize d i
      omega
    have := budget _ b
    simp [sum_add_distrib, ← mul_sum, t.total] at this
  have x : 5*price X 10 + price X 27 ≤ 1 := by
    by_contra! he
    have b (i) : t.c i 10 + 4*t.c i 27 + 23*t.c i 1 ≤ 28 := by
      have := t.mono i (by decide : 1 ≤ 10)
      have := t.mono i (by decide : 10 ≤ 27)
      by_cases q : 5 ≤ t.c i 10 ∧ 6 ≤ t.c i 27
      · have := two g f q.1 (show 5+1 ≤ t.c i 27 from q.2) (by decide)
        norm_num at this
        linarith
      by_cases r : 1 ≤ t.c i 10 ∧ 7 ≤ t.c i 27
      · have := two g f r.1 (show 1+6 ≤ t.c i 27 from r.2) (by decide)
        norm_num at this
        linarith
      specialize iso i
      specialize d i
      omega
    have := budget _ b
    simp [sum_add_distrib, ← mul_sum, t.total] at this
  linarith
end OrdinalSched
