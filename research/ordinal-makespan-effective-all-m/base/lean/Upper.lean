import Packing
import Caps
namespace OrdinalSched

set_option maxHeartbeats 1000000
theorem upper4 : ∃ s : Schedule 4, achieves s (49/34) := by
  obtain ⟨s,cap⟩ := make4
  refine ⟨s, ?_⟩
  intro X g t f i
  have v := bulk f
  norm_num at v
  unfold volume at v
  unfold load
  fin_cases i
  · have h : ev X ((34:ℝ) • rc s 0) ≤ ev X ((5:ℝ) • rank + (29:ℝ) • unitAt 1) := by
      apply eval_mono g
      intro k
      have c := cap 0 k
      simp [b4, tick] at c
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, rc, rank, unitAt]
      split_ifs at * <;> norm_cast <;> omega
    have a := pay g f (by decide : 1 ≤ 1)
    unfold price at a
    simp only [map_add,map_smul,smul_eq_mul] at h
    change ev X (rc s 0) ≤ _
    linarith
  · have h : ev X ((34:ℝ) • rc s 1 + unitAt 7) ≤
        ev X ((7:ℝ) • rank + (20:ℝ) • unitAt 2 + (6:ℝ) • unitAt 11) := by
      apply eval_mono g
      intro k
      have c := cap 1 k
      simp [b4, tick] at c
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, rc, rank, unitAt]
      split_ifs at * <;> norm_cast <;> omega
    have a := pack4 g f
    have b := ordered g (by decide : 7 ≤ 11)
    unfold price at a b
    simp only [map_add,map_smul,smul_eq_mul] at h
    change ev X (rc s 1) ≤ _
    linarith
  · have h : ev X ((136:ℝ) • rc s 2) ≤ ev X ((49:ℝ) • rank) := by
      apply eval_mono g
      intro k
      have c := cap 2 k
      simp [b4] at c
      simp only [Pi.smul_apply, smul_eq_mul, rc, rank]
      norm_cast
      omega
    simp only [map_smul,smul_eq_mul] at h
    change ev X (rc s 2) ≤ _
    linarith
  · have h : ev X ((17:ℝ) • rc s 3 + (3:ℝ) • unitAt 4) ≤
        ev X ((5:ℝ) • rank + (12:ℝ) • unitAt 5) := by
      apply eval_mono g
      intro k
      have c := cap 3 k
      simp [b4, tick] at c
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, rc, rank, unitAt]
      split_ifs at * <;> norm_cast <;> omega
    have a : price X 4 + price X 5 ≤ 1 := pair g f
    have b := ordered g (by decide : 4 ≤ 5)
    unfold price at a b
    simp only [map_add,map_smul,smul_eq_mul] at h
    change ev X (rc s 3) ≤ _
    linarith

theorem upper5 : ∃ s : Schedule 5, achieves s (73/50) := by
  obtain ⟨s,cap⟩ := make5
  refine ⟨s, ?_⟩
  intro X g t f i
  have v := bulk f
  norm_num at v
  unfold volume at v
  unfold load
  fin_cases i
  · have h : ev X ((10:ℝ) • rc s 0) ≤
        ev X (rank + (9:ℝ) • unitAt 1 + unitAt 10 + unitAt 19 + (2:ℝ) • unitAt 27) := by
      apply eval_mono g
      intro k
      have c := cap 0 k
      simp [b5,tick] at c
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, rc, rank, unitAt]
      split_ifs at * <;> norm_cast <;> omega
    have a := pack5 g f
    unfold price at a
    simp only [map_add,map_smul,smul_eq_mul] at h
    change ev X (rc s 0) ≤ _
    linarith
  · have h : ev X ((150:ℝ) • rc s 1) ≤ ev X ((23:ℝ) • rank + (104:ℝ) • unitAt 2) := by
      apply eval_mono g
      intro k
      have c := cap 1 k
      simp [b5,tick] at c
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, rc, rank, unitAt]
      split_ifs at * <;> norm_cast <;> omega
    have a := pay g f (by decide : 1 ≤ 2)
    unfold price at a
    simp only [map_add,map_smul,smul_eq_mul] at h
    change ev X (rc s 1) ≤ _
    linarith
  · have h : ev X ((100:ℝ) • rc s 2) ≤ ev X ((23:ℝ) • rank + (31:ℝ) • unitAt 3) := by
      apply eval_mono g
      intro k
      have c := cap 2 k
      simp [b5,tick] at c
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, rc, rank, unitAt]
      split_ifs at * <;> norm_cast <;> omega
    have a := pay g f (by decide : 1 ≤ 3)
    unfold price at a
    simp only [map_add,map_smul,smul_eq_mul] at h
    change ev X (rc s 2) ≤ _
    linarith
  · have h : ev X ((250:ℝ) • rc s 3) ≤ ev X ((73:ℝ) • rank) := by
      apply eval_mono g
      intro k
      have c := cap 3 k
      simp [b5] at c
      simp only [Pi.smul_apply, smul_eq_mul, rc, rank]
      norm_cast
      omega
    simp only [map_smul,smul_eq_mul] at h
    change ev X (rc s 3) ≤ _
    linarith
  · have h : ev X ((100:ℝ) • rc s 4 + (15:ℝ) • unitAt 5) ≤
        ev X ((23:ℝ) • rank + (77:ℝ) • unitAt 6) := by
      apply eval_mono g
      intro k
      have c := cap 4 k
      simp [b5,tick] at c
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, rc, rank, unitAt]
      split_ifs at * <;> norm_cast <;> omega
    have a : price X 5 + price X 6 ≤ 1 := pair g f
    have b := ordered g (by decide : 5 ≤ 6)
    unfold price at a b
    simp only [map_add,map_smul,smul_eq_mul] at h
    change ev X (rc s 4) ≤ _
    linarith
end OrdinalSched
