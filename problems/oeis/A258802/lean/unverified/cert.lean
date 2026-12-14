
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem checked_0 : chunks 7 1000 5 = true := by decide +kernel
theorem checked_1 : chunks 5007 1000 5 = true := by decide +kernel
theorem checked_2 : chunks 10007 1000 5 = true := by decide +kernel
theorem checked_3 : chunks 15007 1000 5 = true := by decide +kernel
theorem checked_4 : chunks 20007 1000 5 = true := by decide +kernel
theorem checked_5 : chunks 25007 1000 5 = true := by decide +kernel
theorem checked_6 : chunks 30007 1000 5 = true := by decide +kernel
theorem checked_7 : chunks 35007 1000 5 = true := by decide +kernel
theorem checked_8 : chunks 40007 1000 5 = true := by decide +kernel
theorem checked_9 : chunks 45007 1000 5 = true := by decide +kernel
theorem checked_10 : chunks 50007 1000 5 = true := by decide +kernel
theorem checked_11 : chunks 55007 1000 5 = true := by decide +kernel
theorem checked_12 : chunks 60007 1000 5 = true := by decide +kernel
theorem checked_13 : chunks 65007 1000 5 = true := by decide +kernel
theorem checked_14 : chunks 70007 1000 5 = true := by decide +kernel
theorem checked_15 : chunks 75007 1000 5 = true := by decide +kernel
theorem checked_16 : chunks 80007 1000 5 = true := by decide +kernel
theorem checked_17 : chunks 85007 1000 5 = true := by decide +kernel
theorem checked_18 : chunks 90007 1000 5 = true := by decide +kernel
theorem checked_19 : chunks 95007 1000 5 = true := by decide +kernel

theorem finite_good {p : ℕ} (hp : p.Prime) (hm : p ≤ 100000) (h5 : 5 ≤ p) :
    ∃ b, GoodBase p b := by
  by_cases h : p < 7
  · have : p = 5 := by
      have h6 : p ≠ 6 := fun e => (by decide : ¬ Nat.Prime 6) (e ▸ hp)
      omega
    subst p
    exact ⟨5-2, (leading_one_iff hp (c := 2) (by decide) (by decide)).mpr (by decide)⟩
  have hcap : p ≤ 1000000 := by omega
  have block (i : ℕ) (hi : i < 20) : chunks (7+i*5000) 1000 5 = true := by
    interval_cases i
    · exact checked_0
    · exact checked_1
    · exact checked_2
    · exact checked_3
    · exact checked_4
    · exact checked_5
    · exact checked_6
    · exact checked_7
    · exact checked_8
    · exact checked_9
    · exact checked_10
    · exact checked_11
    · exact checked_12
    · exact checked_13
    · exact checked_14
    · exact checked_15
    · exact checked_16
    · exact checked_17
    · exact checked_18
    · exact checked_19
  have hc := block ((p-7)/5000) (by omega)
  exact chunks_good hp hcap _ 1000 5 (by omega) (by omega) hc

theorem finite_iff (p : ℕ) (hp : p.Prime) (hm : p ≤ 100000) :
    (∃ b, GoodBase p b) ↔ 5 ≤ p :=
  ⟨five_le_of_good hp, finite_good hp hm⟩

end A258802

