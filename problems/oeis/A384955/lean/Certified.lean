import Work

namespace OMA.DecimalMultinomial

/-- Split a digit multiplicity before reducing the smaller sums in the kernel. -/
theorem split_check {test : ℕ → Bool} {k s q : ℕ}
    (h : ∀ c : Fin (s/(k+2)+1),
      allDenominators test k (s-c.val*(k+2)) (q*(k+2).factorial^c.val) = true) :
    allDenominators test (k+1) s q = true := by
  apply List.all_eq_true.mpr
  intro c hc
  exact h ⟨c, List.mem_range.mp hc⟩

theorem check_0 : checkSum 0 = true := by
  decide +kernel
theorem check_1 : checkSum 1 = true := by
  decide +kernel
theorem check_2 : checkSum 2 = true := by
  decide +kernel
theorem check_3 : checkSum 3 = true := by
  decide +kernel
theorem check_4 : checkSum 4 = true := by
  decide +kernel
theorem check_5 : checkSum 5 = true := by
  decide +kernel
theorem check_6 : checkSum 6 = true := by
  decide +kernel
theorem check_7 : checkSum 7 = true := by
  decide +kernel
theorem check_8 : checkSum 8 = true := by
  decide +kernel
theorem check_9 : checkSum 9 = true := by
  decide +kernel
theorem check_10 : checkSum 10 = true := by
  decide +kernel
theorem check_11 : checkSum 11 = true := by
  decide +kernel
theorem check_12 : checkSum 12 = true := by
  decide +kernel
theorem check_13 : checkSum 13 = true := by
  decide +kernel
theorem check_14 : checkSum 14 = true := by
  decide +kernel
theorem check_15 : checkSum 15 = true := by
  decide +kernel
theorem check_16 : checkSum 16 = true := by
  decide +kernel
theorem check_17 : checkSum 17 = true := by
  decide +kernel
theorem check_18 : checkSum 18 = true := by
  decide +kernel
theorem check_19 : checkSum 19 = true := by
  unfold checkSum
  apply split_check
  intro c
  fin_cases c <;> decide +kernel
theorem check_20 : checkSum 20 = true := by
  unfold checkSum
  apply split_check
  intro c
  fin_cases c <;> decide +kernel
theorem check_21 : checkSum 21 = true := by
  unfold checkSum
  apply split_check
  intro c
  fin_cases c <;> decide +kernel
theorem check_22 : checkSum 22 = true := by
  unfold checkSum
  apply split_check
  intro c
  fin_cases c <;> decide +kernel
theorem check_23 : checkSum 23 = true := by
  unfold checkSum
  apply split_check
  intro c
  fin_cases c <;> decide +kernel
theorem check_24 : checkSum 24 = true := by
  unfold checkSum
  apply split_check
  intro c
  fin_cases c <;> decide +kernel
theorem check_25 : checkSum 25 = true := by
  unfold checkSum
  apply split_check
  intro c
  fin_cases c <;> decide +kernel
theorem check_26 : checkSum 26 = true := by
  unfold checkSum
  apply split_check
  intro c
  fin_cases c <;> decide +kernel
theorem check_27 : checkSum 27 = true := by
  unfold checkSum
  apply split_check
  intro c
  fin_cases c <;> decide +kernel
theorem check_28 : checkSum 28 = true := by
  unfold checkSum
  apply split_check
  intro c
  fin_cases c <;> decide +kernel
theorem check_29 : checkSum 29 = true := by
  unfold checkSum
  apply split_check
  intro c
  fin_cases c <;> decide +kernel
theorem check_30 : checkSum 30 = true := by
  unfold checkSum
  apply split_check
  intro c
  fin_cases c <;> decide +kernel
theorem check_31 : checkSum 31 = true := by
  unfold checkSum
  apply split_check
  intro c
  fin_cases c <;> decide +kernel
theorem check_32 : checkSum 32 = true := by
  unfold checkSum
  apply split_check
  intro c
  fin_cases c <;> decide +kernel
theorem check_33 : checkSum 33 = true := by
  unfold checkSum
  apply split_check
  intro c
  fin_cases c <;> decide +kernel
theorem check_34 : checkSum 34 = true := by
  unfold checkSum
  apply split_check
  intro c
  fin_cases c <;> decide +kernel
theorem check_35 : checkSum 35 = true := by
  unfold checkSum
  apply split_check
  intro c
  fin_cases c <;> decide +kernel
theorem check_36 : checkSum 36 = true := by
  unfold checkSum
  apply split_check
  intro c
  fin_cases c <;> decide +kernel
theorem check_37 : checkSum 37 = true := by
  unfold checkSum
  apply split_check
  intro c
  fin_cases c <;> decide +kernel
theorem check_38 : checkSum 38 = true := by
  unfold checkSum
  apply split_check
  intro c
  fin_cases c <;> decide +kernel
theorem check_39 : checkSum 39 = true := by
  unfold checkSum
  apply split_check
  intro c
  fin_cases c <;> decide +kernel
theorem check_40 : checkSum 40 = true := by
  unfold checkSum
  apply split_check
  intro c
  fin_cases c <;> decide +kernel
theorem check_41 : checkSum 41 = true := by
  unfold checkSum
  apply split_check
  intro c
  fin_cases c <;> decide +kernel
theorem check_42 : checkSum 42 = true := by
  unfold checkSum
  apply split_check
  intro c
  fin_cases c <;> decide +kernel
theorem check_43 : checkSum 43 = true := by
  unfold checkSum
  apply split_check
  intro c
  fin_cases c <;> decide +kernel
theorem check_44 : checkSum 44 = true := by
  unfold checkSum
  apply split_check
  intro c
  fin_cases c <;> decide +kernel

theorem fixed_below_45 {n : ℕ} (hs : (Nat.digits 10 n).sum < 45) (hn : OMA.S_oeis_a384955.a n = n) : n = 1 ∨ n = 1512 := by
  apply checkSum_sound hn
  generalize (Nat.digits 10 n).sum = s at hs ⊢
  interval_cases s
  · exact check_0
  · exact check_1
  · exact check_2
  · exact check_3
  · exact check_4
  · exact check_5
  · exact check_6
  · exact check_7
  · exact check_8
  · exact check_9
  · exact check_10
  · exact check_11
  · exact check_12
  · exact check_13
  · exact check_14
  · exact check_15
  · exact check_16
  · exact check_17
  · exact check_18
  · exact check_19
  · exact check_20
  · exact check_21
  · exact check_22
  · exact check_23
  · exact check_24
  · exact check_25
  · exact check_26
  · exact check_27
  · exact check_28
  · exact check_29
  · exact check_30
  · exact check_31
  · exact check_32
  · exact check_33
  · exact check_34
  · exact check_35
  · exact check_36
  · exact check_37
  · exact check_38
  · exact check_39
  · exact check_40
  · exact check_41
  · exact check_42
  · exact check_43
  · exact check_44

end OMA.DecimalMultinomial
