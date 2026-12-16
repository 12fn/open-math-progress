import Unified
namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem todo_nodup : todo.Nodup := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem todo_eligible :
    todo.all (fun k => decide (k%2 = 1 ∧ k < 509203 ∧ k ∉ exceptions)) = true := by
  decide +kernel

theorem outside (k : ℕ) (ho : Odd k) (hb : k < 509203)
    (he : k ∉ exceptions) (ht : k ∉ todo) : Success k := by
  obtain ⟨i, rfl⟩ := ho
  by_cases hg : gaps.testBit i = true
  · have ha : ∀ x ∈ exceptions ++ remaining, x % 2 = 1 := by
      simpa only [List.all_eq_true, beq_iff_eq] using odd_all
    rw [← marks_eq] at hg
    have hm := (List.mem_append.mp (marks_mem _ _ ha hg)).resolve_left he
    have hp := List.all_eq_true.mp partition_ok.1 _ hm
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hp
    rcases hp with hp|hp
    · exact further_ok _ hp
    · have hc := List.all_eq_true.mp classified.1 _ hp
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
      exact verified_ok _ (hc.resolve_right ht)
  · exact combined i (by omega) (by omega) (by simpa using hg)

set_option maxHeartbeats 0 in
theorem initial_range (k : ℕ) (ho : Odd k) (hk : k < 2293) : Success k := by
  have h : (exceptions ++ todo).all (fun a => decide (2293 ≤ a)) = true := by
    decide +kernel
  have hnot : k ∉ exceptions ++ todo := fun he =>
    (Nat.not_le.mpr hk) (of_decide_eq_true (List.all_eq_true.mp h k he))
  exact outside k ho (by omega) (fun he => hnot (List.mem_append.mpr (.inl he)))
    (fun ht => hnot (List.mem_append.mpr (.inr ht)))

end RieselBatch
#print axioms RieselBatch.initial_range
#print axioms RieselBatch.outside
