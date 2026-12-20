import Table
namespace Gasket
noncomputable section

def initialRow (N : ℕ) : Row := fun k => value N k

theorem small_start (N : ℕ) (h : 3 ≤ N) (hu : N ≤ 19) :
    Strict N (initialRow N) ∧ spreadRatio N (initialRow N) ≤ 1/4 := by
  have full := rows_verified
  rw [List.all_eq_true] at full
  have c := full (N-3) (by rw [List.mem_range]; omega)
  rw [Nat.sub_add_cancel h] at c
  simp only [validates,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at c
  have st : Strict N (initialRow N) := by
    unfold Strict LC initialRow
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro k hk
      exact_mod_cast (c.2 k (by omega)).1
    · intro k hk
      exact_mod_cast ((c.2 k (by omega)).2 hk).le
    · exact_mod_cast (c.2 0 (by omega)).2 (by omega)
  refine ⟨st,?_⟩
  have hp := st.1.1 0 (Nat.zero_le _)
  have hq := st.1.1 (N-1) (by omega)
  have hg := pos_g st.1
  have e : (N-1:ℝ) * initialRow N 1 * initialRow N (N-1) ≤ N * initialRow N 0 * initialRow N N := by
    rw [← Nat.cast_one (R := ℝ),← Nat.cast_sub (show 1 ≤ N by omega)]
    unfold initialRow
    exact_mod_cast c.1
  unfold spreadRatio
  rw [div_le_iff₀ (by positivity)]
  unfold alpha gamma
  field_simp
  linarith only [e]

#print axioms rows_verified
#print axioms small_start
end
end Gasket
