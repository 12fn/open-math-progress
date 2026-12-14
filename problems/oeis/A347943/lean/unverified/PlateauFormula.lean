import Base
namespace OMA.S_oeis_a347943

def rowCount (i n : ℕ) : ℕ :=
  ((Finset.range (n+4)).filter (fun j => q i+q j=n ∧ i<j)).card

def shiftedCount (c n : ℕ) : ℕ :=
  ((Finset.range (n+4)).filter (fun j => c+q j=n)).card

def tailUpperCount (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.Ico 5 (n+4), rowCount i n

lemma upperCount_eq_sum_rows (n : ℕ) :
    upperCount n = ∑ i ∈ Finset.range (n+4), rowCount i n := by
  simp only [upperCount, rowCount, pairsBelow, Finset.filter_filter,
    Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_product]

lemma q_initial (i : ℕ) (hi : i < 5) : q i = if i < 3 then 1 else 2 := by
  interval_cases i <;> rw [q_eq_countRec] <;> decide

lemma rowCount_initial {n i : ℕ} (hn : 4 < n) (hi : i < 5) :
    rowCount i n = shiftedCount (q i) n := by
  unfold rowCount shiftedCount
  congr 1
  apply Finset.filter_congr
  intro j hj
  constructor
  · exact And.left
  · intro he
    refine ⟨he, ?_⟩
    by_contra h
    have hji : j ≤ i := by omega
    have := q_monotone hji
    have hqi := q_initial i hi
    split_ifs at hqi <;> omega

lemma shiftedCount_le_one {n c : ℕ} (hn : 4 < n) (hc : c ≤ 2) :
    shiftedCount c n ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro i hi j hj
  obtain ⟨_, hi⟩ := Finset.mem_filter.mp hi
  obtain ⟨_, hj⟩ := Finset.mem_filter.mp hj
  have hil : 5 ≤ i := by
    by_contra h
    have := q_initial i (by omega)
    split_ifs at this <;> omega
  have hjl : 5 ≤ j := by
    by_contra h
    have := q_initial j (by omega)
    split_ifs at this <;> omega
  exact q_injective_large hil hjl (by omega)

lemma upperCount_plateau_formula {n : ℕ} (hn : 4 < n) :
    upperCount n = 3*shiftedCount 1 n+2*shiftedCount 2 n+tailUpperCount n := by
  rw [upperCount_eq_sum_rows,
    ← Finset.sum_range_add_sum_Ico (fun i => rowCount i n) (show 5 ≤ n+4 by omega)]
  change (∑ i ∈ Finset.range 5, rowCount i n) + tailUpperCount n = _
  have hrows : (∑ i ∈ Finset.range 5, rowCount i n) =
      ∑ i ∈ Finset.range 5, shiftedCount (q i) n := by
    apply Finset.sum_congr rfl
    intro i hi
    exact rowCount_initial hn (Finset.mem_range.mp hi)
  rw [hrows]
  norm_num [Finset.sum_range_succ, q_initial]
  omega

lemma a_plateau_formula {n : ℕ} (hn : 4 < n) :
    a n = 6*shiftedCount 1 n+4*shiftedCount 2 n+2*tailUpperCount n+diagonalCount n := by
  rw [a_decomposition, upperCount_plateau_formula hn]
  omega
end OMA.S_oeis_a347943
