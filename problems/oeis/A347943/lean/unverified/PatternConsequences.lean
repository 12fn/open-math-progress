import Base
namespace OMA.S_oeis_a347943

lemma q_first_three (i : ℕ) (hi : i < 3) : q i = 1 := by
  interval_cases i <;> rw [q_eq_countRec] <;> decide

lemma shifted_one_has_seven {i j k : ℕ} (hi : 5 ≤ i) (hj : 5 ≤ j)
    (hk : 5 ≤ k) (he : q i+q j=q k+1) : 7 ≤ a (q k+1) := by
  let n := q k+1
  let s : Finset (ℕ × ℕ) := {(0,k),(1,k),(2,k),(k,0),(k,1),(k,2),(i,j)}
  have hc : s.card = 7 := by
    simp (disch := simp [Prod.mk.injEq]; omega) [s, Finset.card_insert_of_notMem]
  have hq0 := q_first_three 0 (by omega)
  have hq1 := q_first_three 1 (by omega)
  have hq2 := q_first_three 2 (by omega)
  have hB := pair_indices_bounded he
  have hkB : k < n+4 := by
    have := index_le_q_add_four k
    dsimp [n]; omega
  have hs : s ⊆ pairsBelow (n+4) n := by
    intro ij hij
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hij
    rcases hij with h|h|h|h|h|h|h <;> subst ij <;>
      simp only [pairsBelow, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        hq0, hq1, hq2, Prod.fst, Prod.snd] <;> dsimp [n] at * <;> omega
  have hh := Finset.card_le_card hs
  rw [hc, ← a_eq_card_bounded] at hh
  exact hh

lemma no_shifted_one_of_claim
    (hmain : ∀ n : ℕ, 29696 < n → a n ∈ ({0,1,2,4,6} : Finset ℕ))
    {i j k : ℕ} (hi : 5 ≤ i) (hj : 5 ≤ j) (hn : 29696 < q k+1) :
    q i+q j ≠ q k+1 := by
  intro he
  have hk : 5 ≤ k := by
    by_contra hk
    have := q_monotone (show k ≤ 5 by omega)
    rw [q_five] at this
    omega
  have hh := shifted_one_has_seven hi hj hk he
  have hm := hmain (q k+1) hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  omega

lemma progression_search_bounds {i j k : ℕ}
    (hi : 5 ≤ i) (hj : 5 ≤ j) (hk : 5 ≤ k)
    (hij : i < j) (he : q i+q j=2*q k) :
    i < k ∧ k < j ∧ q j < 2*q k := by
  have hstrict : q i < q j := by
    have := q_strictMono_tail (show i-5 < j-5 by omega)
    simpa [Nat.sub_add_cancel hi, Nat.sub_add_cancel hj] using this
  constructor
  · by_contra h
    have := q_monotone (show k ≤ i by omega)
    omega
  constructor
  · by_contra h
    have := q_monotone (show j ≤ k by omega)
    omega
  · have := q_pos i
    omega
end OMA.S_oeis_a347943
