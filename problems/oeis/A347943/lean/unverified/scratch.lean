import Mathlib

namespace OMA.S_oeis_a347943

def q (m : ℕ) : ℕ := (Nat.Partition.distincts m).card
noncomputable def a (n : ℕ) : ℕ := Set.ncard {mk : ℕ × ℕ | q mk.1 + q mk.2 = n}

lemma q_eq_odds (n : ℕ) : q n = (Nat.Partition.odds n).card :=
  (Nat.Partition.card_odds_eq_card_distincts n).symm

private def addOne {n : ℕ} (p : Nat.Partition n) : Nat.Partition (n+1) where
  parts := 1 ::ₘ p.parts
  parts_pos := by simp only [Multiset.mem_cons]; intro i hi; rcases hi with rfl | hi; omega; exact p.parts_pos hi
  parts_sum := by simp [p.parts_sum, Nat.add_comm]

lemma q_monotone : Monotone q := by
  apply monotone_nat_of_le_succ
  intro n
  rw [q_eq_odds, q_eq_odds]
  apply Finset.card_le_card_of_injOn (fun p => addOne p)
  · intro p hp
    simp only [Finset.mem_coe, Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    intro i hi
    simp only [addOne, Multiset.mem_cons] at hi
    rcases hi with rfl | hi
    · decide
    · exact hp i hi
  · intro p hp r hr he
    apply Nat.Partition.ext
    simpa [addOne] using congrArg Nat.Partition.parts he

lemma q_pos (n : ℕ) : 0 < q n := by
  apply Finset.card_pos.mpr
  refine ⟨Nat.Partition.indiscrete n, ?_⟩
  simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and]
  exact (Multiset.nodup_singleton n).filter _

private lemma addOne_mem {n : ℕ} {p : Nat.Partition n}
    (hp : p ∈ Nat.Partition.odds n) : addOne p ∈ Nat.Partition.odds (n+1) := by
  simp only [Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter,
    Finset.mem_univ, true_and] at hp ⊢
  intro i hi
  simp only [addOne, Multiset.mem_cons] at hi
  rcases hi with rfl | hi
  · decide
  · exact hp i hi

private lemma oddPartition_without_one (n : ℕ) (hn : 5 ≤ n) :
    ∃ p ∈ Nat.Partition.odds (n+1), 1 ∉ p.parts := by
  by_cases he : Even (n+1)
  · let p : Nat.Partition (n+1) :=
      { parts := 3 ::ₘ (n-2) ::ₘ 0
        parts_pos := by simp only [Multiset.mem_cons, Multiset.mem_cons, Multiset.notMem_zero, or_false]; intros i hi; omega
        parts_sum := by simp; omega }
    refine ⟨p, ?_, ?_⟩
    · simp only [Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter,
        Finset.mem_univ, true_and]
      intro i hi
      simp only [p, Multiset.mem_cons, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hi
      rcases hi with rfl | rfl
      · decide
      · simp only [Nat.even_iff] at he ⊢
        omega
    · simp only [p, Multiset.mem_cons, Multiset.mem_cons, Multiset.notMem_zero, or_false]
      omega
  · refine ⟨Nat.Partition.indiscrete (n+1), ?_, ?_⟩
    · simp [Nat.Partition.odds, Nat.Partition.restricted,
        Nat.Partition.indiscrete_parts, Nat.odd_iff, Nat.even_iff] at he ⊢
      omega
    · simp
      omega

lemma q_lt_succ {n : ℕ} (hn : 5 ≤ n) : q n < q (n+1) := by
  rw [q_eq_odds, q_eq_odds]
  have hinj : Function.Injective (@addOne n) := by
    intro p r h
    apply Nat.Partition.ext
    simpa [addOne] using congrArg Nat.Partition.parts h
  rw [← Finset.card_image_of_injective _ hinj]
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨Finset.image_subset_iff.mpr (fun _ hp => addOne_mem hp), ?_⟩
  obtain ⟨p, hp, h1⟩ := oddPartition_without_one n hn
  intro heq
  rw [← heq] at hp
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hp
  exact h1 (by simp [addOne])

lemma index_le_q_add_four (n : ℕ) : n ≤ q n + 4 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn : 5 ≤ n
    · have := q_lt_succ hn
      omega
    · have := q_pos (n+1)
      omega

lemma pair_indices_bounded {n i j : ℕ} (h : q i + q j = n) :
    i < n + 4 ∧ j < n + 4 := by
  have := index_le_q_add_four i
  have := index_le_q_add_four j
  have := q_pos i
  have := q_pos j
  omega

lemma pairs_finite (n : ℕ) :
    Set.Finite {ij : ℕ × ℕ | q ij.1 + q ij.2 = n} := by
  apply (Finset.finite_toSet ((Finset.range (n+4)) ×ˢ (Finset.range (n+4)))).subset
  intro ij hij
  simpa only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] using pair_indices_bounded hij

end OMA.S_oeis_a347943

