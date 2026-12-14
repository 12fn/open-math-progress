import Base
namespace OMA.S_oeis_a347943

lemma twoOddPartitions_without_one (n : ℕ) (hn : 8 ≤ n) :
    ∃ p ∈ Nat.Partition.odds (n+1), ∃ r ∈ Nat.Partition.odds (n+1),
      1 ∉ p.parts ∧ 1 ∉ r.parts ∧ p ≠ r := by
  by_cases he : Even (n+1)
  · let p : Nat.Partition (n+1) :=
      { parts := 3 ::ₘ (n-2) ::ₘ 0
        parts_pos := by simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false]; intros i hi; omega
        parts_sum := by simp; omega }
    let r : Nat.Partition (n+1) :=
      { parts := 5 ::ₘ (n-4) ::ₘ 0
        parts_pos := by simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false]; intros i hi; omega
        parts_sum := by simp; omega }
    refine ⟨p, ?_, r, ?_, ?_, ?_, ?_⟩
    · simp only [Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter,
        Finset.mem_univ, true_and]
      intro i hi
      simp only [p, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hi
      simp only [Nat.even_iff, Nat.odd_iff] at he ⊢
      omega
    · simp only [Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter,
        Finset.mem_univ, true_and]
      intro i hi
      simp only [r, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hi
      simp only [Nat.even_iff, Nat.odd_iff] at he ⊢
      omega
    · simp only [p, Multiset.mem_cons, Multiset.notMem_zero, or_false]; omega
    · simp only [r, Multiset.mem_cons, Multiset.notMem_zero, or_false]; omega
    · intro h
      have hp : 3 ∈ p.parts := by simp [p]
      rw [h] at hp
      simp only [r, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hp
      simp only [Nat.even_iff] at he
      omega
  · let p := Nat.Partition.indiscrete (n+1)
    let r : Nat.Partition (n+1) :=
      { parts := 3 ::ₘ 3 ::ₘ (n-5) ::ₘ 0
        parts_pos := by simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false]; intros i hi; omega
        parts_sum := by simp; omega }
    refine ⟨p, ?_, r, ?_, ?_, ?_, ?_⟩
    · simp [p, Nat.Partition.odds, Nat.Partition.restricted,
        Nat.Partition.indiscrete_parts, Nat.odd_iff, Nat.even_iff] at he ⊢
      omega
    · simp only [Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter,
        Finset.mem_univ, true_and]
      intro i hi
      simp only [r, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hi
      simp only [Nat.even_iff, Nat.odd_iff] at he ⊢
      omega
    · simp [p]; omega
    · simp only [r, Multiset.mem_cons, Multiset.notMem_zero, or_false]; omega
    · intro h
      have hr : 3 ∈ r.parts := by simp [r]
      rw [← h] at hr
      simp [p] at hr
      omega

lemma q_add_two_le_succ {n : ℕ} (hn : 8 ≤ n) : q n+2 ≤ q (n+1) := by
  let f : Nat.Partition n → Nat.Partition (n+1) := fun p =>
    { parts := 1 ::ₘ p.parts
      parts_pos := by
        intro i hi
        rcases Multiset.mem_cons.mp hi with rfl | hi
        · omega
        · exact p.parts_pos hi
      parts_sum := by simp [p.parts_sum, Nat.add_comm] }
  have hf : Function.Injective f := by
    intro p r h
    apply Nat.Partition.ext
    simpa [f] using congrArg Nat.Partition.parts h
  have hfmem : ∀ p ∈ Nat.Partition.odds n, f p ∈ Nat.Partition.odds (n+1) := by
    intro p hp
    simp only [Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter,
      Finset.mem_univ, true_and] at hp ⊢
    intro i hi
    rcases Multiset.mem_cons.mp hi with rfl | hi
    · decide
    · exact hp i hi
  obtain ⟨p,hp,r,hr,hp1,hr1,hpr⟩ := twoOddPartitions_without_one n hn
  let s := (Nat.Partition.odds n).image f
  have hpnot : p ∉ s := by
    intro h
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp h
    exact hp1 (by simp [f])
  have hrnot : r ∉ s := by
    intro h
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp h
    exact hr1 (by simp [f])
  have hs : insert p (insert r s) ⊆ Nat.Partition.odds (n+1) := by
    apply Finset.insert_subset hp
    apply Finset.insert_subset hr
    exact Finset.image_subset_iff.mpr hfmem
  have hh := Finset.card_le_card hs
  rw [Finset.card_insert_of_notMem (by simp [hpnot, hpr]),
    Finset.card_insert_of_notMem hrnot] at hh
  have hc : s.card = q n := by
    dsimp only [s]
    rw [Finset.card_image_of_injective _ hf, ← q_eq_odds]
  rw [hc, ← q_eq_odds] at hh
  omega

lemma no_consecutive_q {i j : ℕ} (hi : 8 ≤ i) : q i+1 ≠ q j := by
  intro he
  have hij : i < j := by
    by_contra h
    have := q_monotone (show j ≤ i by omega)
    omega
  have hstep := q_add_two_le_succ hi
  have hle := q_monotone (show i+1 ≤ j by omega)
  omega
end OMA.S_oeis_a347943
