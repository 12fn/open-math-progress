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



def subsetCount (k n : ℕ) : ℕ :=
  ∑ s ∈ (Finset.Icc 1 k).powerset, if ∑ x ∈ s, x = n then 1 else 0

lemma subsetCount_zero (n : ℕ) : subsetCount 0 n = if n = 0 then 1 else 0 := by
  simp only [subsetCount, Finset.Icc_eq_empty_of_lt (by decide : (0 : ℕ) < 1),
    Finset.powerset_empty, Finset.sum_singleton, Finset.sum_empty]
  simp only [eq_comm]

lemma subsetCount_succ (k n : ℕ) :
    subsetCount (k+1) n = subsetCount k n +
      if k+1 ≤ n then subsetCount k (n-(k+1)) else 0 := by
  have he : Finset.Icc 1 (k+1) = insert (k+1) (Finset.Icc 1 k) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hn : k+1 ∉ Finset.Icc 1 k := by simp
  simp only [subsetCount, he, Finset.sum_powerset_insert hn]
  congr 1
  by_cases hk : k+1 ≤ n
  · simp only [if_pos hk]
    apply Finset.sum_congr rfl
    intro s hs
    have hns : k+1 ∉ s := fun h => hn (Finset.mem_powerset.mp hs h)
    rw [Finset.sum_insert hns]
    have heq : (k+1 + ∑ x ∈ s, x) = n ↔ (∑ x ∈ s, x) = n-(k+1) := by omega
    simp only [heq]
  · simp only [if_neg hk]
    apply Finset.sum_eq_zero
    intro s hs
    have hns : k+1 ∉ s := fun h => hn (Finset.mem_powerset.mp hs h)
    rw [Finset.sum_insert hns]
    split_ifs with h
    · omega
    · rfl

lemma q_eq_subsetCount (n : ℕ) : q n = subsetCount n n := by
  rw [q, subsetCount, Finset.sum_boole, Nat.cast_id]
  apply Finset.card_bij (fun p hp => p.parts.toFinset)
  · intro p hp
    have hnd : p.parts.Nodup := (Finset.mem_filter.mp hp).2
    simp only [Finset.mem_filter, Finset.mem_powerset]
    constructor
    · intro x hx
      have hm : x ∈ p.parts := Multiset.mem_toFinset.mp hx
      exact Finset.mem_Icc.mpr ⟨p.parts_pos hm, p.le_of_mem_parts hm⟩
    · have hv : p.parts.toFinset.val = p.parts := by
        rw [Multiset.toFinset_val, hnd.dedup]
      change (p.parts.toFinset.val.map id).sum = n
      rw [hv]
      simpa using p.parts_sum
  · intro p hp r hr h
    apply Nat.Partition.ext
    have hp' : p.parts.Nodup := (Finset.mem_filter.mp hp).2
    have hr' : r.parts.Nodup := (Finset.mem_filter.mp hr).2
    have hh := congrArg Finset.val h
    simpa only [Multiset.toFinset_val, hp'.dedup, hr'.dedup] using hh
  · intro s hs
    obtain ⟨hb, hsum⟩ := Finset.mem_filter.mp hs
    have hb' := Finset.mem_powerset.mp hb
    let p : Nat.Partition n :=
      { parts := s.val
        parts_pos := by
          intro i hi
          exact (Finset.mem_Icc.mp (hb' hi)).1
        parts_sum := by simpa using hsum }
    refine ⟨p, ?_, ?_⟩
    · simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and]
      exact s.nodup
    · simp [p]

def countRec : ℕ → ℕ → ℕ
  | 0, n => if n = 0 then 1 else 0
  | k+1, n => countRec k n + if k+1 ≤ n then countRec k (n-(k+1)) else 0

lemma countRec_eq (k n : ℕ) : countRec k n = subsetCount k n := by
  induction k generalizing n with
  | zero => exact (subsetCount_zero n).symm
  | succ k ih => simp only [countRec, subsetCount_succ, ih]

lemma q_eq_countRec (n : ℕ) : q n = countRec n n := by
  rw [countRec_eq, q_eq_subsetCount]


lemma q_five : q 5 = 3 := by rw [q_eq_countRec]; decide

lemma q_strictMono_tail : StrictMono (fun n => q (n+5)) := by
  apply strictMono_nat_of_lt_succ
  intro n
  simpa only [Nat.add_right_comm n 1 5] using q_lt_succ (n := n+5) (by omega)

lemma q_injective_large {i j : ℕ} (hi : 5 ≤ i) (hj : 5 ≤ j)
    (h : q i = q j) : i = j := by
  have h' : q ((i-5)+5) = q ((j-5)+5) := by simpa [Nat.sub_add_cancel hi, Nat.sub_add_cancel hj]
  have := q_strictMono_tail.injective h'
  omega

lemma pair_indices_of_le_q {n B i j : ℕ} (hB : n ≤ q B)
    (h : q i + q j = n) : i < B ∧ j < B := by
  have hi : 0 < q i := q_pos i
  have hj : 0 < q j := q_pos j
  constructor
  · by_contra hh
    have := q_monotone (show B ≤ i by omega)
    omega
  · by_contra hh
    have := q_monotone (show B ≤ j by omega)
    omega

def pairsBelow (B n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range B) ×ˢ (Finset.range B)).filter (fun ij => q ij.1 + q ij.2 = n)

lemma a_eq_card_pairsBelow {n B : ℕ} (hB : n ≤ q B) :
    a n = (pairsBelow B n).card := by
  rw [a, ← Set.ncard_coe_finset]
  congr 1
  ext ij
  simp only [pairsBelow, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
    Finset.mem_range, Set.mem_setOf_eq]
  exact ⟨fun h => ⟨pair_indices_of_le_q hB h, h⟩, fun h => h.2⟩

lemma a_eq_card_bounded (n : ℕ) : a n = (pairsBelow (n+4) n).card := by
  rw [a, ← Set.ncard_coe_finset]
  congr 1
  ext ij
  simp only [pairsBelow, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
    Finset.mem_range, Set.mem_setOf_eq]
  exact ⟨fun h => ⟨pair_indices_bounded h, h⟩, fun h => h.2⟩

lemma pairsBelow_card_decomposition (B n : ℕ) :
    (pairsBelow B n).card =
      2 * ((pairsBelow B n).filter (fun ij => ij.1 < ij.2)).card +
        ((Finset.range B).filter (fun i => 2*q i = n)).card := by
  let s := pairsBelow B n
  have hswap : (s.filter (fun ij => ij.1 < ij.2)).card =
      (s.filter (fun ij => ij.2 < ij.1)).card := by
    apply Finset.card_bij (fun ij _ => ij.swap)
    · intro ij hij
      simpa [s, pairsBelow, Nat.add_comm, and_assoc, and_left_comm, and_comm] using hij
    · intro ij hij kl hkl he
      exact Prod.swap_injective he
    · intro ij hij
      refine ⟨ij.swap, ?_, Prod.swap_swap ij⟩
      simpa [s, pairsBelow, Nat.add_comm, and_assoc, and_left_comm, and_comm] using hij
  have hdiag : (s.filter (fun ij => ij.1 = ij.2)).card =
      ((Finset.range B).filter (fun i => 2*q i = n)).card := by
    apply Finset.card_bij (fun ij _ => ij.1)
    · intro ij hij
      simp only [s, pairsBelow, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hij ⊢
      rcases hij with ⟨⟨⟨hi, hj⟩, hs⟩, he⟩
      exact ⟨hi, by rw [he] at hs ⊢; omega⟩
    · intro ij hij kl hkl he
      have hi := (Finset.mem_filter.mp hij).2
      have hk := (Finset.mem_filter.mp hkl).2
      exact Prod.ext he (by omega)
    · intro i hi
      refine ⟨(i,i), ?_, rfl⟩
      simpa [s, pairsBelow, two_mul] using hi
  have hpart : s.card = (s.filter (fun ij => ij.1 < ij.2)).card +
      (s.filter (fun ij => ij.2 < ij.1)).card +
      (s.filter (fun ij => ij.1 = ij.2)).card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := s) (p := fun ij => ij.1 < ij.2)
    have h2 := Finset.card_filter_add_card_filter_not
      (s := s.filter (fun ij => ¬ij.1 < ij.2)) (p := fun ij => ij.2 < ij.1)
    have he1 : (s.filter (fun ij => ¬ij.1 < ij.2)).filter (fun ij => ij.2 < ij.1) =
        s.filter (fun ij => ij.2 < ij.1) := by
          apply Finset.ext
          intro ij
          simp only [Finset.mem_filter]
          constructor
          · intro h; exact ⟨h.1.1, h.2⟩
          · intro h; exact ⟨⟨h.1, by omega⟩, h.2⟩
    have he2 : (s.filter (fun ij => ¬ij.1 < ij.2)).filter (fun ij => ¬ij.2 < ij.1) =
        s.filter (fun ij => ij.1 = ij.2) := by
          apply Finset.ext
          intro ij
          simp only [Finset.mem_filter]
          constructor
          · intro h; exact ⟨h.1.1, by omega⟩
          · intro h; exact ⟨⟨h.1, by omega⟩, by omega⟩
    rw [he1, he2] at h2
    omega
  dsimp [s] at hpart hswap hdiag
  omega

end OMA.S_oeis_a347943
