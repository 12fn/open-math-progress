import Mathlib
namespace OMA.S_oeis_a347943

def q (m : ℕ) : ℕ := (Nat.Partition.distincts m).card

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

example : q 5 = 3 := by rw [q_eq_countRec]; decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
example : q 70 = 29927 := by rw [q_eq_countRec]; decide

end OMA.S_oeis_a347943
