import Mathlib

namespace OMA.S_oeis_a108068
def a (n : ℕ) : ℕ :=
  ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
    (fun p => Nat.factorial p.1 * Nat.factorial p.2 = n)).card
end OMA.S_oeis_a108068

namespace OMA.A108068Partial
open Finset
open OMA.S_oeis_a108068

lemma index_le_of_product {i j n : ℕ}
    (h : i.factorial * j.factorial = n) : i ≤ n := by
  calc
    i ≤ i.factorial := Nat.self_le_factorial i
    _ ≤ i.factorial * j.factorial := Nat.le_mul_of_pos_right _ (Nat.factorial_pos j)
    _ = n := h

lemma mem_solutions {i j n : ℕ} :
    (i,j) ∈ ((range (n+1) ×ˢ range (n+1)).filter
      (fun p => p.1.factorial * p.2.factorial = n)) ↔
    i.factorial * j.factorial = n := by
  simp only [mem_filter, mem_product, mem_range]
  constructor
  · exact And.right
  · intro h
    exact ⟨⟨by have := index_le_of_product h; omega,
      by have := index_le_of_product (Nat.mul_comm _ _ |>.trans h); omega⟩, h⟩

lemma zero_value : a 0 = 0 := by decide
lemma one_value : a 1 = 4 := by decide

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9c78af60dc77f888606d0b5edc810fc1c735f783/proofs/oeis-a108068.R1.H1.lean (via LTS Wiki)
lemma lt_seven_of_mul_fac_eq {i j : ℕ}
    (h : Nat.factorial i * Nat.factorial j = 720) : i < 7 := by
  by_contra hge
  have hi7 : 7 ≤ i := by omega
  have hle : Nat.factorial 7 ≤ Nat.factorial i := Nat.factorial_le hi7
  have fac_seven : Nat.factorial 7 = 5040 := by decide
  rw [fac_seven] at hle
  have hj : 1 ≤ Nat.factorial j := Nat.factorial_pos j
  have hmul : 5040 * 1 ≤ Nat.factorial i * Nat.factorial j := Nat.mul_le_mul hle hj
  omega

lemma six_at_720 : a 720 = 6 := by
  have hf : ((range (720+1) ×ˢ range (720+1)).filter
      (fun p => p.1.factorial * p.2.factorial = 720)) =
      ((range 7 ×ˢ range 7).filter
      (fun p => p.1.factorial * p.2.factorial = 720)) := by
    ext ⟨i,j⟩
    rw [mem_solutions]
    simp only [mem_filter, mem_product, mem_range]
    exact ⟨fun h => ⟨⟨lt_seven_of_mul_fac_eq h,
      lt_seven_of_mul_fac_eq (Nat.mul_comm _ _ |>.trans h)⟩,h⟩, And.right⟩
  unfold a
  rw [hf]
  decide

lemma six_mem_range : 6 ∈ Set.range a := ⟨720, six_at_720⟩

lemma add_two_le_factorial {k : ℕ} (hk : 3 ≤ k) : k + 2 ≤ k.factorial := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [Nat.factorial_succ]
    nlinarith

def sixPairs (k : ℕ) : Finset (ℕ × ℕ) :=
  {(0,k.factorial), (1,k.factorial), (k,k.factorial-1),
   (k.factorial-1,k), (k.factorial,1), (k.factorial,0)}

lemma sixPairs_card {k : ℕ} (hk : 3 ≤ k) : (sixPairs k).card = 6 := by
  have hf := add_two_le_factorial hk
  have h01 : (0 : ℕ) ≠ 1 := by omega
  have hk0 : k ≠ 0 := by omega
  have hk1 : k ≠ 1 := by omega
  have hf0 : k.factorial ≠ 0 := by omega
  have hf1 : k.factorial ≠ 1 := by omega
  have hkf : k ≠ k.factorial := by omega
  have hkm : k ≠ k.factorial - 1 := by omega
  have hm0 : k.factorial - 1 ≠ 0 := by omega
  have hm1 : k.factorial - 1 ≠ 1 := by omega
  have hmf : k.factorial - 1 ≠ k.factorial := by omega
  simp [sixPairs, hk0, hk1, hf0, hf1, hkf, hkm, hm0, hm1, hmf,
    Ne.symm hk0, Ne.symm hk1, Ne.symm hf0, Ne.symm hf1,
    Ne.symm hkf, Ne.symm hkm, Ne.symm hm0, Ne.symm hm1, Ne.symm hmf]

lemma sixPairs_subset {k : ℕ} :
    sixPairs k ⊆ ((range (k.factorial.factorial+1) ×ˢ
      range (k.factorial.factorial+1)).filter
      (fun p => p.1.factorial * p.2.factorial = k.factorial.factorial)) := by
  intro p hp
  have hf : k.factorial * (k.factorial - 1).factorial = k.factorial.factorial := by
    conv_rhs => rw [← Nat.sub_add_cancel (Nat.factorial_pos k), Nat.factorial_succ]
    simp only [Nat.sub_add_cancel (Nat.factorial_pos k)]
  simp only [sixPairs, mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rw [mem_solutions] <;> simp [hf, Nat.mul_comm]

lemma six_le_iterated_factorial {k : ℕ} (hk : 3 ≤ k) :
    6 ≤ a k.factorial.factorial := by
  rw [← sixPairs_card hk]
  exact card_le_card sixPairs_subset

lemma solutions_eq_sixPairs_of_bound {k : ℕ} (hk : 3 ≤ k)
    (hbound : a k.factorial.factorial ≤ 6) :
    ((range (k.factorial.factorial+1) ×ˢ range (k.factorial.factorial+1)).filter
      (fun p => p.1.factorial * p.2.factorial = k.factorial.factorial)) = sixPairs k := by
  apply Eq.symm
  apply eq_of_subset_of_card_le sixPairs_subset
  simpa only [sixPairs_card hk, a] using hbound

lemma factorial_index_suranyi_of_bound (hbound : ∀ n, a n ≤ 6)
    {k u v : ℕ} (hk : 3 ≤ k) (hu : 2 ≤ u) (huv : u ≤ v)
    (heq : u.factorial * v.factorial = k.factorial.factorial) :
    u = k ∧ v = k.factorial - 1 := by
  have hf := add_two_le_factorial hk
  have hp := mem_solutions.mpr heq
  rw [solutions_eq_sixPairs_of_bound hk (hbound _)] at hp
  simp only [sixPairs, mem_insert, mem_singleton, Prod.mk.injEq] at hp
  omega

lemma greatest_implies_factorial_index_suranyi
    (hmain : IsGreatest (Set.range a) 6)
    {k u v : ℕ} (hk : 3 ≤ k) (hu : 2 ≤ u) (huv : u ≤ v)
    (heq : u.factorial * v.factorial = k.factorial.factorial) :
    u = k ∧ v = k.factorial - 1 := by
  apply factorial_index_suranyi_of_bound (fun n => hmain.2 ⟨n, rfl⟩) hk hu huv heq

lemma greatest_excludes_nontrivial_factorial_index
    (hmain : IsGreatest (Set.range a) 6)
    {k u v : ℕ} (hk : 3 ≤ k) (hu : 2 ≤ u) (huv : u ≤ v)
    (hv : v + 2 ≤ k.factorial) :
    u.factorial * v.factorial ≠ k.factorial.factorial := by
  intro heq
  have hh := greatest_implies_factorial_index_suranyi hmain hk hu huv heq
  have hf := add_two_le_factorial hk
  omega

/-- Equality with the unrestricted set of ordered factorial representations. -/
lemma solutions_as_set (n : ℕ) :
    (↑((range (n+1) ×ˢ range (n+1)).filter
      (fun p => p.1.factorial * p.2.factorial = n)) : Set (ℕ × ℕ)) =
    {p | p.1.factorial * p.2.factorial = n} := by
  ext ⟨i,j⟩
  exact mem_solutions

lemma representations_finite (n : ℕ) :
    Set.Finite {p : ℕ × ℕ | p.1.factorial * p.2.factorial = n} := by
  rw [← solutions_as_set]
  exact Finset.finite_toSet _

lemma representations_ncard (n : ℕ) :
    Set.ncard {p : ℕ × ℕ | p.1.factorial * p.2.factorial = n} = a n := by
  rw [← solutions_as_set, Set.ncard_coe_finset]
  rfl

/-- Kane's global maximum-six conjecture, expressed using unrestricted sets. -/
def kaneGlobalBound : Prop :=
  (∀ n : ℕ, Set.ncard {p : ℕ × ℕ | p.1.factorial * p.2.factorial = n} ≤ 6) ∧
  ∃ n : ℕ, Set.ncard {p : ℕ × ℕ | p.1.factorial * p.2.factorial = n} = 6

lemma greatest_iff_kane_global : IsGreatest (Set.range a) 6 ↔ kaneGlobalBound := by
  simp only [kaneGlobalBound, representations_ncard]
  constructor
  · intro h
    exact ⟨fun n => h.2 ⟨n, rfl⟩, h.1⟩
  · rintro ⟨hbound, hwitness⟩
    refine ⟨hwitness, ?_⟩
    rintro x ⟨n, rfl⟩
    exact hbound n

end OMA.A108068Partial
