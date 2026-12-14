import Mathlib

-- Exact recurrence from the target statement, reproduced for standalone checking.
namespace OMA.S_oeis_a330411

def z (b n : ℕ) (z0 : ℤ) : ℕ → ℤ
  | 0 => z0
  | k + 1 => ((b : ℤ) * z b n z0 k) % ((k + 1 + n : ℕ) : ℤ)

end OMA.S_oeis_a330411

namespace OMA.A330411Barrier
open OMA.S_oeis_a330411

lemma zero_persists (b n : ℕ) (a : ℤ) (K : ℕ) (h : z b n a K = 0) :
    ∀ k, K ≤ k → z b n a k = 0 := by
  intro k hk
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [Nat.add_succ, z, ih (by omega)]
    simp

lemma nonneg_succ (b n k : ℕ) (a : ℤ) : 0 ≤ z b n a (k + 1) := by
  exact Int.emod_nonneg _ (by positivity)

lemma lt_modulus_succ (b n k : ℕ) (a : ℤ) :
    z b n a (k + 1) < (k + 1 + n : ℕ) := by
  exact Int.emod_lt_of_pos _ (by positivity)

lemma binary_bounds (n j : ℕ) :
    0 ≤ z 2 n (n : ℤ) j ∧ z 2 n (n : ℤ) j < (j + 1 + n : ℕ) := by
  cases j with
  | zero => simp [z]
  | succ j =>
    constructor
    · exact nonneg_succ _ _ _ _
    · have h := lt_modulus_succ 2 n j (n : ℤ)
      push_cast at h ⊢
      omega

def digit (n j : ℕ) : ℤ :=
  (2 * z 2 n (n : ℤ) j) / (j + 1 + n : ℕ)

lemma digit_binary (n j : ℕ) : digit n j = 0 ∨ digit n j = 1 := by
  have hb := binary_bounds n j
  have hm : (0 : ℤ) < (j + 1 + n : ℕ) := by positivity
  have h0 : 0 ≤ digit n j := Int.ediv_nonneg (by omega) (by omega)
  have h2 : digit n j < 2 := (Int.ediv_lt_iff_lt_mul hm).mpr (by omega)
  omega

lemma digit_step (n j : ℕ) :
    z 2 n (n : ℤ) (j+1) =
      2 * z 2 n (n : ℤ) j - (j+1+n : ℕ) * digit n j := by
  simpa [z, digit] using
    (Int.emod_def (2 * z 2 n (n : ℤ) j) (j+1+n : ℕ))

lemma weighted_step (n j : ℕ) :
    (z 2 n (n : ℤ) j : ℚ) / 2^(n+j) =
      (z 2 n (n : ℤ) (j+1) : ℚ) / 2^(n+j+1) +
      (digit n j : ℚ) * (n+j+1 : ℕ) / 2^(n+j+1) := by
  have h := congrArg (fun x : ℤ => (x : ℚ)) (digit_step n j)
  push_cast at h ⊢
  rw [pow_succ]
  field_simp
  nlinarith

lemma telescoping (n K : ℕ) :
    (n : ℚ) / 2^n =
      (z 2 n (n : ℤ) K : ℚ) / 2^(n+K) +
      ∑ j ∈ Finset.range K, (digit n j : ℚ) * (n+j+1 : ℕ) / 2^(n+j+1) := by
  induction K with
  | zero => simp [z]
  | succ K ih =>
    rw [Finset.sum_range_succ]
    have h := weighted_step n K
    simpa only [Nat.add_assoc] using (by linarith :
      (n : ℚ) / 2^n = (z 2 n (n : ℤ) (K+1) : ℚ) / 2^(n+K+1) +
        ((∑ j ∈ Finset.range K, (digit n j : ℚ) * (n+j+1 : ℕ) / 2^(n+j+1)) +
        (digit n K : ℚ) * (n+K+1 : ℕ) / 2^(n+K+1)))

lemma representation_of_zero (n K : ℕ) (h : z 2 n (n : ℤ) K = 0) :
    (n : ℚ) / 2^n =
      ∑ j ∈ Finset.range K, (digit n j : ℚ) * (n+j+1 : ℕ) / 2^(n+j+1) := by
  simpa [h] using telescoping n K

lemma digit_first (n : ℕ) (hn : 1 ≤ n) : digit n 0 = 1 := by
  have hb := digit_binary n 0
  have hmul : (n+1 : ℕ) ≤ (2 : ℤ) * n := by push_cast; omega
  have hm : (0 : ℤ) < (n+1 : ℕ) := by positivity
  have hge : 1 ≤ digit n 0 := by
    change 1 ≤ (2 * (n : ℤ)) / (0+1+n : ℕ)
    rw [Int.le_ediv_iff_mul_le (by positivity)]
    push_cast
    omega
  omega

lemma finite_representation_of_zero (n K : ℕ) (hn : 2 ≤ n)
    (hzero : z 2 n (n : ℤ) K = 0) :
    ∃ A : Finset ℕ, 2 ≤ A.card ∧ (∀ a ∈ A, n < a) ∧
      (n : ℚ) / 2^n = ∑ a ∈ A, (a : ℚ) / 2^a := by
  let S := (Finset.range K).filter (fun j => digit n j = 1)
  have hK : 0 < K := by
    by_contra h
    have : K = 0 := by omega
    subst K
    simp [z] at hzero
    omega
  have hfirst : digit n 0 = 1 := digit_first n (by omega)
  have hmem : 0 ∈ S := by simp [S, hK, hfirst]
  have hsum : (n : ℚ) / 2^n =
      ∑ j ∈ S, (n+j+1 : ℕ) / (2 : ℚ)^(n+j+1) := by
    rw [representation_of_zero n K hzero]
    simp only [S, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j hj
    rcases digit_binary n j with h | h <;> simp [h]
  have hcard : 2 ≤ S.card := by
    by_contra hcard
    have hle : S.card ≤ 1 := by omega
    have hall : ∀ j ∈ S, j = 0 := by
      intro j hj
      exact Finset.card_le_one.mp hle j hj 0 hmem
    have heq : S = {0} := by
      ext j
      simp only [Finset.mem_singleton]
      exact ⟨fun hj => hall j hj, fun hj => hj ▸ hmem⟩
    rw [heq] at hsum
    simp only [Finset.sum_singleton, Nat.add_zero] at hsum
    rw [pow_succ] at hsum
    have hnq : (2 : ℚ) ≤ n := by exact_mod_cast hn
    push_cast at hsum
    field_simp at hsum
    nlinarith
  refine ⟨S.image (fun j => n+j+1), ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective S (fun a b h => by omega)]
    exact hcard
  · intro a ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
    omega
  · rw [Finset.sum_image (by intro a ha b hb h; dsimp at h; omega)]
    exact hsum

lemma one_representation :
    (1 : ℚ) / 2 = 3 / 2^3 + 6 / 2^6 + 8 / 2^8 := by norm_num

theorem target_implies_erdos261_part_ii
    (H : ∀ b n : ℕ, 1 < b → 0 < n → ∀ z0 : ℤ,
      ∃ K : ℕ, ∀ k : ℕ, K ≤ k → z b n z0 k = 0) :
    ∀ n : ℕ, 0 < n → ∃ A : Finset ℕ,
      2 ≤ A.card ∧ (∀ a ∈ A, 0 < a) ∧
      (n : ℚ) / 2^n = ∑ a ∈ A, (a : ℚ) / 2^a := by
  intro n hn
  by_cases h1 : n = 1
  · subst n
    refine ⟨{3, 6, 8}, ?_, ?_, ?_⟩ <;> norm_num
  · obtain ⟨K, hK⟩ := H 2 n (by omega) hn (n : ℤ)
    obtain ⟨A, hc, ha, hs⟩ := finite_representation_of_zero n K (by omega) (hK K le_rfl)
    exact ⟨A, hc, fun a h => lt_trans hn (ha a h), hs⟩

end OMA.A330411Barrier

#print axioms OMA.A330411Barrier.target_implies_erdos261_part_ii
