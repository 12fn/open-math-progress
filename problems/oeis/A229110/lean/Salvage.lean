import Mathlib

-- Definitions from the target statement.
namespace OMA.S_oeis_a229110


/-- `sigmaFun n` is the sum of the positive divisors of `n`. -/
def sigmaFun (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter (fun d => n % d = 0)).sum (fun k => k)

/-- `antisigmaFun n` is the sum of the positive integers `<= n` that do not
divide `n`. -/
def antisigmaFun (n : ℕ) : ℕ :=
  (Finset.Icc 1 n).sum (fun k => k) - sigmaFun n

/-- `a229110 n`: the sum of the non-divisors of `n`, reduced modulo `n`. -/
def a229110 (n : ℕ) : ℕ := antisigmaFun n % n

/-- A positive integer is hemiperfect when its abundancy index is a
half-integer: `sigma(n) / n = k + 1/2` for some integer `k`. -/
def Hemiperfect (n : ℕ) : Prop :=
  ∃ k : ℕ, 2 * sigmaFun n = (2 * k + 1) * n


end OMA.S_oeis_a229110

namespace OMA.A229110Barrier
open OMA.S_oeis_a229110

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/reductions/oeis-a229110.R1.lean#L24-L29 (via LTS Wiki)
lemma sum_Icc_two (n : ℕ) : 2 * (Finset.Icc 1 n).sum (fun k => k) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
    ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/reductions/oeis-a229110.R1.lean#L31-L34 (via LTS Wiki)
lemma sigma_le (n : ℕ) : sigmaFun n ≤ (Finset.Icc 1 n).sum (fun k => k) := by
  unfold sigmaFun
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

lemma odd_zero_iff_dvd (n : ℕ) (hn : Odd n) : a229110 n = 0 ↔ n ∣ sigmaFun n := by
  obtain ⟨j, hj⟩ := hn
  have hs := sum_Icc_two n
  have hsd : n ∣ (Finset.Icc 1 n).sum (fun k => k) := by
    refine ⟨j + 1, ?_⟩
    nlinarith
  unfold a229110 antisigmaFun
  rw [← Nat.dvd_iff_mod_eq_zero]
  constructor
  · intro hd
    have ha : n ∣ ((Finset.Icc 1 n).sum (fun k => k) - sigmaFun n) + sigmaFun n := by
      rwa [Nat.sub_add_cancel (sigma_le n)]
    exact (Nat.dvd_add_right hd).mp ha
  · intro hd
    exact Nat.dvd_sub hsd hd

lemma odd_not_hemiperfect (n : ℕ) (hn : Odd n) : ¬ Hemiperfect n := by
  rintro ⟨k, hk⟩
  have ho : Odd ((2 * k + 1) * n) := (by exact ⟨k, by omega⟩ : Odd (2 * k + 1)).mul hn
  have he : Even ((2 * k + 1) * n) := by
    rw [← hk]
    exact ⟨sigmaFun n, by omega⟩
  exact (Nat.not_even_iff_odd.mpr ho) he

theorem target_implies_no_odd_perfect_sigma
    (h : ∀ n : ℕ, 1 ≤ n → (a229110 n = 0 ↔ n = 1 ∨ Hemiperfect n)) :
    ∀ n : ℕ, Odd n → sigmaFun n ≠ 2 * n := by
  intro n hn hp
  have hnpos : 1 ≤ n := by obtain ⟨j, hj⟩ := hn; omega
  have hd : n ∣ sigmaFun n := ⟨2, by omega⟩
  have hz := (odd_zero_iff_dvd n hn).mpr hd
  rcases (h n hnpos).mp hz with he | he
  · subst n
    norm_num [sigmaFun, Finset.sum_filter] at hp
  · exact odd_not_hemiperfect n hn he

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a229110.R1.H2.R1.H1.lean#L10-L20 (via LTS Wiki)
lemma sigmaFun_eq (n : ℕ) (hn : 0 < n) : sigmaFun n = ∑ d ∈ n.divisors, d := by
  unfold sigmaFun
  congr 1
  ext d
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨Nat.dvd_of_mod_eq_zero h3, by omega⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos h1 hn, Nat.le_of_dvd hn h1⟩, Nat.mod_eq_zero_of_dvd h1⟩

theorem target_implies_no_odd_perfect
    (h : ∀ n : ℕ, 1 ≤ n → (a229110 n = 0 ↔ n = 1 ∨ Hemiperfect n)) :
    ∀ n : ℕ, Odd n → ¬ Nat.Perfect n := by
  intro n hn hp
  have hnpos : 0 < n := by obtain ⟨j, hj⟩ := hn; omega
  apply target_implies_no_odd_perfect_sigma h n hn
  rw [sigmaFun_eq n hnpos]
  exact (Nat.perfect_iff_sum_divisors_eq_two_mul hnpos).mp hp

end OMA.A229110Barrier

#print axioms OMA.A229110Barrier.target_implies_no_odd_perfect

