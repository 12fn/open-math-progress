import Mathlib
namespace OMA.S_oeis_a249280
def revAdd (m : ℕ) : ℕ := m + Nat.ofDigits 10 (Nat.digits 10 m).reverse
def IsPandigital (m : ℕ) : Prop := ∀ d < 10, d ∈ Nat.digits 10 m
end OMA.S_oeis_a249280

open OMA.S_oeis_a249280

namespace ReverseAddCertificates

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ce0bb038571b8ff573cf09d6765a983ab676c87/reductions/oeis-a249280.R1.lean#L898-L941 (via LTS Wiki)
/-- Verify a complete first-hit certificate for any prescribed collection of decimal digits. -/
private theorem verify_delay (wanted : List ℕ) (d k n : ℕ) :
    let places : ℕ → ℕ → List ℕ := Nat.rec (fun _ => [])
      (fun _ prior z => if z=0 then [] else z%10 :: prior (z/10))
    let allPresent (ds : List ℕ) := wanted.all fun digit => ds.contains digit
    let hit : ℕ → ℕ → Bool := Nat.rec (fun z => decide (z<10^d) && allPresent (places d z))
      (fun _ prior z => decide (z<10^d) && !(allPresent (places d z)) &&
        prior (z + Nat.ofDigits 10 (places d z).reverse))
    hit k n = true →
      (∀ j : ℕ, j < k → ¬ ∀ t ∈ wanted, t ∈ Nat.digits 10 (revAdd^[j] n)) ∧
      (∀ t ∈ wanted, t ∈ Nat.digits 10 (revAdd^[k] n)) := by
  intro places allPresent hit checked
  have correct (b z : ℕ) (h : z < 10^b) : places b z = Nat.digits 10 z := by
    induction b generalizing z with
    | zero =>
      have : z = 0 := by simpa using h
      simp [places,this]
    | succ b ih =>
      by_cases hz : z=0
      · simp [places,hz]
      · change (if z = 0 then [] else z%10 :: places b (z/10)) = _
        rw [if_neg hz, Nat.digits_eq_cons_digits_div (by decide) hz, ih]
        exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).mpr (by simpa only [pow_succ] using h)
  have all_iff (ds : List ℕ) : allPresent ds = true ↔ ∀ t ∈ wanted, t ∈ ds := by
    simp [allPresent]
  induction k generalizing n with
  | zero =>
    change (decide (n<10^d) && allPresent (places d n)) = true at checked
    simp only [Bool.and_eq_true, decide_eq_true_eq] at checked
    exact ⟨by omega, (all_iff _).mp (correct d n checked.1 ▸ checked.2)⟩
  | succ k ih =>
    change (decide (n<10^d) && !(allPresent (places d n)) &&
      hit k (n + Nat.ofDigits 10 (places d n).reverse)) = true at checked
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at checked
    rw [correct d n checked.1.1] at checked
    have hn := ih (revAdd n) checked.2
    refine ⟨?_, by simpa only [Function.iterate_succ_apply] using hn.2⟩
    intro j hj
    cases j with
    | zero =>
      intro h
      have ht := (all_iff _).mpr h
      simp [checked.1.2] at ht
    | succ j =>
      simpa only [Function.iterate_succ_apply] using hn.1 j (by omega)

theorem first_hit_71_1909530004030 :
    (∀ k : ℕ, k < 71 → ¬ IsPandigital (revAdd^[k] 1909530004030)) ∧
      IsPandigital (revAdd^[71] 1909530004030) := by
  simpa only [IsPandigital, List.mem_range] using
    verify_delay (List.range 10) 64 71 1909530004030 (by decide +kernel)

theorem first_hit_68_19194993409160 :
    (∀ k : ℕ, k < 68 → ¬ IsPandigital (revAdd^[k] 19194993409160)) ∧
      IsPandigital (revAdd^[68] 19194993409160) := by
  simpa only [IsPandigital, List.mem_range] using
    verify_delay (List.range 10) 64 68 19194993409160 (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ce0bb038571b8ff573cf09d6765a983ab676c87/reductions/oeis-a249280.R1.lean#L943-L947 (via LTS Wiki)
theorem first_hit_75_10205893945 :
    (∀ k : ℕ, k < 75 → ¬ IsPandigital (revAdd^[k] 10205893945)) ∧
      IsPandigital (revAdd^[75] 10205893945) := by
  simpa only [IsPandigital, List.mem_range] using
    verify_delay (List.range 10) 64 75 10205893945 (by decide +kernel)

theorem first_hit_67_191889680400170 :
    (∀ k : ℕ, k < 67 → ¬ IsPandigital (revAdd^[k] 191889680400170)) ∧
      IsPandigital (revAdd^[67] 191889680400170) := by
  simpa only [IsPandigital, List.mem_range] using
    verify_delay (List.range 10) 64 67 191889680400170 (by decide +kernel)

theorem first_hit_73_4998140000000000000000000000000000000000000000000000000000004998140 :
    (∀ k : ℕ, k < 73 → ¬ IsPandigital (revAdd^[k] 4998140000000000000000000000000000000000000000000000000000004998140)) ∧
      IsPandigital (revAdd^[73] 4998140000000000000000000000000000000000000000000000000000004998140) := by
  simpa only [IsPandigital, List.mem_range] using
    verify_delay (List.range 10) 128 73 4998140000000000000000000000000000000000000000000000000000004998140 (by decide +kernel)

end ReverseAddCertificates
