import Mathlib
namespace OMA.S_oeis_a186189

def kolakoskiPrefix : ℕ → List ℕ
  | 0 => [1, 2, 2]
  | n + 1 =>
    let word := kolakoskiPrefix n
    let runLength := word.getD (n + 2) 1
    let symbol := if n % 2 = 0 then 1 else 2
    word ++ List.replicate runLength symbol

def countTwos (n : ℕ) : ℕ :=
  ((kolakoskiPrefix n).take n).count 2

lemma prefix_starts_one (n : ℕ) : ∃ xs, kolakoskiPrefix n = 1 :: xs := by
  induction n with
  | zero => exact ⟨[2, 2], rfl⟩
  | succ n ih =>
    obtain ⟨xs, hx⟩ := ih
    simp only [kolakoskiPrefix, hx, List.cons_append]
    exact ⟨_, rfl⟩

lemma countTwos_lt_self {n : ℕ} (hn : 0 < n) : countTwos n < n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  obtain ⟨xs, hx⟩ := prefix_starts_one (m+1)
  have h := List.count_le_length (l := xs.take m) (a := 2)
  have h' := List.length_take_le m xs
  simp only [countTwos, hx, List.take_succ_cons, List.count_cons]
  norm_num
  omega

lemma countTwos_zero : countTwos 0 = 0 := rfl
lemma countTwos_one : countTwos 1 = 0 := rfl

lemma iterate_eventually_le_one (n : ℕ) :
    ∃ j : ℕ, 0 < j ∧ (countTwos^[j]) n ≤ 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      exact ⟨1, by decide, by simp [countTwos_zero]⟩
    · obtain ⟨j, hj, hstop⟩ := ih (countTwos n) (countTwos_lt_self (Nat.pos_of_ne_zero hn))
      exact ⟨j + 1, by omega, by simpa only [Function.iterate_succ_apply] using hstop⟩

lemma exists_least_hitting_time (n : ℕ) :
    ∃ k, IsLeast {j : ℕ | 0 < j ∧ (countTwos^[j]) n ≤ 1} k := by
  let h := iterate_eventually_le_one n
  exact ⟨Nat.find h, Nat.find_spec h, fun _ hj => Nat.find_min' h hj⟩

lemma iterate_stays_le_one {n : ℕ} (hn : n ≤ 1) (j : ℕ) :
    (countTwos^[j]) n ≤ 1 := by
  induction j with
  | zero => exact hn
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have hx : (countTwos^[j]) n = 0 ∨ (countTwos^[j]) n = 1 := by omega
    rcases hx with h | h <;> simp [h, countTwos_zero, countTwos_one]

lemma iterate_stays_after_hit {n k j : ℕ} (h : (countTwos^[k]) n ≤ 1)
    (hkj : k ≤ j) : (countTwos^[j]) n ≤ 1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkj
  rw [Nat.add_comm, Function.iterate_add_apply]
  exact iterate_stays_le_one h d

lemma target_implies_dyadic_bounds
    (hmain : ∀ n : ℕ, 0 < n →
      ∃ k : ℕ, IsLeast {j : ℕ | 0 < j ∧ (countTwos^[j]) n ≤ 1} k ∧
        (k = Nat.log 2 n ∨ k = Nat.log 2 n + 1))
    {j : ℕ} (hj : 0 < j) :
    (countTwos^[j]) (2 ^ j - 1) ≤ 1 ∧
      1 < (countTwos^[j]) (2 ^ (j + 1)) := by
  constructor
  · have hp : 1 < 2 ^ j := Nat.one_lt_pow (by omega) (by decide)
    obtain ⟨k, hk, hlog⟩ := hmain (2 ^ j - 1) (by omega)
    have hl : Nat.log 2 (2 ^ j - 1) < j :=
      Nat.log_lt_of_lt_pow' (by omega) (by omega)
    exact iterate_stays_after_hit hk.1.2 (by omega)
  · obtain ⟨k, hk, hlog⟩ := hmain (2 ^ (j + 1)) (by positivity)
    rw [Nat.log_pow (by decide : 1 < 2)] at hlog
    by_contra! h
    have hkj : k ≤ j := hk.2 ⟨hj, h⟩
    omega

end OMA.S_oeis_a186189
