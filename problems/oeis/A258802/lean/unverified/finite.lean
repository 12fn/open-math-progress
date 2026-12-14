def cut (n : ℕ) : ℕ :=
  if 1000 < n then 1000 else if 31 < n then 31 else if 5 < n then 5 else
  if 2 < n then 2 else 1

def test (n : ℕ) : Bool := decide (2 ≤ n) && Nat.gcd n (cut n).factorial == 1

theorem test_iff {n : ℕ} (hn : n ≤ 1000000) : test n = true ↔ n.Prime := by
  simp only [test, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, ← Nat.coprime_iff_gcd_eq_one]
  constructor
  · rintro ⟨h2,hc⟩
    have h : n.sqrt < cut n + 1 := by
      rw [Nat.sqrt_lt]
      unfold cut
      split_ifs <;> omega
    rw [Nat.prime_def_le_sqrt]
    refine ⟨h2,?_⟩
    intro m hm hms hd
    have hv := hc.of_dvd_left hd
    have hu := hv.of_dvd_right (Nat.dvd_factorial (by omega) (by omega) : m ∣ (cut n).factorial)
    have : m = 1 := by simpa using hu
    omega
  · intro hp
    have h2 := hp.two_le
    exact ⟨h2,hp.coprime_factorial_of_lt (by unfold cut; split_ifs <;> omega)⟩

def trial (p a : ℕ) : Bool := decide (a*(a+1) ≤ p) && test (a + p/a * (p%a))

def seek (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | k+1, a => trial p a || seek p k (a+1)

def batch (start : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => (!test (start+k) || seek (start+k) 100 2) && batch start k

def chunks (start size : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => batch (start+size*k) size && chunks start size k

theorem smaller {p a : ℕ} (ha : 2 ≤ a) (hl : a * (a+1) ≤ p) :
    a + p/a * (p%a) < p := by
  have hc := Nat.mod_lt p (show 0 < a by omega)
  have hab : a + 1 ≤ p / a := by
    rw [Nat.le_div_iff_mul_le (by omega), Nat.mul_comm]
    exact hl
  have he := Nat.mod_add_div p a
  nlinarith [Nat.mul_le_mul_left (p/a) hc]

theorem trial_good {p a : ℕ} (hp : p.Prime) (hm : p ≤ 1000000)
    (ha : 2 ≤ a) (h : trial p a = true) : GoodBase p (p/a) := by
  simp only [trial, Bool.and_eq_true, decide_eq_true_eq] at h
  exact (desc_iff hp ha h.1).mpr ((test_iff ((smaller ha h.1).le.trans hm)).mp h.2)

theorem seek_good {p : ℕ} (hp : p.Prime) (hm : p ≤ 1000000)
    (k a : ℕ) (ha : 2 ≤ a) (h : seek p k a = true) : ∃ b, GoodBase p b := by
  induction k generalizing a with
  | zero => simp [seek] at h
  | succ k ih =>
    rw [seek, Bool.or_eq_true] at h
    rcases h with h|h
    · exact ⟨_, trial_good hp hm ha h⟩
    · exact ih (a+1) (by omega) h

theorem batch_good {p : ℕ} (hp : p.Prime) (hm : p ≤ 1000000)
    (s k : ℕ) (hs : s ≤ p) (hl : p < s + k)
    (h : batch s k = true) : ∃ b, GoodBase p b := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [batch, Bool.and_eq_true] at h
    by_cases he : p = s+k
    · rw [← he, (test_iff hm).mpr hp] at h
      exact seek_good hp hm 100 2 (by omega) h.1
    · exact ih (by omega) h.2

theorem chunks_good {p : ℕ} (hp : p.Prime) (hm : p ≤ 1000000)
    (s k n : ℕ) (hs : s ≤ p) (hl : p < s + k*n)
    (h : chunks s k n = true) : ∃ b, GoodBase p b := by
  induction n with
  | zero => simp at hl; omega
  | succ n ih =>
    rw [chunks, Bool.and_eq_true] at h
    rw [Nat.mul_succ] at hl
    by_cases he : p < s+k*n
    · exact ih he h.2
    · exact batch_good hp hm (s+k*n) k (by omega) (by omega) h.1
