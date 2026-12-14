import Mathlib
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

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
theorem run_test : chunks 7 1000 5 = true := by decide +kernel
#print axioms run_test
