import Growth

namespace A211384Partial
open OMA.S_oeis_a211384

theorem eventually_above_slope {B d : ℕ} (hd : 0 < d) (hs : B*d < a d) :
    ∃ N, ∀ n ≥ N, B*n < a n := by
  refine ⟨(B*d+1)*d, ?_⟩
  intro n hn
  let q := n/d
  have hq : B*d + 1 ≤ q := (Nat.le_div_iff_mul_le hd).mpr hn
  have hl : q*d ≤ n := Nat.div_mul_le_self n d
  have hu : n < (q+1)*d := by simpa only [mul_comm d] using Nat.lt_mul_div_succ n hd
  calc
    B*n ≤ B*((q+1)*d) := Nat.mul_le_mul_left _ hu.le
    _ < q*(B*d+1) := by nlinarith
    _ ≤ q*a d := Nat.mul_le_mul_left _ hs
    _ ≤ a (q*d) := multiple_lower q d
    _ ≤ a n := term_strict.monotone hl

theorem superlinear (B : ℕ) : ∃ N, ∀ n ≥ N, B*n < a n := by
  suffices h : ∀ k : ℕ, ∃ N, ∀ n ≥ N, (k+2)*n < a n by
    obtain ⟨N,hN⟩ := h B
    exact ⟨N, fun n hn => lt_of_le_of_lt (Nat.mul_le_mul_right n (by omega)) (hN n hn)⟩
  intro k
  induction k with
  | zero => exact eventually_above_slope (d := 8) (by decide) (by decide)
  | succ k ih =>
    obtain ⟨N,hN⟩ := ih
    obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (max N 3)
    have h3 : 3 ≤ p := by omega
    have hl := hN p (by omega)
    apply eventually_above_slope (d := 2*p) (by omega)
    have hdouble := double_prime_lower hprime h3
    nlinarith

end A211384Partial
