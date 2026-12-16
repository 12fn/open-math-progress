import TargetRed
namespace TernaryBound
open Finset OMA.S_oeis_a240886 OMA.R_oeis_a240886_R1

def wt (n : ℕ) := (8/7 : ℚ)^(Nat.digits 3 n).sum

def mass (n : ℕ) := ∑ j ∈ range n, wt j

lemma wt_pos (n : ℕ) : 0 < wt n := by unfold wt; positivity

lemma wt_append (n d : ℕ) (hd : d < 3) : wt (3*n+d) = (8/7 : ℚ)^d * wt n := by
  rw [wt, wt, add_comm, digit_append n d hd, pow_add]

lemma mass_step (n : ℕ) : mass (n+1) = mass n + wt n := sum_range_succ _ n

lemma mass_triple (n : ℕ) : mass (3*n) = 169/49 * mass n := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    rw [Nat.mul_succ, mass_step, mass_step, mass_step, ih, mass_step n,
        wt_append _ 2 (by decide), wt_append _ 1 (by decide)]
    have z : wt (3*n) = wt n := by simpa using wt_append n 0 (by decide)
    rw [z]; ring

lemma mass_prefix (w n : ℕ) (hn : n ≤ 3^w) :
    mass n ≤ n * (169/147 : ℚ)^w := by
  induction w generalizing n with
  | zero =>
    rw [pow_zero] at hn
    interval_cases n <;> norm_num [mass, wt]
  | succ w ih =>
    rw [pow_succ] at hn ⊢
    obtain ⟨q,r,h,rfl⟩ : ∃ q r, r < 3 ∧ n = 3*q+r :=
      ⟨n/3,n%3, Nat.mod_lt _ (by decide), (Nat.div_add_mod _ _).symm⟩
    have hq := ih q (by omega)
    by_cases hr : r = 0
    · subst r
      rw [add_zero, mass_triple]
      push_cast
      linarith
    have hq' := ih (q+1) (by omega)
    rw [mass_step] at hq'
    push_cast at hq'
    have e : wt (3*q) = wt q := by simpa using wt_append q 0 (by decide)
    rcases (show r=1 ∨ r=2 by omega) with rfl|rfl
    · rw [mass_step, mass_triple, e]
      push_cast
      linarith only [hq, hq', wt_pos q]
    · rw [mass_step, mass_step, mass_triple, e, wt_append _ 1 (by decide)]
      push_cast
      linarith only [hq, hq', wt_pos q]

