import Band
namespace TernaryBound
open Finset OMA.S_oeis_a240886 OMA.R_oeis_a240886_R1

def crosses (a S p : ℕ) := gsF p (S / p + 2) >>> (a % p)

theorem test_crosses {a S p i : ℕ} (hp : 0 < p) (hi : i < S) :
    (crosses a S p).testBit i = true ↔ p ∣ a+i := by
  have ha := Nat.mod_lt a hp
  have hb := Nat.lt_mul_div_succ S hp
  have small : a%p+i < p*(S/p+2) := by rw [Nat.mul_succ]; omega
  simp only [crosses, Nat.testBit_shiftRight, gsF_eq hp, testBit_gs hp,
    decide_eq_true_eq, small, and_true, Nat.dvd_iff_mod_eq_zero, Nat.mod_add_mod]

def mark (a S : ℕ) : List ℕ → ℕ
  | [] => 0
  | p :: l => crosses a S p ||| mark a S l

def survivors (l : List ℕ) (a S : ℕ) := (2^S - 1) ^^^ mark a S l

def avoided (l : List ℕ) (n : ℕ) : Prop := ∀ p ∈ l, ¬p ∣ n
instance (l : List ℕ) (n : ℕ) : Decidable (avoided l n) := by
  unfold avoided
  infer_instance

theorem test_survivors {l : List ℕ} {a S i : ℕ} (hl : ∀ p ∈ l, 2 ≤ p) (hi : i < S) :
    (survivors l a S).testBit i = true ↔ avoided l (a+i) := by
  have aux : (mark a S l).testBit i = true ↔ ∃ p ∈ l, p ∣ a+i := by
    induction l with
    | nil => simp [mark]
    | cons p l ih =>
      have hp : 2 ≤ p := hl p (by simp)
      have h := ih (fun q hq => hl q (by simp [hq]))
      simp [mark, test_crosses (by omega : 0 < p) hi, h]
  simp [survivors, Nat.testBit_two_pow_sub_one, hi, ← Bool.not_eq_true, aux, avoided]

def atLeast (d a m p r : ℕ) :=
  pcnt d (m &&& ((2^(2^d)-1) ^^^ band a (2^d) p r))

def contribution (d a m q : ℕ) :=
  atLeast d a m (3*q) q + atLeast d a m (3*q) (2*q)

def score (d a m : ℕ) : ℕ → ℕ
  | 0 => 0
  | w + 1 => score d a m w + contribution d a m (3^w)

def segment (l : List ℕ) (w d a : ℕ) := score d a (survivors l a (2^d)) w

