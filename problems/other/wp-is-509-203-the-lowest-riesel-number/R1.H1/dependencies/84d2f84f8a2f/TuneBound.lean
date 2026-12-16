import QuarterRows
namespace RieselBatch

def bitsFor (k : ℕ) := k.log2 + 1

def descentCost (k n : ℕ) :=
  if 3300000 ≤ n ∧ k%2=1 then 2 else 3

def descentLength (k n : ℕ) :=
  if n < 3000000 then 320 else (n / (4 * descentCost k n * bitsFor k)).sqrt + 1

def tuned (k n : ℕ) :=
  if n < 3000000 then quarter n else
    n / 4 + ((descentCost k n * descentLength k n + 3) * bitsFor k + 20) / 4 - 2

def fits (k n : ℕ) : Bool :=
  let r := tuned k n + 2
  let b := bitsFor k
  let L := descentLength k n
  let t := 4*r-n
  let v := n-3*r
  decide (3*r ≤ n ∧ n < 4*r ∧ k ≤ 2^b ∧ b+2 < t ∧
    L+2 ≤ 1024 ∧ 10+b*(2*L+3) < t ∧
    (10+b*(3*L+3) < t ∨ k%2=1) ∧ 2*b*L+v < t*L)

theorem tuned_sizes (k n : ℕ) (hf : fits k n = true) :
    let r := tuned k n + 2
    let L := descentLength k n
    let t := 4*r-n
    let v := n-3*r
    3*r ≤ n ∧ n < 4*r ∧ 4*k < 2^t ∧ (L+2)*k^(2*L+3) < 2^t ∧
      ((L+2)*k^(3*L+3) < 2^t ∨ Nat.Coprime (2^t) k) ∧
      k^(2*L)*2^v < (2^t)^L := by
  let b := bitsFor k
  let L := descentLength k n
  let r := tuned k n + 2
  let t := 4*r-n
  let v := n-3*r
  simp only [fits,decide_eq_true_eq] at hf
  obtain ⟨h3,h4,hk,ht,hl,hs,he,hu⟩ := hf
  refine ⟨h3,h4,?_,?_,?_,?_⟩
  · calc
      _ ≤ 2^2 * 2^b := Nat.mul_le_mul_left 4 hk
      _ < 2^t := by
        rw [← pow_add, add_comm 2 b]
        exact Nat.pow_lt_pow_right (by decide) ht
  · calc
      _ ≤ 2^10 * (2^b)^(2*L+3) := Nat.mul_le_mul hl (Nat.pow_le_pow_left hk _)
      _ < 2^t := by
        rw [← pow_mul,← pow_add]
        exact Nat.pow_lt_pow_right (by decide) hs
  · rcases he with he | he
    · left
      calc
        _ ≤ 2^10 * (2^b)^(3*L+3) := Nat.mul_le_mul hl (Nat.pow_le_pow_left hk _)
        _ < 2^t := by
          rw [← pow_mul,← pow_add]
          exact Nat.pow_lt_pow_right (by decide) he
    · right
      exact (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr he)).pow_left t
  · calc
      _ ≤ (2^b)^(2*L) * 2^v := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hk _)
      _ < (2^t)^L := by
        rw [← pow_mul,← pow_add,← pow_mul,← mul_assoc, mul_comm b 2]
        exact Nat.pow_lt_pow_right (by decide) hu

end RieselBatch
#print axioms RieselBatch.tuned_sizes
