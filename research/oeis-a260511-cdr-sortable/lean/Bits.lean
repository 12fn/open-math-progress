import Mathlib.Data.List.Permutation

namespace Packed

-- The index of a bit is a sign mask. If its k-th bit is zero,
-- toggling that bit adds exactly 2^k to the index.
theorem toggle_low (s k : ℕ) (h : s.testBit k = false) :
    s ^^^ (2 ^ k) = 2 ^ k + s := by
  have parity := Nat.xor_mod_two_eq_one (a := s) (b := 2 ^ k)
  have halves := Nat.xor_div_two (a := s) (b := 2 ^ k)
  induction k generalizing s with
  | zero =>
    simp only [Nat.testBit_eq_decide_div_mod_eq, Nat.pow_zero, Nat.div_one,
      decide_eq_false_iff_not] at h
    simp only [Nat.pow_zero, Nat.xor_zero, show (1:ℕ)/2 = 0 from rfl] at *
    have hh : (s ^^^ 1) % 2 = 1 := parity.mpr (by simp [h])
    omega
  | succ k ih =>
    rw [Nat.testBit_add_one] at h
    have small := ih (s/2) h (Nat.xor_mod_two_eq_one) (Nat.xor_div_two)
    rw [Nat.pow_succ] at *
    rw [Nat.mul_div_cancel _ (by decide : 0 < 2), small] at halves
    omega

theorem toggle_high (s k : ℕ) (h : s.testBit k = true) :
    s = 2 ^ k + (s ^^^ 2 ^ k) := by
  have rev := toggle_low (s ^^^ 2 ^ k) k (by simp [h])
  simpa only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] using rev

-- Python uses a complemented mask. Only bits at indices below N matter.
def LowMask (N k m : ℕ) : Prop := ∀ i < N, m.testBit i = !(i.testBit k)

def swap (m k w : ℕ) : ℕ :=
  ((w &&& m) <<< (2 ^ k)) ||| ((w >>> (2 ^ k)) &&& m)

theorem read_swap {N k m : ℕ} (good : LowMask N k m) (w s : ℕ) (hs : s < N) :
    (swap m k w).testBit s = w.testBit (s ^^^ 2 ^ k) := by
  simp only [swap, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and,
    Nat.testBit_shiftRight, good s hs, good (s - 2^k) (Nat.lt_of_le_of_lt (Nat.sub_le s _) hs)]
  cases bit : s.testBit k with
  | false =>
    have e := toggle_low s k bit
    by_cases ge : s ≥ 2 ^ k
    · have prev : (s - 2 ^ k).testBit k = true := by
        cases b : (s - 2 ^ k).testBit k with
        | true => rfl
        | false =>
          have x := toggle_low (s - 2 ^ k) k b
          rw [Nat.add_sub_of_le ge] at x
          have y := congrArg (fun z => Nat.testBit z k) x
          simp [b, bit] at y
      simp [prev, e]
    · simp [ge,e]
  | true =>
    have eq := toggle_high s k bit
    have ge : s ≥ 2 ^ k := by omega
    have diff : s - 2 ^ k = s ^^^ 2 ^ k := by omega
    simp [ge, diff, bit]

-- Multiple swaps correspond to one XOR of the sign code.
def permute (low : ℕ → ℕ) (ks : List ℕ) (w : ℕ) :=
  ks.foldl (fun z k => swap (low k) k z) w

def delta (ks : List ℕ) := ks.foldr (fun k z => z ^^^ 2 ^ k) 0

theorem read_permute {low : ℕ → ℕ} {n : ℕ} (ks : List ℕ)
    (h : ∀ k ∈ ks, k < n ∧ LowMask (2^n) k (low k))
    (w s : ℕ) (hs : s < 2^n) :
    delta ks < 2^n ∧ (permute low ks w).testBit s = w.testBit (s ^^^ delta ks) := by
  induction ks generalizing w with
  | nil => simp [permute,delta]; omega
  | cons k ks ih =>
    obtain ⟨hk,hm⟩ := h k (by simp)
    obtain ⟨d,e⟩ := ih (fun j hj => h j (by simp [hj])) (swap (low k) k w)
    have pp : (2:ℕ)^k < 2^n := Nat.pow_lt_pow_right (by decide) hk
    change delta ks ^^^ 2^k < 2^n ∧
      (permute low ks (swap (low k) k w)).testBit s = w.testBit (s ^^^ (delta ks ^^^ 2^k))
    exact ⟨Nat.xor_lt_two_pow d pp, by
      rw [e, read_swap hm w _ (Nat.xor_lt_two_pow hs d), Nat.xor_assoc]⟩

#print axioms read_permute
end Packed
