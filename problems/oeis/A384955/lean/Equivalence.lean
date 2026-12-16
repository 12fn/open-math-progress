import Half

namespace OMA.DecimalMultinomial

open OMA.S_oeis_a384955

structure Signature where
  sum : ℕ
  excess : ℕ
  three : ℕ
  seven : ℕ
  deriving DecidableEq

def signature (n : ℕ) : Signature :=
  let ds := Nat.digits 10 n
  ⟨ds.sum, total delta ds, total threes ds, total sevens ds⟩

def stripped (n : ℕ) := n.divMaxPow 10

def candidate (z : Signature) : ℕ := stripped (proxy z.sum z.excess z.three z.seven)

theorem shifted_a (n t : ℕ) : a (10^t*n) = a n := by
  by_cases hn : n = 0
  · simp [hn]
  · simp [a, trailing_digits n t (Nat.pos_of_ne_zero hn)]

theorem shifted_signature (n t : ℕ) : signature (10^t*n) = signature n := by
  by_cases hn : n = 0
  · simp [hn]
  · have d : delta 0 = 0 := by decide +kernel
    simp [signature,total,trailing_digits n t (Nat.pos_of_ne_zero hn),d,threes,sevens]

theorem stripped_a (n : ℕ) : a (stripped n) = a n := by
  exact (shifted_a (stripped n) (padicValNat 10 n)).symm.trans
    (congrArg a (Nat.pow_padicValNat_mul_divMaxPow 10 n))

theorem stripped_signature (n : ℕ) : signature (stripped n) = signature n :=
  (shifted_signature (stripped n) (padicValNat 10 n)).symm.trans
    (congrArg signature (Nat.pow_padicValNat_mul_divMaxPow 10 n))

theorem candidate_of_signature (n : ℕ) : candidate (signature n) = stripped (a n) := by
  let ds := Nat.digits 10 n
  have hD := Nat.div_mul_cancel (denominator_dvd ds)
  change a n * (ds.map Nat.factorial).prod = ds.sum.factorial at hD
  rw [denominator_decomposition ds (fun _ hx => Nat.digits_lt_base (by decide) hx)] at hD
  change stripped (proxy ds.sum (total delta ds) (total threes ds) (total sevens ds)) = stripped (a n)
  generalize total delta ds = h at hD ⊢
  generalize total threes ds = v at hD ⊢
  generalize total sevens ds = x at hD ⊢
  generalize total fives ds = w at hD
  have he : ds.sum.factorial = (a n * 2^h * 10^w)*(3^v*7^x) := by rw [← hD]; ring
  rw [proxy,he,Nat.mul_div_cancel _ (by positivity)]
  have hp : 2^h*5^h = 10^h := by rw [← mul_pow]; rfl
  have hh : a n * 2^h * 10^w * 5^h = 10^(w+h) * a n := by rw [pow_add, ← hp]; ring
  rw [hh]
  exact Nat.divMaxPow_base_pow_mul (by decide) _ _

theorem self_consistent_fixed {z : Signature} (hc : signature (candidate z) = z) :
    a (a (candidate z)) = a (candidate z) := by
  have h := candidate_of_signature (candidate z)
  rw [hc] at h
  calc
    a (a (candidate z)) = a (stripped (a (candidate z))) := (stripped_a _).symm
    _ = a (candidate z) := congrArg a h.symm

theorem signature_reformulation :
    (type_of% @OMA.S_oeis_a384955.main) ↔
    ∀ z : Signature, signature (candidate z) = z → candidate z = 1 ∨ candidate z = 1512 := by
  constructor
  · intro h z hz
    have hs := candidate_of_signature (candidate z)
    rw [hz] at hs
    obtain hh | hh := (h _).mp (self_consistent_fixed hz)
    · exact Or.inl (hs.trans (by rw [hh]; decide +kernel))
    · exact Or.inr (hs.trans (by rw [hh]; decide +kernel))
  · intro h n
    constructor
    · intro hn
      have hs := candidate_of_signature n
      rw [hn] at hs
      have eq := h (signature n) (hs ▸ stripped_signature n)
      rw [hs] at eq
      have ha : a (stripped n) = n := (stripped_a n).trans hn
      rcases eq with hh | hh
      · rw [hh] at ha
        exact Or.inl ((by decide +kernel : a 1 = 1).symm.trans ha).symm
      · rw [hh] at ha
        exact Or.inr ((by decide +kernel : a 1512 = 1512).symm.trans ha).symm
    · rintro (rfl|rfl) <;> decide +kernel

end OMA.DecimalMultinomial
#print axioms OMA.DecimalMultinomial.signature_reformulation
