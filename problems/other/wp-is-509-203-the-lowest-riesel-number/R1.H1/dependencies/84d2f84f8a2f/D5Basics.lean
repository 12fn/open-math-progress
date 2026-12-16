import PowerStep5
namespace RieselBatch

def squaresThrough : ℕ → ℕ
  | 0 => 0
  | i+1 => squaresThrough i + (i+1)^2

theorem squaresThrough_le (i : ℕ) : squaresThrough i ≤ i^3 := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [squaresThrough]
    nlinarith [sq_nonneg i]

def SecondDigit (k T b i a u D : ℕ) : Prop :=
  k*u + i*b*a = T*D ∧ k*D ≡ squaresThrough i*b^3*a [MOD T]

theorem digit_start {k T U b a : ℕ} (h : T^2 ∣ U) :
    ∃ D, SecondDigit k T b 0 a U D := by
  obtain ⟨v,rfl⟩ := h
  refine ⟨k*T*v,by ring,?_⟩
  rw [squaresThrough, zero_mul, zero_mul, Nat.modEq_zero_iff_dvd]
  exact ⟨k^2*v,by ring⟩

end RieselBatch
#print axioms RieselBatch.squaresThrough_le
#print axioms RieselBatch.digit_start
