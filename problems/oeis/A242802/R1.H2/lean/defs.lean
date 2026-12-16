import Mathlib

namespace OMA.S_oeis_a242802
noncomputable def nthPrime (k : ℕ) : ℕ :=
  Nat.nth Nat.Prime (k - 1)

def InA242754 (k : ℕ) : Prop :=
  1 ≤ k ∧ ∃ q : ℕ, Nat.Prime q ∧ q < nthPrime k ∧ (k * q) % nthPrime k = 1

end OMA.S_oeis_a242802

namespace OMA.S_oeis_a242754
noncomputable def pr (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

def T (k : ℕ) : Prop :=
  0 < k ∧ ∃ p : ℕ, p.Prime ∧ p < pr k ∧ k * p ≡ 1 [MOD pr k]

end OMA.S_oeis_a242754

namespace OMA.S_oeis_a242755
def T (p : ℕ) : Prop :=
  p.Prime ∧ ∃ q : ℕ, q.Prime ∧ q < p ∧ Nat.primeCounting p * q ≡ 1 [MOD p]

end OMA.S_oeis_a242755

namespace OMA.R_oeis_a242802_R1
open OMA.S_oeis_a242802
def H2 : Prop := ∀ n : ℕ, 3000 < n → ∃ p : ℕ, Nat.Prime p ∧ p < n ∧ InA242754 (n - p)
end OMA.R_oeis_a242802_R1
