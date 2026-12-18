/-
Lemma 6.1 of proof.md (rounding).  The proof is in `RoundingProof.lean` (Tutte gadget + Birkhoff's theorem).
-/
import Cup.RoundingProof

namespace Cup

/-- Lemma 6.1.  `Γ` is a finite multigraph with node set `P` and edge set `E`; the edge `e` has ends `s e` and
`t e` (a loop if they coincide), so the incidence matrix has entries `[s e = a] + [t e = a]`.  If `Y` is a vector
of even non-negative integers and `x0 ≥ 0` is rational with `A x0 = Y`, then there is a non-negative integer
vector `x` with `A x = Y` and `|x e - x0 e| ≤ 2` for all `e`. -/
theorem rounding {P E : Type} [Fintype P] [Fintype E] [DecidableEq P] [DecidableEq E]
    (s t : E → P) (Y : P → ℕ) (hY : ∀ a, Even (Y a)) (x0 : E → ℚ) (hx0 : ∀ e, 0 ≤ x0 e)
    (hA : ∀ a, ∑ e, (((if s e = a then 1 else 0) + (if t e = a then 1 else 0) : ℕ) : ℚ) * x0 e = Y a) :
    ∃ x : E → ℕ, (∀ a, ∑ e, ((if s e = a then 1 else 0) + (if t e = a then 1 else 0)) * x e = Y a) ∧
      ∀ e, |(x e : ℚ) - x0 e| ≤ 2 :=
  rounding_proof s t Y hY x0 hx0 hA

end Cup

#print axioms Cup.rounding
