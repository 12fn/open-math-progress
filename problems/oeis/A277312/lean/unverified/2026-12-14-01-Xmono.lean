import Xvertices
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


def Canonical (k : ℕ) : Prop :=
  Squarefree k ∧ (gapPrime k).Prime ∧ k < gapPrime k ^ 2 ∧ LeastRow (gapPrime k) k

lemma canonical_unique {k l : ℕ} (hk : Canonical k) (hl : Canonical l)
    (he : gapPrime k = gapPrime l) : k = l := by
  rcases lt_trichotomy k l with h|h|h
  · exact False.elim (hl.2.2.2 _ h he)
  · exact h
  · exact False.elim (hk.2.2.2 _ h he.symm)

lemma step_totient {D m q : ℕ} (hq : q.Prime) (h : layerTest Canonical D (m*q)) :
    D*carmichael (m*q) = m.totient*(q-1) := by
  rw [← h.2,layer_identity,Nat.totient_mul (Nat.coprime_of_squarefree_mul h.1.1),
    Nat.totient_prime hq]

lemma step_monotone {D : ℕ} (hd : 2 ≤ D) :
    ByPrime (layerTest Canonical D) carmichael ∧
    ByPrime (layerTest Canonical D) gapPrime := by
  have aux (m a b : ℕ) (ha : a.Prime) (hb : b.Prime) (hab : a ≤ b)
      (h1 : layerTest Canonical D (m*a)) (h2 : layerTest Canonical D (m*b)) :
      carmichael (m*a) ≤ carmichael (m*b) ∧ gapPrime (m*a) ≤ gapPrime (m*b) := by
    have hd0 : 0 < D := by omega
    constructor
    · apply Nat.le_of_mul_le_mul_left _ hd0
      rw [step_totient ha h1,step_totient hb h2]
      exact Nat.mul_le_mul_left _ (by omega)
    · have h3 : m*a + carmichael (m*b) ≤ m*b + carmichael (m*a) := by
        apply Nat.le_of_mul_le_mul_left _ hd0
        rw [mul_add,mul_add,step_totient ha h1,step_totient hb h2]
        have h4 := (Nat.totient_le m).trans (Nat.le_mul_of_pos_left m hd0)
        linarith only [Nat.mul_le_mul h4 (show b-a ≤ b-a from le_rfl),
          congrArg (m.totient * ·) (Nat.sub_add_cancel ha.one_lt.le),
          congrArg (m.totient * ·) (Nat.sub_add_cancel hb.one_lt.le),
          congrArg (m.totient * ·) (Nat.sub_add_cancel hab),
          congrArg ((D*m) * ·) (Nat.sub_add_cancel hab)]
      unfold gapPrime
      omega
  exact ⟨fun m a b ha hb hc h1 h2 => (aux m a b ha hb hc h1 h2).1,
    fun m a b ha hb hc h1 h2 => (aux m a b ha hb hc h1 h2).2⟩
#print axioms step_monotone
end OMA.A277312
