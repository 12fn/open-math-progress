import PQBase
open Finset OMA.S_oeis_a268298
namespace A268298

def pqSafe (p q : ℕ) : Bool :=
  pqLucas p q 31 % 31 != 0 || pqLucas p q 29 % 29 != 0 || pqLucas p q 23 % 23 != 0

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
lemma pq_small_check : ∀ j : Fin 48, 5 ≤ j.val → j.val.Prime →
    ∀ i : Fin 288, j.val < i.val → j.val^2 < 8*i.val →
    (i.val ≤ 6*j.val ∨ (j.val=5 ∧ i.val < 200)) → i.val.Prime → pqSafe i.val j.val=true := by
  decide +kernel

lemma pq_first {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq5 : 5 ≤ q) (hqp : q<p)
    (he : a (p*q^2)=1) (hl : q^2 < 8*p) (hu : p < 8*q^2) :
    6*q<p ∧ 7 ≤ q ∧ ¬(q=47 ∧ p=643) := by
  have hn : pqSafe p q ≠ true := by
    have hx {l : ℕ} (hl : l.Prime) := pq_lucas hp hq hq5 hqp he hl
    have h1 := hx (by decide : Nat.Prime 31)
    have h2 := hx (by decide : Nat.Prime 29)
    have h3 := hx (by decide : Nat.Prime 23)
    push_cast at h1 h2 h3
    rw [pqSafe,h1,h2,h3]
    decide
  have hh : ¬(q=47 ∧ p=643) := by rintro ⟨rfl,rfl⟩;exact hn (by decide +kernel)
  have h' : 6*q<p := by
    by_contra! h
    have hq48 : q<48 := by nlinarith
    exact hn (pq_small_check ⟨q,hq48⟩ hq5 hq ⟨p,by omega⟩ hqp hl (.inl h) hp)
  refine ⟨h',?_,hh⟩
  by_contra! h
  have := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
  have h5 : q=5 := by omega
  subst q
  exact hn (pq_small_check ⟨5,by decide⟩ hq5 hq ⟨p,by omega⟩ hqp hl (.inr ⟨rfl,by dsimp;omega⟩) hp)
