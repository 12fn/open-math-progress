import Uniform

namespace Cup.Large
open Multiset

/-- The exact interface between the choice of packets and the rest
of the level construction. W is the required donor weight. -/
def Converter (w W s cap : ℕ) : Prop :=
  ∀ {i : ℕ} {r a : Multiset ℕ},
    (∀ x ∈ a, 0 < x ∧ x ≤ W) →
    i*(15*2^(s-3)) + a.sum + r.sum = r.card*w →
    2*(r.card*w) ≤ 3*(i*(15*2^(s-3))) →
    (∀ x ∈ r, x ≤ cap) →
    ∃ p : Multiset ℕ, Groups s i (supply W p) ∧
      (∀ x ∈ p+a, x ≤ W) ∧ Packed w (p+a) r

structure Core (w L s : ℕ) : Prop where
  low : 2500 ≤ w
  start : 3 ≤ s
  fits : s < L
  room : 30*w*w ≤ mass L
  groups : 30*w*(15*2^(s-3)) ≤ mass L
  path : 3*L ≤ w/2
  leaf : Converter w (2*L) s (w/2+16)
  parent : Converter (w-1) (2*L-1) s 15

lemma Resources.core {w L s F} (res : Resources w L s F) : Core w L s := by
  obtain ⟨hw,_,hs,hh,hg,hd,hf,d0,d1⟩ := res
  refine ⟨by omega,d0.1,hs,hh,by nlinarith only [hg],by nlinarith,?_,?_⟩
  · intro i r a ha hm hb hr
    exact fill d0 (le_refl _) (by omega : 3*(F*(2*L)*(2*L)) ≤ 2*w)
      ha hm hb (fun x hx => by have := hr x hx;omega)
  · intro i r a ha hm hb hr
    exact fill d1 (Nat.sub_le _ _) hf ha hm hb (fun x hx => by have := hr x hx;omega)

end Cup.Large
