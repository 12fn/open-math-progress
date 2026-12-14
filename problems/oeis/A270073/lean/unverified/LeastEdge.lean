import Saving
namespace FourSquareRefinement.Sieve

variable {p : ℕ} [Fact p.Prime]

lemma minEdge {x y : ℕ} (h₂ : IsSquare (2:ZMod p))
    (hn : ¬IsSquare ((↑(x^2+y^2 : ℕ)) : ZMod p))
    (ih : ∀ u v : ℕ, u^2+v^2 < x^2+y^2 → IsSquare ((↑(u^2+v^2 : ℕ)) : ZMod p)) :
    ∃ a b : ℕ, edge p a b ∧ a^2+4*b^2=x^2+y^2 := by
  by_cases hy : 2 ∣ y
  · obtain ⟨b,rfl⟩ := hy
    exact ⟨x,b,edgeEven hn ih,by ring⟩
  by_cases hx : 2 ∣ x
  · obtain ⟨a,rfl⟩ := hx
    rw [add_comm ((2*a)^2)] at hn ih
    exact ⟨y,a,edgeEven hn ih,by ring⟩
  obtain ⟨u,v,he⟩ := halfPair (a:=x) (b:=y) (by omega) (by omega)
  obtain ⟨hx',hy'⟩ := noAxis hn
  have hp : 0<x^2+y^2 := by positivity
  have hs := ih u v (by omega)
  rw [he,Nat.cast_mul,Nat.cast_ofNat] at hn
  exact (hn (h₂.mul hs)).elim

lemma leastEdge {q : ℕ} (h₂ : IsSquare (2:ZMod p)) (hq : Eligible p q) :
    ∃ a b : ℕ, edge p a b ∧ a^2+4*b^2 ≤ q := by
  classical
  let P := fun z : ℕ => ¬IsSquare (z:ZMod p) ∧ ∃ x y : ℕ, z=x^2+y^2
  have hq' : P q := ⟨hq.2.2,Nat.eq_sq_add_sq_of_isSquare_mod_neg_one hq.2.1⟩
  have hex : ∃ z, P z := ⟨q,hq'⟩
  obtain ⟨hn,x,y,hxy⟩ := Nat.find_spec hex
  rw [hxy] at hn
  have ih (u v : ℕ) (h : u^2+v^2<x^2+y^2) : IsSquare ((↑(u^2+v^2 : ℕ)) : ZMod p) := by
    by_contra hf
    exact Nat.find_min hex (hxy.symm ▸ h) ⟨hf,u,v,rfl⟩
  obtain ⟨a,b,ha,hb⟩ := minEdge h₂ hn ih
  exact ⟨a,b,ha,by rw [hb,← hxy]; exact Nat.find_min' hex hq'⟩

end FourSquareRefinement.Sieve
