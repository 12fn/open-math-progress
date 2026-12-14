import Flavor6
namespace FourSquareRefinement.Primary
variable {n : ℕ}

def Positive (n : ℕ) := ∃ a b : ℤ, (n:ℤ)=a^2+6*b^2
def Negative (n : ℕ) := ∃ a b : ℤ, 0 ≤ a ∧ 0 < b ∧ a ≤ 2*b ∧ (n:ℤ)=6*b^2-a^2

lemma positive (hn : 0<n) (hr : IsSquare (-6:ZMod n)) (ha : plus n ∨ n%8=7) :
    Positive n := by
  refine (posChoice hn hr).resolve_right ?_
  rintro ⟨x,y,he⟩
  exact ha.elim (notPlus he).1 (notPlus he).2

lemma negative (hn : 0<n) (hr : IsSquare (6:ZMod n)) (ha : minus n ∨ n%8=7) :
    Negative n := by
  refine (negChoice hn hr).resolve_right ?_
  rintro ⟨x,y,he⟩
  exact ha.elim (notMinus he).1 (notMinus he).2

theorem posIff (hs : Squarefree n) : Positive n ↔ IsSquare (-6:ZMod n) ∧ plus n := by
  constructor
  · rintro ⟨x,y,he⟩
    have hr := Core.roots (a:=x) (b:=y) (d:=6) hs (by decide : (1:ℤ)≠0) (by simpa using he.symm)
    exact ⟨by simpa using hr,plusResidue hs he⟩
  exact fun ⟨hr,ha⟩ => positive (Nat.pos_of_ne_zero hs.ne_zero) hr (.inl ha)

theorem negIff (hs : Squarefree n) : Negative n ↔ IsSquare (6:ZMod n) ∧ minus n := by
  constructor
  · rintro ⟨x,y,_,_,_,he⟩
    refine ⟨?_,minusResidue hs he⟩
    suffices h : IsSquare ((6:ℤ):ZMod n) by simpa using h
    apply localRoots hs
    intro p hp hd
    let : Fact p.Prime := ⟨hp⟩
    have ht := congrArg (fun z : ℤ => (z:ZMod p)) he
    push_cast at ht ⊢
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr hd] at ht
    have hy : (y:ZMod p) ≠ 0 := by
      intro h
      have hx : (x:ZMod p)=0 := sq_eq_zero_iff.mp (by simpa [h] using ht.symm)
      exact Triple.notBoth hs he hp hx h
    exact ⟨(x:ZMod p)/y,by rw [← sq,div_pow,eq_div_iff (pow_ne_zero _ hy)]; linear_combination -ht⟩
  exact fun ⟨hr,ha⟩ => negative (Nat.pos_of_ne_zero hs.ne_zero) hr (.inl ha)

theorem inertPair (hs : Squarefree n) (h₈ : n%8=7) (hp : ¬Positive n) (hm : ¬Negative n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ∣ n ∧ q ∣ n ∧
      ¬IsSquare (-6:ZMod p) ∧ ¬IsSquare (6:ZMod q) := by
  have hn := Nat.pos_of_ne_zero hs.ne_zero
  obtain ⟨p,hp',hd,hi⟩ := primeObstruction hs (-6) (fun h => hp (positive hn (by simpa using h) (.inr h₈)))
  obtain ⟨q,hq',he,hj⟩ := primeObstruction hs 6 (fun h => hm (negative hn (by simpa using h) (.inr h₈)))
  exact ⟨p,q,hp',hq',hd,he,by simpa using hi,by simpa using hj⟩

end FourSquareRefinement.Primary
#print axioms FourSquareRefinement.Primary.posIff
#print axioms FourSquareRefinement.Primary.negIff
