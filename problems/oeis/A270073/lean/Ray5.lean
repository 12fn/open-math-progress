import Center5
namespace FourSquareRefinement.SplitConic
open ModLift
variable {p : ℕ} [Fact p.Prime] {x y z w t : ℤ} {r s a h : ZMod p}

structure Ray (p : ℕ) [Fact p.Prime] where
  r : ZMod p
  s : ZMod p
  a : ZMod p
  h : ZMod p
  circle : r^2+s^2= -1
  sq : a^2=2*r*s

namespace Ray
variable (q : Ray p)

def Y := slope q.a (coef q.r q.s) q.h
def Z := q.r+q.s*q.Y
def W := q.s-q.r*q.Y
def T := height q.a (coef q.r q.s) q.h

def test (x y z w t : ℤ) (p : ℕ) := short p x y z w t ∧ 0≤x*y ∧ 2 ∣ t^2-x*y
def reaches (u : ZMod p) :=
  test u.valMinAbs (q.Y*u).valMinAbs (q.Z*u).valMinAbs (q.W*u).valMinAbs (q.T*u).valMinAbs p

lemma root (h₃ : p%4=3) (u : ZMod p) :
    (q.T*u)^2=binary q.r q.s u (q.Y*u) :=
  (root_iff h₃ q.circle q.sq _ _ _).mpr ⟨q.h,rfl,rfl⟩

lemma witness (h₃ : p%4=3) {u : ZMod p} (hu : u≠0) (ht : q.reaches u) : Good p := by
  obtain ⟨⟨hn,he⟩,hs,hp⟩ := ht
  refine good (r:=q.r) (s:=q.s) (by omega) ⟨q.circle,?_,?_,?_,?_,hs,hp⟩ hn he
  · simp [Z]; ring
  · simp [W]; ring
  · simpa using q.root h₃ u
  have hx : u.valMinAbs≠0 := by
    intro e
    have := congrArg (fun x : ℤ => (x:ZMod p)) e
    simp [hu] at this
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg _)
end Ray

end FourSquareRefinement.SplitConic
