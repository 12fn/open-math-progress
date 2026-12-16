import GramForce5
namespace FourSquareRefinement.Collision
open Point
variable {u v w : Point} {p m k d b j c : ℤ}

variable {n : ℕ}

theorem disc_square (h : Link n m k c v u w) :
    ∃ D : ℤ, D^2 ≤ m*k ∧ IsSquare (((D^2-m*k:ℤ)):ZMod n) := by
  refine ⟨_,h.dot_le,((Link.gram m c v w-m*c:ℤ):ZMod n),?_⟩
  rw [← sq,← Int.cast_pow,h.disc]
  push_cast
  simp

theorem no_double (hp : n.Prime) (h₈ : n%8=7) (h : Link n m k c v u w) (he : m*k=2) :
    False := by
  have : Fact n.Prime := ⟨hp⟩
  obtain ⟨D,hD,hs⟩ := disc_square h
  rw [he] at hD hs
  have hl : -1≤D := by nlinarith
  have hu : D≤1 := by nlinarith
  have h1 := SplitConic.no_minus (p:=n) (by omega)
  have h2 : ¬IsSquare (-2:ZMod n) := by
    rw [ZMod.exists_sq_eq_neg_two_iff (by omega)]
    omega
  interval_cases D <;> norm_num at hs <;> first | exact h1 hs | exact h2 hs

lemma smaller {k m : ℕ} (hm : LeastMultiplier n m) (hk : 0<k) (hl : k < m)
    (h : Link n m k c v u w) (hs : u.t^2≤u.N) (hx : 0≤u.x*u.y)
    (hb : 36*m*k^2<n) : False := by
  have hh := h.force (by exact_mod_cast hm.positive) (by exact_mod_cast hk) hs (by exact_mod_cast hb)
  apply hl.not_ge
  apply hm.least k hk
  exact ofInt _ _ _ _ _ hx (by rw [Nat.cast_mul]; exact h.unorm.symm) (sub_eq_zero.mp hh.1)

end FourSquareRefinement.Collision
