import CliffThree5
namespace FourSquareRefinement.Collision
open Point
variable {u v w : Point} {p m k d b j c : ℤ}

namespace Link
variable {n : ℕ} (h : Link n m k c v u w)
include h

lemma shared (hp : n.Prime) (hc : ¬(n:ℤ) ∣ c)
    (hq : u.Q=0) (hb : 16*m*k<(n:ℤ)^2) :
    v.polar w=0 ∧ w.Q=0 := by
  have hj := (mul_eq_zero.mp (h.q_eq.symm.trans hq)).resolve_left h.pos.ne'
  unfold err at hj
  have hh : Prime (n:ℤ) := Nat.prime_iff_prime_int.mp hp
  have hd := (hh.dvd_mul.mp (show (n:ℤ) ∣ c*v.polar w from
    ⟨-w.Q,by linarith⟩)).resolve_left hc
  have he := (h.b_bound (by simpa [hq] using (square_le u).2)).trans_lt hb
  have hne : v.polar w=0 := by
    apply ModLift.identify hd <;> nlinarith [h.pos]
  rw [hne,mul_zero,zero_add] at hj
  exact ⟨hne,(mul_eq_zero.mp hj).resolve_left h.pos.ne'⟩

lemma det : v.delta w=m*k-gram m c v w^2 := by
  have he := h.disc
  rw [delta,h.vnorm]
  unfold gram at he ⊢
  linear_combination -he

theorem plane (hp : n.Prime) (hc : ¬(n:ℤ) ∣ c)
    (hq : u.Q=0) (hb : 16*m*k<(n:ℤ)^2) (hd : gram m c v w^2 < m*k) :
    ∃ f e, Clifford.NormPlane v w f e := by
  obtain ⟨h₁,h₂⟩ := h.shared hp hc hq hb
  exact Clifford.plane h.cone h₂ h₁ (by rw [h.det];linarith)

end Link

end FourSquareRefinement.Collision
