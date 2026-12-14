import SmallRoot5
namespace FourSquareRefinement.Collision
open Point
variable {u v w : Point} {p m k d b j c : ℤ}

namespace Link
variable {n : ℕ} [Fact n.Prime] (h : Link n m k c v u w)
include h

lemma square_neg_delta : IsSquare (-(v.delta w:ZMod n)) := by
  rw [h.det,← Int.cast_neg,neg_sub]
  refine ⟨((gram m c v w-m*c:ℤ):ZMod n),?_⟩
  rw [← sq,← Int.cast_pow,h.disc]
  push_cast; simp

lemma delta_nonsquare (h₃ : n%4=3) (hd : 0<v.delta w) (hl : v.delta w<n) :
    ¬IsSquare (v.delta w:ZMod n) := by
  have hn : (v.delta w:ZMod n)≠0 := by
    rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact fun he => (Int.le_of_dvd hd he).not_gt hl
  rintro ⟨a,ha⟩
  obtain ⟨b,hb⟩ := h.square_neg_delta
  apply SplitConic.no_minus h₃
  refine ⟨b/a,?_⟩
  rw [div_mul_div_comm,← ha,← hb,neg_div,div_self hn]

theorem rigid (hr : n%40=31 ∨ n%40=39) (hc : ¬(n:ℤ) ∣ c) (hq : u.Q=0)
    (hl : m*k≤10) : gram m c v w^2=m*k := by
  by_contra! hd
  have ht := lt_of_le_of_ne h.dot_le hd
  have h₀ : (30:ℤ)<n := by omega
  obtain ⟨f,e,he⟩ := h.plane Fact.out hc hq (by nlinarith) ht
  have hs : v.delta w≤10 := by rw [h.det]; nlinarith
  apply h.delta_nonsquare (by omega) (by rw [h.det];omega) (by omega)
  have hk : f.K≤10 := by
    rw [he.det] at hs
    have a : 1≤e^2 := by have := sq_pos_of_ne_zero he.nonzero; omega
    nlinarith [he.positive]
  rw [he.det,Int.cast_mul,Int.cast_pow]
  exact (Clifford.low_square hr he.positive hk).mul (IsSquare.sq _)

end Link

end FourSquareRefinement.Collision
