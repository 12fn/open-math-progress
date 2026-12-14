import EndClass6
namespace FourSquareRefinement.Oriented
theorem unit_shape {n : ℕ} {a b c : ℤ} {u v : Point} (hs : Residual n)
    (hl : Loc n (a*c-b^2)) (ha : 0<a) (hb : 0≤b) (hr : 2*b≤a) (hc : a≤c) :
    best a b c u v=1 ↔ a=1 ∧ b=0 ∧ 1<c ∧ 0≤u.x*u.y := by
  have ht : a*c-b^2≠1 := by
    intro he
    obtain ⟨p,hp,hd,hm⟩ := hs.negOne
    have : Fact p.Prime := ⟨hp⟩
    rw [he] at hl
    have hx := hl p hp hd
    rw [Int.cast_one,ZMod.exists_sq_eq_neg_one_iff] at hx
    exact hx hm
  have hu : a=1 → b=0 → 1<c := by
    rintro rfl rfl
    simp at ht
    omega
  unfold best
  split_ifs <;> omega
end FourSquareRefinement.Oriented
