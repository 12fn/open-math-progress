import QDivisor4
namespace FourSquareRefinement.QuarticEdge
variable {p q l n m : ℕ} {x y a b c d Q L B J f g h : ℤ}

lemma divisor (hq : q.Prime) (h₇ : q%8=7) (s : Sample q x y)
    (hl : l.Prime) (ht : l≠2) (hd : (l:ℤ) ∣ form x y) :
    (l%8=1 ∨ l%8=7) ∧ IsSquare (-3:ZMod l) := by
  have : Fact l.Prime := ⟨hl⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,form] at hd
  push_cast at hd
  have hy : (y:ZMod l)≠0 := by
    intro h
    have hx : (x:ZMod l)=0 := by simpa [h] using hd
    exact common hq h₇ s hl ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hx)
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  obtain ⟨h₃,h₂⟩ := roots (Circle.two_ne hl ht) hy hd
  exact ⟨(ZMod.exists_sq_eq_two_iff ht).mp h₂,h₃⟩

lemma tiny (h₇ : q%8=7) (s : Sample q x y) (hl : l%8=7)
    (he : form x y=(q:ℤ)*(l*n:ℕ)) : l<q := by
  have hq : 0<(q:ℤ) := by omega
  have h₀ := s.pos
  have hu := s.lim
  rw [he,Nat.cast_mul] at h₀ hu
  have hp : 0<n := by by_contra! h; have : n=0 := (by omega); simp [this] at h₀
  by_contra! hh
  have h₁ : (q:ℤ)^2≤form x y := by
    rw [he,sq]
    apply mul_le_mul_of_nonneg_left _ hq.le
    exact_mod_cast hh.trans (Nat.le_mul_of_pos_right _ hp)
  have h₂ : n<7 := by
    by_contra! h
    have he' := Nat.mul_le_mul hh h
    have hu' : q*(l*n)<7*q^2 := by exact_mod_cast (show (q:ℤ)*(l*n:ℤ)<7*(q:ℤ)^2 from hu)
    nlinarith [Nat.mul_le_mul_left q he']
  have hc := s.alt.resolve_left (not_lt.mpr h₁)
  rw [he] at hc
  push_cast at hc
  have hq' : (q:ZMod 8)=7 := by rw [← ZMod.natCast_mod q 8,h₇]; rfl
  have hl' : (l:ZMod 8)=7 := by rw [← ZMod.natCast_mod l 8,hl]; rfl
  rw [hq',hl'] at hc
  interval_cases n <;> revert hc <;> decide


end FourSquareRefinement.QuarticEdge
