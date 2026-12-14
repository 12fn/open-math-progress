import QSample4
namespace FourSquareRefinement.QuarticEdge
variable {p q l n m : ℕ} {x y a b c d Q L B J f g h : ℤ}

lemma select (hq : q.Prime) (h₇ : q%8=7)
    (s : Data q (len x y) (len a b) (dot x y a b))
    (hd : (x*b-y*a)^2=(q:ℤ)^2)
    (h₁ : (q:ℤ) ∣ form x y) (h₂ : (q:ℤ) ∣ form a b)
    (h₃ : (q:ℤ) ∣ form (x-a) (y-b)) : available q := by
  have hn : near q x y := ⟨b,-a,by rw [← hd];ring⟩
  have hn' : near q a b := ⟨-y,x,by rw [← hd];ring⟩
  have hu := s.upper
  have hv := f_le x y
  have hz := sq_pos_of_pos s.pos
  rcases lt_or_ge (form x y) ((q:ℤ)^2) with hl|hl
  · exact short hq.pos hn h₁ hl
  by_cases hx : 2 ∣ x
  · exact half hq h₇ hn h₁ hx (by linarith)
  by_cases hy : 2 ∣ y
  case neg => exact both hq.pos hn h₁ hx hy (by linarith)
  have hb : ¬(2:ℤ) ∣ b := by
    intro hb
    have hh : 2 ∣ x*b-y*a := dvd_sub (dvd_mul_of_dvd_right hb _) (dvd_mul_of_dvd_left hy _)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hd with he|he <;> omega
  have hB := s.upperB (by nlinarith [s.low])
  by_cases ha : 2 ∣ a
  case neg => exact both hq.pos hn' h₂ ha hb (by nlinarith [s.order,s.low,f_le a b,s.pos])
  rcases lt_or_ge (form a b) (4*(q:ℤ)^2) with hh|hh
  · exact half hq h₇ hn' h₂ ha hh
  have hQ : ((q:ℤ):ZMod 8)=7 := by
    rw [Int.cast_natCast,← ZMod.natCast_mod q 8,h₇]
    rfl
  exact both hq.pos ⟨b,-a,by rw [← hd];ring⟩ h₃ (by omega) (by omega)
    (difference s hQ hd hl hh)

lemma vanishes {r : ZMod q} (hr : r^4+2*r^2+4=0) (he : (x:ZMod q)=r*y) :
    (q:ℤ) ∣ form x y := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,form]
  push_cast
  rw [he]
  linear_combination (y:ZMod q)^4*hr


end FourSquareRefinement.QuarticEdge
