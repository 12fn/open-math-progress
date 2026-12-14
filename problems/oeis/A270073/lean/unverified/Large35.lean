import Mean3
namespace FourSquareRefinement.Aux35
open Blade
variable {n H d e : ℕ} {r s M l a b : ℤ}

lemma largeSector (he : M^2+35*l^2=4*aux r s) (hl : 11*aux r s ≤ 10*M^2) :
    (35*l)^2 ≤ (84*s-8*r-M)^2 := by
  unfold aux at *
  nlinarith only [he,hl,sq_nonneg (84*s-8*r-11*M),sq_nonneg (11*r-7*s),
    sq_nonneg l,sq_nonneg M]

lemma large (hs : Squarefree n) (hn : (n:ℤ)=6*s^2-r^2) (hu : 0<7*s+r)
    (hr : IsSquare (r:ZMod 7)) (he : M^2+35*l^2=4*aux r s)
    (hl : 11*aux r s ≤ 10*M^2) : Good n := by
  rcases orientFive he with h|h
  · exact build hn he ((orientation hs hn hu he h).mpr hr) (largeSector he hl)
  have he' : (-M)^2+35*l^2=4*aux r s := by rwa [neg_sq]
  exact build hn he' ((orientation hs hn hu he' h).mpr hr) (largeSector he' (by rwa [neg_sq]))

theorem ofFactor (hs : Squarefree n) (hn : (n:ℤ)=6*s^2-r^2) (hu : 0<7*s+r)
    (hr : IsSquare (r:ZMod 7)) (ho : H%2=1)
    (hh : (H:ℤ)=aux r s) (h : ∃ x y : ℤ, x^2+7*y^2=H)
    (he : H=d*e) (ha : a^2+35*b^2=4*(d:ℤ)) (hb : 11*d ≤ 10*min (a^2) (35*b^2)) :
    Good n := by
  have hD : simpleD 35 := by unfold simpleD; decide
  have hnorm : RNorm (35:ℕ) H := by
    apply (clearNorm hD ho).mpr
    obtain ⟨M,l,hm⟩ := (switch ho hh).mp h
    exact ⟨M,l,by simpa [hh] using hm⟩
  obtain ⟨M,l,hm,hl⟩ := (bothBounds (a:=a) (b:=b) hD ho hnorm he (by simpa using ha)).2
  norm_num at hm hl
  apply large hs hn hu hr (M:=M) (l:=l)
  · rwa [← hh]
  rw [← hh,he,Nat.cast_mul]
  nlinarith [mul_le_mul_of_nonneg_right hb (show (0:ℤ)≤e by omega)]

theorem of29 (hs : Squarefree n) (hn : (n:ℤ)=6*s^2-r^2) (hu : 0<7*s+r)
    (hr : IsSquare (r:ZMod 7)) (ho : H%2=1)
    (hh : (H:ℤ)=aux r s) (h : ∃ x y : ℤ, x^2+7*y^2=H) (hd : 29 ∣ H) : Good n := by
  obtain ⟨e,he⟩ := hd
  exact ofFactor (a:=9) (b:=1) hs hn hu hr ho hh h he (by decide) (by decide)

end FourSquareRefinement.Aux35
