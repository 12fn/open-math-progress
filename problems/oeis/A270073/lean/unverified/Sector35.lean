import Orient35
namespace FourSquareRefinement.Aux35
variable {n H : ℕ} {r s M l : ℤ}

lemma autoSign (hb : 0 ≤ r*(5*r-6*s)) (he : M^2+35*l^2=4*aux r s) :
    (35*l)^2 ≤ (84*s-8*r-M)^2 := by
  unfold aux at he
  nlinarith only [he,hb,sq_nonneg (84*s-8*r-36*M)]

lemma build (hn : (n:ℤ)=6*s^2-r^2) (he : M^2+35*l^2=4*aux r s)
    (hd : 35 ∣ M-offset r s) (hs : (35*l)^2 ≤ (84*s-8*r-M)^2) : Good n := by
  obtain ⟨k,hk⟩ := hd
  unfold offset at hk
  have hm : M= -8*r+14*s+35*k := by omega
  rw [hm] at he hs
  unfold aux at he
  apply Frame.ofReadyMinus (p:=⟨2*(2*s-k),2*s-r+4*k+(-k),2*s-r+4*k-(-k),2*(s-r+k)⟩)
  · simp only [Frame.F]
    linear_combination -4*hn
  refine ⟨2*s-k,s-r+k,2*s-r+4*k,-k,l,rfl,rfl,rfl,rfl,?_,?_⟩
  · simp only [Frame.C]
    linarith
  change l^2 ≤ (2*s-k)^2
  linarith

theorem ofSeven (hs : Squarefree n) (hn : (n:ℤ)=6*s^2-r^2) (hu : 0<7*s+r)
    (hb : 0 ≤ r*(5*r-6*s)) (hr : IsSquare (r:ZMod 7)) (ho : H%2=1)
    (hh : (H:ℤ)=aux r s) (h : ∃ x y : ℤ, x^2+7*y^2=H) : Good n := by
  obtain ⟨M,l,he,hd⟩ := (criterion hs hn hu ho hh).mpr ⟨hr,h⟩
  exact build hn he hd (autoSign hb he)

end FourSquareRefinement.Aux35
#print axioms FourSquareRefinement.Aux35.ofSeven
