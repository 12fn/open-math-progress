import PrimeD3
namespace FourSquareRefinement
open Blade
variable {n H g N d e : ℕ} {r s a b : ℤ}

theorem Core.ofBalance (hn : (n:ℤ)=r^2+6*s^2) (ho : H%2=1)
    (hh : (H:ℤ)=Core.aux r s) (hr : Core.Two H)
    (he : H=d*e) (ha : a^2+11*b^2=4*(d:ℤ))
    (hf : fits 11 H (Core.offset r s) 1 (max (a^2) (11*b^2)*e)) : Good n := by
  have hD : simpleD 11 := by unfold simpleD; decide
  have h : RNorm (11:ℕ) H := by
    apply (clearNorm hD ho).mpr
    simpa [rep4,Core.Eleven] using (Core.switch (U:=2*r+s) (s:=s) ho hh).mpr hr
  obtain ⟨M,l,hu,hm,hv⟩ := smallMean (a:=a) (b:=b) (j:=1) (F:=Core.offset r s)
    hD ho h he (by simpa using ha) (by simpa using hf)
  rw [hh] at hu
  exact Core.ofBoth (M:=M) (l:=l) hn (by simpa using hu) (by simpa [add_comm,mul_pow,show (11:ℤ)^2=121 by decide] using hm)
    (by simpa [add_comm,mul_pow,show (11:ℤ)^2=121 by decide] using hv)

theorem Aux67.ofBalance (hn : (n:ℤ)=r^2+6*s^2) (ho : H%2=1)
    (hh : (H:ℤ)=Aux67.aux r s) (hs : H=g^2*N) (hN : Squarefree N) (hr : IsSquare (-67:ZMod N))
    (he : H=d*e) (ha : a^2+67*b^2=4*(d:ℤ))
    (hf : fits 67 H (Aux67.shift r s) (-3) (max (a^2) (67*b^2)*e)) : Good n := by
  have hD : simpleD 67 := by unfold simpleD; decide
  have h := (primeRoot hD (by decide) ho hs hN).mpr (by simpa using hr)
  obtain ⟨M,l,hu,hm,hv⟩ := smallMean (a:=a) (b:=b) (j:=-3) (F:=Aux67.shift r s)
    hD ho h he (by simpa using ha) (by simpa using hf)
  rw [hh] at hu
  exact Aux67.both (M:=M) (l:=l) hn (by simpa using hu) (by simpa using hm) (by simpa using hv)

end FourSquareRefinement
#print axioms FourSquareRefinement.Aux67.ofBalance
