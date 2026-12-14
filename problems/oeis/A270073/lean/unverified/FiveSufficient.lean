import FiveChoice
namespace FourSquareRefinement.Boost

theorem fiveProduct {n H d : ℕ} {u v r s : ℤ} (hn : (n:ℤ)=u^2+6*v^2)
    (hu : u%2=1) (he : (r^2+5*s^2)*H=5*u^2+56*v^2)
    (hm : max (r^2) (5*s^2)*H ≤ 56*v^2) (hH : H%4=1)
    (hr : IsSquare (-5:ZMod H)) (hd : d ∣ H) (hs : d%4=3) : Good n := by
  obtain ⟨x,y,hxy,hx⟩ := fiveChoice hH hr hd hs s
  have ht : r%2+s%2=1 := by
    have he' := congrArg (fun t : ℤ => t%2) he
    have h₁ : (H:ℤ)%2=1 := by omega
    rw [Int.mul_emod,h₁] at he'
    have := paritySquare u
    have := paritySquare r
    have := paritySquare s
    omega
  have hy : x%2+y%2=1 := by
    have := paritySquare x
    have := paritySquare y
    omega
  rw [← hxy] at he hm
  apply fiveFactors hn he hm
  rw [Int.dvd_iff_emod_eq_zero,Int.sub_emod,Int.mul_emod r x,Int.mul_emod _ y,Int.mul_emod _ s]
  rcases (show s%2=0 ∨ s%2=1 by omega) with h|h <;>
    rw [show r%2=1-s%2 by omega,hx,show y%2=1-s%2 by omega,h] <;> decide

end FourSquareRefinement.Boost
#print axioms FourSquareRefinement.Boost.fiveProduct
