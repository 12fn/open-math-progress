import Sector35
namespace FourSquareRefinement.Blade
variable {a b x y : ℤ} {d e D H : ℕ}

lemma parityPair {c i j : ℤ} (hc : c%2=1) (he : i^2+c*j^2=4*(d:ℤ)) :
    i%2=j%2 := by
  have hh : c*j^2%2=j%2 := by rw [Int.mul_emod,hc,one_mul,Int.emod_emod,Boost.paritySquare]
  have := Boost.paritySquare i
  omega

lemma pairSigns (hc : (D:ℤ)%2=1) (ha : a^2+D*b^2=4*(d:ℤ))
    (hx : x^2+D*y^2=4*(e:ℤ)) :
    ∃ M l : ℤ, 2*M=a*x+D*b*y ∧ 2*l=a*y-b*x ∧ M^2+D*l^2=4*(d:ℤ)*e := by
  have hab := parityPair hc ha
  have hxy := parityPair hc hx
  have hm : 2 ∣ a*x+D*b*y := by
    rw [Int.dvd_iff_emod_eq_zero,Int.add_emod,Int.mul_emod a,Int.mul_emod (D*b),
      Int.mul_emod (D:ℤ),hc,hab,hxy,one_mul,Int.emod_emod]
    omega
  have hl : 2 ∣ a*y-b*x := by
    rw [Int.dvd_iff_emod_eq_zero,Int.sub_emod,Int.mul_emod a,Int.mul_emod b,hab,hxy]
    omega
  obtain ⟨M,hM⟩ := hm
  obtain ⟨l,hL⟩ := hl
  refine ⟨M,l,hM.symm,hL.symm,?_⟩
  apply mul_left_cancel₀ (by decide : (4:ℤ)≠0)
  rw [show 4*(M^2+D*l^2)=(2*M)^2+D*(2*l)^2 by ring,← hM,← hL]
  linear_combination (x^2+D*y^2)*ha+4*(d:ℤ)*hx

lemma complementRep (hD : simpleD D) (hh : H%2=1) (hr : RNorm D H)
    (he : H=d*e) (ha : a^2+D*b^2=4*(d:ℤ)) : rep4 D e := by
  subst H
  have hd : d%2=1 ∧ e%2=1 := by
    rw [Nat.mul_mod] at hh
    rcases (show d%2=0 ∨ d%2=1 by omega) with h|h <;> rw [h] at hh <;> omega
  have h := (clearNorm hD hd.1).mpr ⟨a,b,ha⟩
  rw [Nat.cast_mul] at hr
  exact (clearNorm hD hd.2).mp ((h.cancel (by exact_mod_cast (by omega : d≠0))).mp hr)

end FourSquareRefinement.Blade
