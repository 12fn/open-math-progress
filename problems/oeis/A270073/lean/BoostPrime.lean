import BoostNorm
namespace FourSquareRefinement.Boost

lemma primeBoost {n : ℕ} {a b u v M L : ℤ} (hn : (n:ℤ)=u^2+6*v^2)
    (ha : a^2-3*b^2=1) (hp : Prime (coef b)) (he : M^2+coef b*L^2=coef b*u^2+rem b v)
    (hm : M^2 ≤ rem b v) (h₂ : 2 ∣ M) : Good n := by
  have hh : coef b ∣ (M+8*a*b*v)*(-M+8*a*b*v) := by
    refine ⟨4*((a*0-3*b*v)^2+(a*v-b*0)^2)+L^2-u^2-12*v^2,?_⟩
    have ht := boostCost ha 0 v
    unfold coef rem at *
    linear_combination -he-ht
  have evenC (t : ℤ) (hd : coef b ∣ t+8*a*b*v) (he : 2 ∣ t) :
      2*coef b ∣ t+8*a*b*v := by
    obtain ⟨j,hj⟩ := hd
    obtain ⟨i,hi⟩ := he
    refine ⟨i+4*a*b*v-2*b^2*j,?_⟩
    unfold coef at *
    linear_combination -(4*b^2)*hj+(1+4*b^2)*hi
  rcases hp.dvd_or_dvd hh with h|h
  · exact ofBoost hn ha he hm (evenC _ h h₂)
  exact ofBoost (M:= -M) (L:=L) hn ha (by rwa [neg_sq]) (by rwa [neg_sq])
    (evenC _ h (dvd_neg.mpr h₂))

lemma five {n : ℕ} {u v M L : ℤ} (hn : (n:ℤ)=u^2+6*v^2)
    (he : M^2+5*L^2=5*u^2+56*v^2)
    (hm : M^2 ≤ 56*v^2) (h₂ : 2 ∣ M) : Good n :=
  primeBoost (a:=2) (b:=1) (L:=L) hn (by decide)
    (show Prime (5:ℤ) from Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 5)) he hm h₂

end FourSquareRefinement.Boost
