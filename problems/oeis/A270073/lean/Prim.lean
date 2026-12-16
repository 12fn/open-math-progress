import Ready
namespace FourSquareRefinement.Frame

lemma evenPrim {a b : ℤ} (h : 4 ∣ a^2+6*b^2 ∨ 4 ∣ 6*b^2-a^2) :
    ∃ x y : ℤ, a=2*x ∧ b=2*y := by
  have hz : ∀ i j : ZMod 4, i^2+6*j^2=0 ∨ 6*j^2-i^2=0 → 2*i=0 ∧ 2*j=0 := by decide
  have h₀ : (a:ZMod 4)^2+6*(b:ZMod 4)^2=0 ∨ 6*(b:ZMod 4)^2-(a:ZMod 4)^2=0 := by
    rcases h with ⟨k,hk⟩|⟨k,hk⟩
    · left
      have hh := congrArg (fun z : ℤ => (z:ZMod 4)) hk
      push_cast at hh
      exact hh.trans (by rw [show (4:ZMod 4)=0 by decide,zero_mul])
    · right
      have hh := congrArg (fun z : ℤ => (z:ZMod 4)) hk
      push_cast at hh
      exact hh.trans (by rw [show (4:ZMod 4)=0 by decide,zero_mul])
  obtain ⟨ha,hb⟩ := hz _ _ h₀
  have he (z : ℤ) (hh : 2*(z:ZMod 4)=0) : 2 ∣ z := by
    have hd : 4 ∣ 2*z := (ZMod.intCast_zmod_eq_zero_iff_dvd (2*z) 4).mp (by push_cast; exact hh)
    omega
  obtain ⟨x,hx⟩ := he a ha
  obtain ⟨y,hy⟩ := he b hb
  exact ⟨x,y,hx,hy⟩

lemma primaryCoprime {n : ℕ} (hsf : Squarefree n) (hc : n.Coprime 6)
    {r s : ℤ} (h : (n:ℤ)=r^2+6*s^2 ∨ (n:ℤ)=6*s^2-r^2) : IsCoprime r (6*s) := by
  apply IsCoprime.mul_right
  · rw [Int.isCoprime_iff_nat_coprime]
    apply Nat.coprime_of_dvd
    intro q hq hr hd
    have h₁ := Int.natCast_dvd.mpr hr
    have h₂ : (q:ℤ) ∣ 6 := Int.natCast_dvd.mpr hd
    have hn : q ∣ n := by
      apply Int.natCast_dvd_natCast.mp
      rcases h with h|h <;> rw [h]
      · exact dvd_add (dvd_pow h₁ (by decide)) (dvd_mul_of_dvd_left h₂ _)
      · exact dvd_sub (dvd_mul_of_dvd_left h₂ _) (dvd_pow h₁ (by decide))
    exact hq.coprime_iff_not_dvd.mp (hc.coprime_dvd_left hn) hd
  · rw [Int.isCoprime_iff_nat_coprime]
    apply Nat.coprime_of_dvd
    intro q hq hr hd
    have h₁ := pow_dvd_pow_of_dvd (Int.natCast_dvd.mpr hr) 2
    have h₂ := pow_dvd_pow_of_dvd (Int.natCast_dvd.mpr hd) 2
    apply hq.not_isUnit
    apply hsf
    apply Int.natCast_dvd_natCast.mp
    rw [Nat.cast_mul,← sq]
    rcases h with h|h <;> rw [h]
    · exact dvd_add h₁ (dvd_mul_of_dvd_right h₂ _)
    · exact dvd_sub (dvd_mul_of_dvd_right h₂ _) h₁


lemma signedPrime {n : ℕ} (hp : n.Prime) {r s a b e : ℤ}
    (he : e^2=1) (h : (n:ℤ) = 6*s^2+e*r^2) (h' : (n:ℤ) = 6*b^2+e*a^2) :
    ∃ u : ℤ, (u=r ∨ u = -r) ∧ (n:ℤ) ∣ b*u-a*s := by
  have hd : (n:ℤ) ∣ (b*r-a*s)*(b*r+a*s) := by
    refine ⟨(b^2-s^2)*e,?_⟩
    linear_combination -e*b^2*h + e*s^2*h' - (b^2*r^2-a^2*s^2)*he
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hd with h₁|h₂
  · exact ⟨r,.inl rfl,h₁⟩
  · exact ⟨-r,.inr rfl, by simpa only [show b*(-r)-a*s=-(b*r+a*s) by ring,dvd_neg] using h₂⟩


lemma primeUnit {n : ℕ} (hp : n.Prime) {r s a b e : ℤ}
    (he : e^2=1) (h : (n:ℤ) = 6*s^2+e*r^2) (h' : (n:ℤ) = 6*b^2+e*a^2) :
    ∃ u g j : ℤ, (u=r ∨ u = -r) ∧ g^2+6*e*j^2=1 ∧ a=g*u-6*j*s ∧ b=g*s+e*j*u := by
  obtain ⟨u,hu,j,hj⟩ := signedPrime hp he h h'
  have hn : (n:ℤ) = 6*s^2+e*u^2 := by rcases hu with h₁|h₁ <;> simpa [h₁] using h
  have iden : (e*a*u+6*b*s)^2+6*e*(b*u-a*s)^2=(n:ℤ)^2 := by
    rw [show (n:ℤ)^2 = (6*s^2+e*u^2)*(6*b^2+e*a^2) from by rw [← hn,← h',sq]]
    ring
  rw [hj] at iden
  have hd : (n:ℤ) ∣ (e*a*u+6*b*s)^2 :=
    ⟨(n:ℤ)*(1-6*e*j^2),by linear_combination iden⟩
  obtain ⟨g,hg⟩ := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hd
  have hnz : (n:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  refine ⟨u,g,j,hu,?_,?_,?_⟩
  · apply mul_left_cancel₀ (pow_ne_zero 2 hnz)
    rw [hg] at iden
    linear_combination iden
  · apply mul_left_cancel₀ hnz
    linear_combination a*hn + u*hg - 6*s*hj
  · apply mul_left_cancel₀ hnz
    linear_combination b*hn + s*hg + e*u*hj

end FourSquareRefinement.Frame
