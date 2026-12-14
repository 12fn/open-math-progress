import Restrict3
namespace FourSquareRefinement.Triple
variable {n H : ℕ} {r s : ℤ}

lemma auxBounds (hr : 0 ≤ r) (_hs : 0 < s) (hb : r ≤ 2*s) (hn : (n:ℤ)=6*s^2-r^2) :
    s^2 ≤ aux r s ∧ aux r s ≤ (n:ℤ) := by
  unfold aux
  constructor
  · nlinarith
  nlinarith [sq_nonneg (2*r-3*s)]

theorem obstruction (hsf : Squarefree n) (hn : (n:ℤ)=6*s^2-r^2) (h₈ : n%8=7)
    (he : (H:ℤ)=aux r s) (hf : ¬Good n) :
    ∃ q : ℕ, q.Prime ∧ (q=3 ∨ q%12=11) ∧ q ∣ H ∧ q^2 ≤ H ∧
      ¬ Even (padicValNat q H) ∧ (q=3 ↔ (3:ℤ) ∣ s) := by
  have h := auxMod hn h₈ he
  have hns : ¬ ∃ x y : ℕ, H=x^2+y^2 := by
    rintro ⟨x,y,h⟩
    apply hf
    apply ofTwo (x:=x) (y:=y) hn
    rw [← he,h]
    push_cast
    rfl
  obtain ⟨q,hq,hr,hd,hb,hv⟩ := smallInert (by omega) hns
  have hq' := modTwelve hq hr (rootThree hsf hn hq hr he hd)
  have h3 : q=3 → (3:ℤ) ∣ s := by
    rintro rfl
    have : (3:ℤ) ∣ s^2 := by
      unfold aux at he
      omega
    exact (Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 3)).dvd_of_dvd_pow this
  by_cases hs : (3:ℤ) ∣ s
  · have hk : ¬ (3:ℤ) ∣ r := fun hh => notBoth hsf hn (by decide : Nat.Prime 3)
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hh)
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hs)
    have hval : H%9=6 := by
      have hh : (r-s)^2%3=1 := by
        rw [sq,Int.mul_emod]
        rcases (show (r-s)%3=1 ∨ (r-s)%3=2 by omega) with h|h <;> rw [h] <;> decide
      have hv : (9:ℤ) ∣ s^2 := by simpa using pow_dvd_pow_of_dvd hs 2
      unfold aux at he
      omega
    have hh : 3 ∣ H := by omega
    have h9 : ¬ 3 ∣ H/3 := by omega
    have hb' : 9 ≤ H := by
      have : 3 ≤ q := by omega
      nlinarith
    refine ⟨3,by decide,.inl rfl,hh,by omega,?_,by simp [hs]⟩
    have he' : padicValNat 3 H = 1 := by
      have : Fact (Nat.Prime 3) := ⟨by decide⟩
      calc
        _ = padicValNat 3 (3*(H/3)) := by rw [Nat.mul_div_cancel' hh]
        _ = 1 := by rw [padicValNat.mul (by decide) (by omega),padicValNat.eq_zero_of_not_dvd h9]
                    simp
    rw [he']; decide
  exact ⟨q,hq,hq',hd,hb,hv,h3,fun h => (hs h).elim⟩

end FourSquareRefinement.Triple
#print axioms FourSquareRefinement.Triple.obstruction
