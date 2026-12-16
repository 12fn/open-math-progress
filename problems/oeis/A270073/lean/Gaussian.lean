import NormFactor
namespace FourSquareRefinement.Sieve

lemma factorExists (q : ℕ) :
    ∃ z : ℤ × ℤ, IsSquare (-1:ZMod q) → (q:ℤ)=z.1^2+z.2^2 := by
  by_cases h : IsSquare (-1:ZMod q)
  · obtain ⟨u,v,hu⟩ := Nat.eq_sq_add_sq_of_isSquare_mod_neg_one h
    refine ⟨(u,v),fun _ => ?_⟩
    simp only [hu,Nat.cast_add,Nat.cast_pow]
  exact ⟨(0,0),fun hn => (h hn).elim⟩

noncomputable def generator (q : ℕ) := Classical.choose (factorExists q)

lemma generator_eq {q : ℕ} (h : IsSquare (-1:ZMod q)) :
    (q:ℤ)=(generator q).1^2+(generator q).2^2 :=
  Classical.choose_spec (factorExists q) h

lemma realUnit {q : ℕ} (hq : q.Prime) {u w : ℤ} (he : (q:ℤ)=u^2+w^2) : ¬ (q:ℤ) ∣ u := by
  intro h
  have hp := Nat.prime_iff_prime_int.mp hq
  have hd : (q:ℤ) ∣ w := by
    apply hp.dvd_of_dvd_pow (n:=2)
    rw [show w^2=(q:ℤ)-u^2 by linarith]
    exact dvd_sub (dvd_refl _) (dvd_pow h (by decide))
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := hd
  have hh : (q:ℤ) ∣ 1 := by
    refine ⟨a^2+b^2,?_⟩
    apply mul_left_cancel₀ hp.ne_zero
    rw [ha,hb] at he
    linear_combination he
  exact hp.not_isUnit (isUnit_of_dvd_one hh)

lemma divide {q : ℕ} (hq : q.Prime) {u w x y : ℤ} (he : (q:ℤ)=u^2+w^2)
    (h : (q:ℤ) ∣ x*u+y*w) :
    ∃ c e : ℤ, x=u*c-w*e ∧ y=w*c+u*e ∧ x^2+y^2=q*(c^2+e^2) := by
  have hp := Nat.prime_iff_prime_int.mp hq
  obtain ⟨c,hc⟩ := h
  have h₁ : (q:ℤ) ∣ y*u-x*w := by
    apply (hp.dvd_or_dvd (b:=y*u-x*w) (a:=u) ?_).resolve_left (realUnit hq he)
    exact ⟨y-w*c,by linear_combination -y*he-w*hc⟩
  obtain ⟨e,hh⟩ := h₁
  have hx : x=u*c-w*e := by
    apply mul_left_cancel₀ hp.ne_zero
    linear_combination x*he+u*hc-w*hh
  have hy : y=w*c+u*e := by
    apply mul_left_cancel₀ hp.ne_zero
    linear_combination y*he+w*hc+u*hh
  exact ⟨c,e,hx,hy,by rw [hx,hy,he]; ring⟩

end FourSquareRefinement.Sieve
