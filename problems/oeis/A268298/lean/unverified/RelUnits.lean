import ChainRough
open Finset OMA.S_oeis_a268298
namespace A268298

/-- Equality up to a unit congruent to one modulo the indicated power. -/
def RelUnit (p h : ℕ) (x y : ℤ) : Prop :=
  ∃ c d : ℤ, ¬(p:ℤ) ∣ c ∧ ¬(p:ℤ) ∣ d ∧ c ≡ d [ZMOD (p:ℤ)^h] ∧ c*x=d*y

lemma RelUnit.refl {p h : ℕ} (hp : p.Prime) (x : ℤ) : RelUnit p h x x := by
  have h1 : ¬ (p:ℤ) ∣ 1 := by exact_mod_cast hp.not_dvd_one
  exact ⟨1,1,h1,h1,Int.ModEq.refl _,rfl⟩

lemma RelUnit.symm {p h : ℕ} {x y : ℤ} (a : RelUnit p h x y) : RelUnit p h y x := by
  obtain ⟨c,d,hc,hd,e,f⟩ := a
  exact ⟨d,c,hd,hc,e.symm,f.symm⟩

lemma RelUnit.trans {p h : ℕ} {x y z : ℤ} (a : RelUnit p h x y) (hp : p.Prime)
    (b : RelUnit p h y z) : RelUnit p h x z := by
  obtain ⟨c,d,hc,hd,e,f⟩ := a
  obtain ⟨u,v,hu,hv,i,j⟩ := b
  have h' := Nat.prime_iff_prime_int.mp hp
  exact ⟨c*u,d*v,fun h => (h'.dvd_or_dvd h).elim hc hu,fun h => (h'.dvd_or_dvd h).elim hd hv,
    e.mul i,by linear_combination u*f+d*j⟩

lemma RelUnit.scale {p h : ℕ} {x y : ℤ} (a : RelUnit p h x y) (z : ℤ) :
    RelUnit p h (x*z) (y*z) := by
  obtain ⟨c,d,hc,hd,e,f⟩ := a
  exact ⟨c,d,hc,hd,e,by rw [← mul_assoc,← mul_assoc,f]⟩

lemma RelUnit.cancel {p h : ℕ} {x y z : ℤ} (a : RelUnit p h (x*z) (y*z)) (hz : z ≠ 0) :
    RelUnit p h x y := by
  obtain ⟨c,d,hc,hd,e,f⟩ := a
  rw [← mul_assoc,← mul_assoc] at f
  exact ⟨c,d,hc,hd,e,mul_right_cancel₀ hz f⟩

lemma RelUnit.factor {p h : ℕ} {x y c d : ℤ} (hh : 0<h) (hn : ¬(p:ℤ) ∣ c)
    (he : c ≡ d [ZMOD (p:ℤ)^h]) (hf : c*x=d*y) : RelUnit p h x y := by
  have hd : ¬(p:ℤ) ∣ d := by
    intro hd
    exact hn (Int.modEq_zero_iff_dvd.mp ((he.of_dvd (dvd_pow_self _ hh.ne')).trans
      (Int.modEq_zero_iff_dvd.mpr hd)))
  exact ⟨c,d,hn,hd,he,hf⟩

lemma RelUnit.dvd {p h b : ℕ} {x y : ℤ} (a : RelUnit p h x y) (hp : p.Prime)
    (hy : (p:ℤ)^b ∣ y) : (p:ℤ)^b ∣ x := by
  obtain ⟨c,d,hc,_,_,e⟩ := a
  exact (Nat.prime_iff_prime_int.mp hp).pow_dvd_of_dvd_mul_left b hc
    (by rw [e];exact dvd_mul_of_dvd_right hy d)

lemma RelUnit.modEq {p h b : ℕ} {x y : ℤ} (a : RelUnit p h x y) (hp : p.Prime)
    (hy : (p:ℤ)^b ∣ y) : x ≡ y [ZMOD (p:ℤ)^(h+b)] := by
  obtain ⟨c,d,hc,_,e,f⟩ := a
  rw [Int.modEq_iff_dvd]
  apply (Nat.prime_iff_prime_int.mp hp).pow_dvd_of_dvd_mul_left _ hc
  rw [mul_sub,f,← sub_mul,pow_add]
  exact mul_dvd_mul e.symm.dvd hy
