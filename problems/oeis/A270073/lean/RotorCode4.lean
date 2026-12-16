import RotorCast4
namespace FourSquareRefinement.Rotor
open Quaternion
variable {p n m : ℕ}

variable {w v : ℍ[ℤ]}

def captures (n : ℕ) (w v : ℍ[ℤ]) :=
  ∃ f : ℍ[ℤ] → ZMod n, ∀ a b, f a=f b →
    modQ n (turn w v a)=modQ n (turn w v b)

lemma captures_prime (hp : p.Prime) (hw : (p:ℤ) ∣ normSq w) (hv : (p:ℤ) ∣ normSq v) :
    captures p w v := by
  obtain ⟨i,hi⟩ := rank hp (mod_null hw) (mod_null hv)
  refine ⟨fun a => coord (modQ p (turn w v a)) i,?_⟩
  intro a b h
  simp only [mod_turn] at h ⊢
  exact hi _ _ h

lemma captures_mul (hc : n.Coprime m) (h : captures n w v) (h' : captures m w v) :
    captures (n*m) w v := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨g,hg⟩ := h'
  refine ⟨fun a => (ZMod.chineseRemainder hc).symm (f a,g a),?_⟩
  intro a b h
  have hh := (ZMod.chineseRemainder hc).symm.injective h
  exact mod_join hc (hf a b (congrArg Prod.fst hh)) (hg a b (congrArg Prod.snd hh))

lemma captures_of_sf (hs : Squarefree n) (hw : (n:ℤ) ∣ normSq w) (hv : (n:ℤ) ∣ normSq v) :
    captures n w v := by
  induction n using induction_on_primes with
  | zero => exact (hs.ne_zero rfl).elim
  | one =>
    refine ⟨fun _ => 0,fun _ _ _ => coext ?_⟩
    intro i
    exact Subsingleton.elim _ _
  | prime_mul p k hp ih =>
    have hc : p.Coprime k := by
      by_contra hh
      exact hp.not_isUnit (hs p (mul_dvd_mul_left p (hp.dvd_iff_not_coprime.mpr hh)))
    rw [Nat.cast_mul] at hw hv
    exact captures_mul hc
      (captures_prime hp (dvd_of_mul_right_dvd hw) (dvd_of_mul_right_dvd hv))
      (ih hs.of_mul_right (dvd_of_mul_left_dvd hw) (dvd_of_mul_left_dvd hv))


end FourSquareRefinement.Rotor
