import FiveDiv
open Finset OMA.S_oeis_a268298
namespace A268298

def fifthPoly {R : Type*} [CommRing R] (p a b c d e : R) : R :=
  (p^4-p^3+p^2-p+1) *
    ((p^3-1)*(p^4+1)*((p+1)*p^4*a+p^3*b) +
      (p^2-1)*((p^4+1)*p^2*c+(p^3-1)*p*d)) +
    (p-1)*(p^3-1)*(p^4+1)*e

set_option maxHeartbeats 800000 in
lemma fifth_algebra {p t A B C D E a b c d e : ℤ} (ht : t ≠ 0)
    (h : A+B+C+D=E)
    (h1 : A*(p-1)=-(t*p^4*a)) (h2 : B*(p^2-1)=-(t*p^3*b))
    (h3 : C*(p^3-1)=-(t*p^2*c)) (h4 : D*(p^4+1)=-(t*p*d))
    (h5 : E*(p^5+1)=t*e) :
    fifthPoly p a b c d e = 0 := by
  apply mul_left_cancel₀ ht
  rw [mul_zero,fifthPoly]
  linear_combination
    -(p^2-1)*(p^4-p^3+p^2-p+1)*(p^3-1)*(p^4+1)*h +
    (p+1)*(p^4-p^3+p^2-p+1)*(p^3-1)*(p^4+1)*h1 +
    (p^4-p^3+p^2-p+1)*(p^3-1)*(p^4+1)*h2 +
    (p^2-1)*(p^4-p^3+p^2-p+1)*(p^4+1)*h3 +
    (p^2-1)*(p^4-p^3+p^2-p+1)*(p^3-1)*h4 -
    (p-1)*(p^3-1)*(p^4+1)*h5
#print axioms fifth_algebra

lemma fifth_residue {p u : ℕ} {a b c d e : ℤ} (hc : p ≡ 2 [MOD 3])
    (hb : b ≡ 1 [ZMOD 3]) (he : e ≡ (u:ℤ) [ZMOD 3])
    (h : fifthPoly (p:ℤ) a b c d e = 0) : u ≡ 2 [MOD 3] := by
  have hh : ∀ x y z w : ZMod 3, fifthPoly 2 x 1 y z w = 0 → w = 2 := by decide +kernel
  have hp : (p : ZMod 3)=2 := by simpa using (ZMod.natCast_eq_natCast_iff p 2 3).mpr hc
  have hb' : (b : ZMod 3)=1 := by simpa using (ZMod.intCast_eq_intCast_iff b 1 3).mpr hb
  have he' : (e : ZMod 3)=(u : ZMod 3) := by simpa using (ZMod.intCast_eq_intCast_iff e (u:ℤ) 3).mpr he
  have h' := congrArg (fun x : ℤ => (x : ZMod 3)) h
  dsimp only [fifthPoly] at h'
  push_cast at h'
  rw [hp,hb',he'] at h'
  apply (ZMod.natCast_eq_natCast_iff u 2 3).mp
  simpa using hh a c d u h'
#print axioms fifth_residue
