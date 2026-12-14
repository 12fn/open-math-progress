import TripleDesc
namespace FourSquareRefinement.Triple

def aux (r s : ℤ) := 4*s^2-3*(r-s)^2

lemma clear {A B H d m : ℤ} (h : A^2+d*B^2=m^2*H) (hm : m≠0)
    (hd : d=1 ∨ d=3) : ∃ x y : ℤ, H=x^2+d*y^2 :=
  descend (m:=|m|) (A:=A) (B:=B) (by rwa [sq_abs]) (abs_pos.mpr hm) hd

theorem sameForms {U V H : ℤ} (h : H=U^2-3*V^2) :
    (∃ A B : ℤ, H=A^2+3*B^2) ↔ (∃ x y : ℤ, H=x^2+y^2) := by
  constructor
  · rintro ⟨A,B,hA⟩
    by_cases he : U=A
    · subst A
      exact ⟨U,0,by nlinarith [sq_nonneg V,sq_nonneg B]⟩
    have he' : (U*A-H)^2+1*(3*V*B)^2=(U-A)^2*H := by
      linear_combination convertNorm h hA
    simpa using clear he' (sub_ne_zero.mpr he) (.inl rfl)
  rintro ⟨x,y,hx⟩
  by_cases he : U=x
  · subst x
    exact ⟨U,0,by nlinarith [sq_nonneg V,sq_nonneg y]⟩
  have he' : (U*x-H)^2+3*(V*y)^2=(U-x)^2*H := by
    linear_combination convertNorm h (d:=1) (Y:=y) (X:=x) (by simpa)
  exact clear he' (sub_ne_zero.mpr he) (.inr rfl)

lemma sameAux (r s : ℤ) :
    (∃ A B : ℤ, aux r s=A^2+3*B^2) ↔ (∃ x y : ℤ, aux r s=x^2+y^2) :=
  sameForms (U:=2*s) (V:=r-s) (by unfold aux; ring)

lemma chooseFirst {r s A B : ℤ} (h : aux r s=A^2+3*B^2) :
    ∃ C : ℤ, aux r s=C^2+3*B^2 ∧ 3 ∣ 2*s-C := by
  have hd : (3:ℤ) ∣ (2*s-A)*(2*s+A) := by
    unfold aux at h
    exact ⟨(r-s)^2+B^2,by linear_combination h⟩
  rcases (Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 3)).dvd_or_dvd hd with h₁|h₁
  · exact ⟨A,h,h₁⟩
  exact ⟨-A,by rwa [neg_sq],by rw [sub_neg_eq_add]; exact h₁⟩

end FourSquareRefinement.Triple
