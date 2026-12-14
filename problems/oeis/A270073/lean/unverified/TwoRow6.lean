import TwoUnit6
namespace FourSquareRefinement.TwoPivot
open Spin Sector River
variable {n : ℕ} {x y a b c d m z w u v : ℤ} {f g : Spin}

def row (a b c d : ℤ) :=
  (2 ∣ a ∧ 2 ∣ d) ∨ (2 ∣ b ∧ 2 ∣ c) ∨ (2 ∣ a+c ∧ 2 ∣ d+b)

lemma row_of_det (h : 2 ∣ a*b-c*d) : row a b c d := by
  have hz : (a:ZMod 2)*b-(c:ZMod 2)*d=0 := by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (a*b-c*d) 2).mpr h
  have aux : ∀ a b c d : ZMod 2, a*b-c*d=0 →
      a=0 ∧ d=0 ∨ b=0 ∧ c=0 ∨ a+c=0 ∧ d+b=0 := by decide
  simpa only [row,← Int.cast_add,ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_ofNat] using aux _ _ _ _ hz

lemma no_four (hm : |pivot f|=2)
    (ha : 2 ∣ f.a) (hb : 2 ∣ f.b) (hc : 2 ∣ f.c) (hd : 2 ∣ f.d) : False := by
  have hp : 2*2 ∣ pivot f :=
    dvd_sub (mul_dvd_mul ha hb) (mul_dvd_mul hc hd)
  rw [abs_eq_max_neg] at hm
  omega

lemma Data.mods (h : Data n x y f z w) :
    (f.c%2*(y%2))%2=(f.a%2*(x%2))%2 ∧ (f.b%2*(y%2))%2=(f.d%2*(x%2))%2 := by
  have hm := h.det
  rw [abs_eq_max_neg] at hm
  have he := h.L
  have ht := h.R
  unfold Sector.left at he
  unfold Sector.right at ht
  have h₁ (a x : ℤ) : (a^2*x)%2=(a%2*(x%2))%2 := by
    rw [Int.mul_emod,show a^2%2=a%2 by have := square a;omega]
  rw [← h₁,← h₁,← h₁,← h₁]
  rcases (by omega : pivot f=2 ∨ pivot f= -2) with e|e <;> rw [e] at he ht <;> omega

end FourSquareRefinement.TwoPivot
