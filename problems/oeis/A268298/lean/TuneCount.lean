import CountLayer
open Finset OMA.S_oeis_a268298
namespace A268298


structure SmallRatio (R : ℕ) (L : ℝ) (g h : ℕ) : Prop where
  pos : 0<g
  low : g<h
  small : g ≤ R^2
  cop : g.Coprime h
  tight : Tight R L ((h:ℝ)/g)

noncomputable def slopeCode (R : ℕ) (z : ℕ × ℕ) : ℕ := ⌊((z.2:ℝ)/z.1)*R^4⌋₊

lemma slope_sep {R : ℕ} {L : ℝ} {g h i j : ℕ}
    (a : SmallRatio R L g h) (b : SmallRatio R L i j)
    (he : h*i < j*g) :
    slopeCode R (g,h) < slopeCode R (i,j) := by
  have hg : 0 < (g:ℝ) := by exact_mod_cast a.pos
  have hi : 0 < (i:ℝ) := by exact_mod_cast b.pos
  have h1 : (h:ℝ)*i+1 ≤ j*g := by exact_mod_cast he
  have h2 : (g:ℝ)*i ≤ R^4 := by
    exact_mod_cast (by rw [show R^4=R^2*R^2 by ring];exact Nat.mul_le_mul a.small b.small : g*i ≤ R^4)
  have h3 : (h:ℝ)/g*R^4+1 ≤ (j:ℝ)/i*R^4 := by
    field_simp
    linarith [mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (R:ℝ)^4)]
  change ⌊(h:ℝ)/g*R^4⌋₊ < ⌊(j:ℝ)/i*R^4⌋₊
  exact Nat.le_floor (n:=⌊(h:ℝ)/g*R^4⌋₊+1) (by
    have := Nat.floor_le (by positivity : 0 ≤ (h:ℝ)/g*R^4)
    push_cast
    linarith)

lemma slope_inj {R : ℕ} {L : ℝ} {g h i j : ℕ}
    (a : SmallRatio R L g h) (b : SmallRatio R L i j)
    (he : slopeCode R (g,h)=slopeCode R (i,j)) :
    (g,h)=(i,j) := by
  rcases lt_trichotomy (h*i) (j*g) with ha|ha|ha
  · exact ((slope_sep a b ha).ne he).elim
  · have h1 : g ∣ i := a.cop.dvd_of_dvd_mul_left (by rw [ha];exact dvd_mul_left _ _)
    have h2 : i ∣ g := b.cop.dvd_of_dvd_mul_left (by rw [← ha];exact dvd_mul_left _ _)
    have h3 := Nat.dvd_antisymm h1 h2
    subst i
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_right a.pos ha)
  exact ((slope_sep b a ha).ne he.symm).elim


