import TriOdd
open Finset OMA.S_oeis_a268298
namespace A268298


lemma fac_extend {a b P : ℕ} (hab : a ≤ b) (hb : b ≤ P) :
    ∃ v : ℕ, 0<v ∧ v ≤ P^(b-a) ∧ b.factorial=a.factorial*v := by
  induction b,hab using Nat.le_induction with
  | base => exact ⟨1,by decide,by simp,by simp⟩
  | succ b h ih =>
    obtain ⟨v,hv,hv',he⟩ := ih (by omega)
    refine ⟨v*(b+1),by positivity,?_,?_⟩
    · rw [show b+1-a=b-a+1 by omega,pow_succ]
      exact Nat.mul_le_mul hv' hb
    rw [Nat.factorial_succ,he];ring

lemma bin_ratio {A B k l P : ℕ} (h : B ≤ A) (hk : k ≤ l) (hl : l ≤ B) (hp : A ≤ P) :
    ∃ z : ℕ, 0 < z ∧ z ≤ P^(A-B+(l-k)) ∧ A.choose k ∣ B.choose l*z := by
  obtain ⟨x,hx,hx',he⟩ := fac_extend h hp
  obtain ⟨y,hy,hy',hf⟩ := fac_extend hk (by omega : l ≤ P)
  obtain ⟨w,_,_,hg⟩ := fac_extend (by omega : B-l ≤ A-k) (by omega : A-k ≤ P)
  refine ⟨x*y,by positivity,by rw [pow_add];exact Nat.mul_le_mul hx' hy',w,?_⟩
  have h1 := Nat.choose_mul_factorial_mul_factorial (show k ≤ A by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial hl
  rw [hg,he,← h2,hf] at h1
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (B-l)))
  linear_combination -h1

lemma mag_ratio {a b P : ℕ} (h : magClose P a b) (hd : b ≤ 2*a) :
    ∃ z : ℕ, 0<z ∧ z ≤ P^(37*(b-a)) ∧ mag P a ∣ mag P b*z := by
  obtain ⟨ha,hab,h1,h2,hb,hP,_⟩ := h
  let A := P/a
  let B := P/b
  have he : a*A=P := Nat.mul_div_cancel' h1
  have hf : b*B=P := Nat.mul_div_cancel' h2
  have hba : B ≤ A := Nat.div_le_div_left hab.le ha
  have hb0 := ha.trans hab
  have hl : B ≤ 36*a := by
    apply (Nat.mul_le_mul_left_iff hb0).mp
    rw [hf]
    nlinarith
  have hgap : A-B ≤ 36*(b-a) := by
    apply (Nat.mul_le_mul_left_iff ha).mp
    have hh := Nat.mul_le_mul_right (b-a) hl
    zify [hab.le,hba] at hh he hf ⊢
    nlinarith
  obtain ⟨z,hz,hz',hw⟩ := bin_ratio hba (by omega : a-1 ≤ b-1) (by unfold B;omega)
    (Nat.div_le_self P a)
  exact ⟨z,hz,hz'.trans (Nat.pow_le_pow_right (by rw [← hf];exact Nat.mul_pos hb0 (hb0.trans hb) : 0<P) (by omega)),hw⟩

