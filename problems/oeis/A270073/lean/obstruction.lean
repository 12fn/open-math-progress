import Mathlib

namespace FourSquareRefinement

lemma smallPrimeSquare {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q < p)
    (hp₈ : p % 8 = 7) (h : (p : ZMod q) = -1) : IsSquare (q : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  by_cases h₂ : q = 2
  · subst q
    norm_cast
    exact (ZMod.exists_sq_eq_two_iff (by omega)).mpr (.inr hp₈)
  have hodd := hq.mod_two_eq_one_iff_ne_two.mpr h₂
  rcases (show q%4 = 1 ∨ q%4 = 3 by omega) with h₁|h₃
  · rw [← ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := q) h₁ (by omega : p ≠ 2)]
    rw [h, ZMod.exists_sq_eq_neg_one_iff]
    omega
  · rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three (by omega : p%4 = 3) h₃ hqp.ne']
    rw [h, ZMod.exists_sq_eq_neg_one_iff]
    omega


lemma arbitrarilyLargeInert (B M : ℕ) :
    ∃ p : ℕ, M < p ∧ p.Prime ∧ p % 40 = 39 ∧
      ∀ D : ℕ, 0 < D → D ≤ B → ¬IsSquare (-(D : ZMod p)) := by
  obtain ⟨p,hp,hpr,hpm⟩ := Nat.forall_exists_prime_gt_and_zmodEq (M+B)
    (q := 40 * B.factorial) (a := -1) (by positivity) (by exact ⟨-1,0,by ring⟩)
  have : Fact p.Prime := ⟨hpr⟩
  have hr : (p : ℤ) ≡ -1 [ZMOD 40] :=
    hpm.of_dvd (by norm_cast; exact dvd_mul_right _ _)
  have hr' : p % 40 = 39 := by
    unfold Int.ModEq at hr
    omega
  have hp₈ : p % 8 = 7 := by omega
  refine ⟨p,by omega,hpr,hr',?_⟩
  have hs : ∀ D : ℕ, 0 < D → D ≤ B → IsSquare (D : ZMod p) := by
    intro D
    induction D using induction_on_primes with
    | zero => simp
    | one => simp
    | prime_mul q n hq ih =>
      intro h₁ h₂
      have hq' := (Nat.le_of_dvd h₁ (dvd_mul_right q n)).trans h₂
      have hn := (Nat.le_of_dvd h₁ (dvd_mul_left n q)).trans h₂
      have hm := hpm.of_dvd (Int.natCast_dvd_natCast.mpr
        (dvd_mul_of_dvd_right (Nat.dvd_factorial hq.pos hq') 40))
      have he := (ZMod.intCast_eq_intCast_iff _ _ _).mpr hm
      push_cast at he
      rw [Nat.cast_mul]
      exact (smallPrimeSquare hpr hq (by omega) hp₈ he).mul
        (ih (Nat.pos_of_mul_pos_left h₁) hn)
  intro D hD hl hsq
  obtain ⟨a,ha⟩ := hs D hD hl
  obtain ⟨b,hb⟩ := hsq
  have hne : (D : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hD (by omega)
  have hna : a ≠ 0 := by intro h; simp [h] at ha; contradiction
  apply (show ¬IsSquare (-1 : ZMod p) by rw [ZMod.exists_sq_eq_neg_one_iff]; omega)
  refine ⟨b/a, ?_⟩
  rw [div_mul_div_comm, ← ha, ← hb]
  field_simp


lemma determinantRoot {p : ℕ} [Fact p.Prime] {a b c u v : ZMod p}
    (h : a*u^2+2*b*u*v+c*v^2 = 0) (hv : v ≠ 0) :
    IsSquare (-(a*c-b^2)) := by
  refine ⟨(a*u+b*v)/v, ?_⟩
  rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hv hv)]
  linear_combination -a*h

lemma rootOfBinaryRep {p D : ℕ} {s : ℤ} (hp : p.Prime) (hs : ¬ (p:ℤ) ∣ s) {a b c u v : ℤ}
    (hd : a*c-b^2 = D) (h : (p:ℤ)*s = a*u^2+2*b*u*v+c*v^2) :
    IsSquare (-(D : ZMod p)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hh := congrArg (fun x : ℤ => (x : ZMod p)) h.symm
  have hd' := congrArg (fun x : ℤ => (x : ZMod p)) hd
  push_cast at hh hd'
  rw [ZMod.natCast_self, zero_mul] at hh
  rw [← hd']
  by_cases hv : (v : ZMod p) = 0
  · by_cases hu : (u : ZMod p) = 0
    · obtain ⟨x,hx⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd u p).mp hu
      obtain ⟨y,hy⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd v p).mp hv
      rw [hx,hy] at h
      have hp' : (p:ℤ) ∣ s := by
        refine ⟨a*x^2+2*b*x*y+c*y^2, ?_⟩
        apply mul_left_cancel₀ (by exact_mod_cast hp.ne_zero : (p:ℤ) ≠ 0)
        linear_combination h
      exact (hs hp').elim
    · rw [mul_comm (a : ZMod p) (c : ZMod p)]
      exact determinantRoot (u := v) (by linear_combination hh) hu
  · exact determinantRoot hh hv


theorem missBoundedDeterminants (B M : ℕ) :
    ∃ p : ℕ, M < p ∧ p.Prime ∧ p % 40 = 39 ∧
      ∀ a b c u v : ℤ, 0 < a*c-b^2 → a*c-b^2 ≤ B →
        4*(p:ℤ) ≠ a*u^2+2*b*u*v+c*v^2 := by
  obtain ⟨p,hm,hp,hr,hs⟩ := arbitrarilyLargeInert B M
  refine ⟨p,hm,hp,hr,?_⟩
  intro a b c u v hd hl he
  have h4 : ¬ (p:ℤ) ∣ 4 := by
    have : ¬ p ∣ 4 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    exact_mod_cast this
  apply hs (a*c-b^2).toNat (by omega) (by omega)
  exact rootOfBinaryRep hp h4 (by omega : a*c-b^2 = ((a*c-b^2).toNat:ℤ))
    (u := u) (v := v) (by rw [mul_comm (p:ℤ), he])

