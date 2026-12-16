import Mathlib

/-!
# A262954: Number of ordered pairs (x,y) with x >= 0 and y > 0 such that n - x^4 - y*(y+1)/2 has the form z^2 or 8*z^2.

Source: https://oeis.org/A262954
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A262954 (Zhi-Wei Sun, Oct 05 2015), part (i): a(n) > 0
for all n > 0, and a(n) = 1 only for n = 1, 9, 13, 89, 449, 524, 1049, 2164, 14969, 51334.

Conventions:
* The sequence has offset 1 (data 1, 2, 2, 2, 2, 2, 3, 2, 1, 4, 5, 3, ...). `a n` is the number of
  pairs (x, y) of natural numbers with y > 0 such that n - x^4 - y*(y+1)/2 has the form z^2 or
  8*z^2, exactly as in the OEIS name.
* The condition is written without subtraction as an equation for n, with z a natural number (z
  and -z give the same value). The division by 2 is exact.
* Only part (i) of the conjecture is formalized; the other parts are different statements.
* The set of such tuples is finite for every n, so `Set.ncard` is its number of elements.
* The `a(n) = 1 only for` part is rendered literally as an only-if: a(n) = 1 implies that n is one
  of the listed values.
-/

namespace OMA.S_oeis_a262954

/-- The condition in the name of A262954 on a tuple, for a given n. -/
def P (n : ℕ) (x y : ℕ) : Prop :=
  0 < y ∧ ∃ z : ℕ, x ^ 4 + y * (y + 1) / 2 + z ^ 2 = n ∨ x ^ 4 + y * (y + 1) / 2 + 8 * z ^ 2 = n

/-- A262954: the number of representations of n described in the OEIS name. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {t : ℕ × ℕ | P n t.1 t.2}

end OMA.S_oeis_a262954
open OMA.S_oeis_a262954
namespace A262954

def exceptions : Finset ℕ := {1, 9, 13, 89, 449, 524, 1049, 2164, 14969, 51334}

def GoalAt (n : ℕ) := (0 < n → 0 < a n) ∧ (a n = 1 → n ∈ exceptions)

theorem finitePairs (n : ℕ) : Set.Finite {p : ℕ × ℕ | P n p.1 p.2} := by
  apply ((Set.finite_Iic n).prod (Set.finite_Iic n)).subset
  rintro ⟨x,y⟩ ⟨hy,z,hz⟩
  change x ≤ n ∧ y ≤ n
  change x ^ 4 + y * (y + 1) / 2 + z ^ 2 = n ∨ x ^ 4 + y * (y + 1) / 2 + 8 * z ^ 2 = n at hz
  have hx := Nat.le_self_pow (n := 4) (by decide) x
  have ht : 2 * y ≤ y * (y + 1) := by nlinarith
  omega

theorem ofTwo {n x y u v : ℕ} (h : P n x y) (k : P n u v) (d : x ≠ u ∨ y ≠ v) :
    GoalAt n := by
  have ha : 1 < a n := (Set.one_lt_ncard (finitePairs n)).mpr
    ⟨(x,y), h, (u,v), k, by simp; tauto⟩
  exact ⟨fun _ => by omega, fun _ => by omega⟩

theorem inert_dvd {p u v c : ℕ} (hp : p.Prime) (hbad : ¬ IsSquare (-(c : ZMod p)))
    (h : p ∣ u^2 + c*v^2) : p ∣ u ∧ p ∣ v := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.natCast_eq_zero_iff] at h
  push_cast at h
  have hv : (v : ZMod p) = 0 := by
    by_contra he
    apply hbad
    refine ⟨(u : ZMod p)/v, ?_⟩
    field_simp
    linear_combination -h
  rw [hv] at h
  simp at h
  exact ⟨(ZMod.natCast_eq_zero_iff _ _).mp h, (ZMod.natCast_eq_zero_iff _ _).mp hv⟩

theorem primitive_prime {b k c u v p : ℕ} (hb : Squarefree b) (hk : 0 < k)
    (he : k^2*b = u^2 + c*v^2) (hp : p.Prime) (hd : p ∣ b) :
    IsSquare (-(c : ZMod p)) := by
  by_contra hbad
  induction k using Nat.strong_induction_on generalizing u v with
  | h k ih =>
    obtain ⟨hu,hv⟩ := inert_dvd hp hbad (show p ∣ u^2 + c*v^2 by
      rw [← he]; exact dvd_mul_of_dvd_right hd _)
    obtain ⟨s,rfl⟩ := hu
    obtain ⟨t,rfl⟩ := hv
    obtain ⟨a,ha⟩ := hd
    have h₁ : k^2*a = p*(s^2 + c*t^2) := by
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      rw [ha] at he
      linear_combination he
    have h₂ : p ∣ k := by
      rcases hp.dvd_mul.mp (show p ∣ k^2*a from ⟨_,h₁⟩) with h | h
      · exact hp.dvd_of_dvd_pow h
      · exact (hp.not_isUnit (hb p (ha ▸ mul_dvd_mul_left p h))).elim
    obtain ⟨r,hr⟩ := h₂
    have hr₀ : 0 < r := Nat.pos_of_mul_pos_left (hr ▸ hk : 0 < p*r)
    apply ih r (by nlinarith [hp.two_le]) hr₀ (u := s) (v := t)
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2)
    rw [hr] at he
    linear_combination he

theorem inert_forces_square {p c u v : ℕ} (hp : p.Prime)
    (hbad : ¬ IsSquare (-(c : ZMod p))) (hd : p ∣ u^2+c*v^2) :
    p^2 ∣ u^2+c*v^2 := by
  obtain ⟨hu,hv⟩ := inert_dvd hp hbad hd
  exact dvd_add (pow_dvd_pow_of_dvd hu _) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hv _) _)

theorem no_pair_congruent {x n p : ℕ} (hp : p.Prime) (hl : 7 < p) (hp7 : p%8 = 7)
    (h : n ≡ x^4+(7*p-1)/8 [MOD p^2]) (y : ℕ) : ¬ P n x y := by
  have : Fact p.Prime := ⟨hp⟩
  rintro ⟨hy,z,hz⟩
  have h₁ : 8*n+1 ≡ 8*x^4 + 7*p [MOD p^2] := by
    have h' := (h.mul_left 8).add_right 1
    have he : 8*(x^4+(7*p-1)/8)+1 = 8*x^4 + 7*p := by omega
    rwa [he] at h'
  have ht := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self y)
  have he : ∃ u v c : ℕ, (c = 1 ∨ c = 2) ∧ 8*n+1 = 8*x^4 + (u^2+c*v^2) := by
    rcases hz with hz|hz
    · exact ⟨2*y+1,2*z,2,.inr rfl,by nlinarith⟩
    · exact ⟨2*y+1,8*z,1,.inl rfl,by nlinarith⟩
  obtain ⟨u,v,c,hc,he⟩ := he
  rw [he] at h₁
  have h₂ : u^2+c*v^2 ≡ 7*p [MOD p^2] := Nat.ModEq.add_left_cancel' _ h₁
  have hd : p ∣ u^2+c*v^2 :=
    (h₂.dvd_iff (dvd_pow_self _ (by decide))).mpr (dvd_mul_left _ _)
  have hb : ¬ IsSquare (-(c : ZMod p)) := by
    rcases hc with rfl|rfl
    · rw [Nat.cast_one, ZMod.exists_sq_eq_neg_one_iff]
      omega
    · rw [Nat.cast_ofNat, ZMod.exists_sq_eq_neg_two_iff (by omega)]
      omega
  have hsq := (h₂.dvd_iff (dvd_refl _)).mp (inert_forces_square hp hb hd)
  have := Nat.le_of_dvd (by omega) hsq
  nlinarith

theorem gap_progression (L : ℕ) :
    ∃ a m : ℕ, 0 < m ∧ ∀ n, n ≡ a [MOD m] → ∀ x < L, ∀ y, ¬ P n x y := by
  induction L with
  | zero => exact ⟨0,1,by decide,fun _ _ _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ L ih =>
    obtain ⟨a,m,hm,ha⟩ := ih
    obtain ⟨p,hp',hp,hp7⟩ := Nat.forall_exists_prime_gt_and_modEq (m+7)
      (show 8 ≠ 0 by decide) (show Nat.Coprime 7 8 by decide)
    have hcop := hp.coprime_pow_of_not_dvd (m := 2) (a := m)
      (fun hd => by have := Nat.le_of_dvd hm hd; omega)
    obtain ⟨b,hb,hb'⟩ := Nat.chineseRemainder hcop a (L^4+(7*p-1)/8)
    refine ⟨b,m*p^2,Nat.mul_pos hm (pow_pos hp.pos _),?_⟩
    intro n hn x hx y
    rcases Nat.lt_succ_iff_lt_or_eq.mp hx with h | rfl
    · exact ha n ((hn.of_dvd (dvd_mul_right _ _)).trans hb) x h y
    · exact no_pair_congruent hp (by omega) hp7 ((hn.of_dvd (dvd_mul_left _ _)).trans hb') y

theorem arbitrarily_large_gaps (L B : ℕ) : ∃ n > B, ∀ x < L, ∀ y, ¬ P n x y := by
  obtain ⟨a,m,hm,ha⟩ := gap_progression L
  refine ⟨a+(B+1)*m,by nlinarith,ha _ ?_⟩
  simp [Nat.ModEq]
#print axioms arbitrarily_large_gaps
