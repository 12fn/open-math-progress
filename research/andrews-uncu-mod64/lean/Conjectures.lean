import Box
import Mathlib.Data.Nat.Prime.Basic

namespace AndrewsUncu
open Finset

lemma prime_row {p : ℕ} (hp : Nat.Prime p) (t : ℕ) :
    C p t = a (p*t) + if p ∣ t then p^15 * a (t/p) else 0 := by
  have pos := hp.pos
  have gt := hp.one_lt
  let z := if p ∣ t then p^15 * a (t/p) else 0
  have e (i : ℕ) : term p t (i+1) = (if i = 0 then a (p*t) else 0) +
      (if i = p-1 then z else 0) := by
    by_cases h : i = 0
    · subst i
      simp [term, show 0 ≠ p-1 by omega]
    by_cases h' : i = p-1
    · have hi : i+1 = p := by omega
      rw [term, if_neg h, if_pos h', zero_add, hi, sq, Nat.mul_div_mul_left _ _ pos]
      simp [z]
    have nd : ¬i+1 ∣ p := by rw [Nat.dvd_prime hp]; omega
    simp [term, nd, h, h']
  unfold C
  simp_rw [e]
  rw [sum_add_distrib, sum_ite_eq' _ 0 (fun _ => a (p*t)),
    sum_ite_eq' _ (p-1) (fun _ => z), if_pos (mem_range.mpr (by omega)),
    if_pos (mem_range.mpr (by omega))]

def lam (p : ℕ) := p^2 + 3*p + 3

lemma multiplier {p : ℕ} (hp : p % 4 = 3) : lam p + p^15 ≡ 0 [MOD 64] := by
  have h : ∀ x : Fin 64, x.val % 4 = 3 → lam x.val + x.val^15 ≡ 0 [MOD 64] := by
    decide +kernel
  have eq := (Nat.mod_modEq p 64).symm
  have e : lam p ≡ lam (p%64) [MOD 64] :=
    ((eq.pow 2).add (eq.mul_left 3)).add_right 3
  exact (e.add (eq.pow 15)).trans (h ⟨p%64, by omega⟩ (by change p%64%4 = 3; omega))

lemma good_prime {p : ℕ} (hp : Nat.Prime p) (h3 : 3 < p) (h4 : p % 4 = 3) :
    relevant p := by
  have nd : ¬3 ∣ p := by rw [Nat.dvd_prime hp]; omega
  unfold relevant
  omega

lemma prime_square (bound : RowBound) {p : ℕ} (hp : Nat.Prime p)
    (h3 : 3 < p) (h4 : p % 4 = 3) {t : ℕ} (ht : 0 < t) :
    a (p^2*t) ≡ lam p * a t [MOD 64] := by
  have v : C p (p*t) ≡ 0 [MOD 64] :=
    vanish bound _ (good_prime hp h3 h4) _ (Nat.mul_pos hp.pos ht)
  rw [prime_row hp, if_pos (Nat.dvd_mul_right p t), Nat.mul_div_cancel_left _ hp.pos,
      ← mul_assoc, ← sq] at v
  have w := (multiplier h4).mul_right (a t)
  rw [add_mul, zero_mul] at w
  exact Nat.ModEq.add_right_cancel' _ (v.trans w.symm)

lemma iterate (bound : RowBound) {p : ℕ} (hp : Nat.Prime p)
    (h3 : 3 < p) (h4 : p % 4 = 3) (k t : ℕ) (ht : 0 < t) :
    a (p^(2*k)*t) ≡ lam p ^ k * a t [MOD 64] := by
  induction k with
  | zero => simp [Nat.ModEq]
  | succ k ih =>
    rw [show 2*(k+1) = 2+2*k by omega, pow_add, mul_assoc, pow_succ' (lam p), mul_assoc]
    exact (prime_square bound hp h3 h4 (Nat.mul_pos (Nat.pow_pos hp.pos) ht)).trans
      (ih.mul_left _)

lemma shift (s : ℕ) (hs : s % 12 = 1) : a s = EO ((s-1)/6) := by
  rw [a, if_pos hs, EO, if_pos (by omega), show (s-1)/6/2 = s/12 by omega]

lemma even_power {p : ℕ} (hr : relevant p) (k : ℕ) : p^(2*k) % 12 = 1 := by
  have e := (square p hr).pow k
  rw [← pow_mul, one_pow] at e
  exact e

lemma translate (w b : ℕ) (hw : w % 12 = 1) :
    a (12*b + w) = EO (2*b + (w-1)/6) := by
  rw [shift _ (by omega), show (12*b+w-1)/6 = 2*b + (w-1)/6 by omega]

theorem conjecture_6_3 (bound : RowBound) (n k p : ℕ) (hp : Nat.Prime p)
    (h3 : 3 < p) (h4 : p % 4 = 3) :
    EO (2*p^(2*k)*n + (p^(2*k)-1)/6) ≡ (p^2 + 3*p + 3)^k * EO (2*n) [MOD 64] := by
  have h := iterate bound hp h3 h4 k (12*n+1) (by omega)
  have e := even_power (good_prime hp h3 h4) k
  rw [show p^(2*k)*(12*n+1) = 12*(p^(2*k)*n) + p^(2*k) by ring, translate _ _ e,
      ← mul_assoc, translate 1 n (by decide), show (1-1)/6 = 0 by decide, add_zero] at h
  exact h

theorem conjecture_6_2 (bound : RowBound) (n k p r : ℕ) (hp : Nat.Prime p)
    (h3 : 3 < p) (h4 : p % 4 = 3) (hr : 1 ≤ r) (hr' : r ≤ p-1) :
    EO (2*p^(2*k+2)*n + 2*p^(2*k+1)*r + (p^(2*k+2)-1)/6) ≡ 0 [MOD 64] := by
  have rel := good_prime hp h3 h4
  let u := p*(12*n+1)+12*r
  have pos : 0 < u := by unfold u; omega
  have nd : ¬p ∣ u := by
    unfold u
    rw [← Nat.dvd_add_iff_right (Nat.dvd_mul_right ..), hp.dvd_mul]
    intro h
    rcases h with h | h
    · have h12 : p ∣ 3*2*2 := h
      rw [hp.dvd_mul, hp.dvd_mul] at h12
      rcases h12 with (h|h)|h <;> have := Nat.le_of_dvd (by decide) h <;> omega
    · have := Nat.le_of_dvd hr h
      omega
  have hz : C p u ≡ 0 [MOD 64] := vanish bound p rel _ pos
  rw [prime_row hp, if_neg nd, add_zero] at hz
  have h := (iterate bound hp h3 h4 k (p*u) (Nat.mul_pos hp.pos pos)).trans
    (hz.mul_left _)
  have he : p^(2*k+2) % 12 = 1 := by
    rw [show 2*k+2 = 2*(k+1) by omega]
    exact even_power rel _
  have e : p^(2*k)*(p*u) =
      12*(p^(2*k+2)*n + p^(2*k+1)*r) + p^(2*k+2) := by
    unfold u
    rw [pow_add, pow_add]
    ring
  rw [e, translate _ _ he, mul_zero, mul_add, ← mul_assoc, ← mul_assoc 2 _ r] at h
  exact h

theorem conjecture_6_1 (bound : RowBound) (n k r : ℕ) (hr : 1 ≤ r) (hr' : r ≤ 10) :
    EO (2*11^(2*k+2)*n + 2*11^(2*k+1)*r + (11^(2*k+2)-1)/6) ≡ 0 [MOD 16] :=
  (conjecture_6_2 bound n k 11 r (by decide +kernel) (by decide) (by decide) hr hr').of_dvd
    (by decide)

#print axioms conjecture_6_1
#print axioms conjecture_6_2
#print axioms conjecture_6_3
end AndrewsUncu
