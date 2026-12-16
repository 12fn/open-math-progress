import Order
open Finset OMA.S_oeis_a268298
namespace A268298

def fermatTest (b : ℕ) : ℕ → Bool
  | 0 => ((3^(b-1)-1) % b^3 != 0)
  | n+1 => fermatTest b n && fermatTest (b+2^n) n

lemma fermatTest_ok {n b p : ℕ} (ht : fermatTest b n = true) (h : b ≤ p)
    (h' : p < b+2^n) : ¬ p^3 ∣ 3^(p-1)-1 := by
  induction n generalizing b with
  | zero =>
    rw [pow_zero] at h'
    rw [show b=p by omega,fermatTest,bne_iff_ne] at ht
    exact mt Nat.dvd_iff_mod_eq_zero.mp ht
  | succ n ih =>
    rw [fermatTest,Bool.and_eq_true] at ht
    rw [pow_succ] at h'
    rcases lt_or_ge p (b+2^n) with h1|h1
    · exact ih ht.1 h h1
    exact ih ht.2 h1 (by omega)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma fermat_checked : fermatTest 5 14 = true := by decide +kernel
#print axioms fermat_checked

theorem even_restriction {p k s : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hs : 0 < s)
    (ha : a (3^k*p^(2*s))=1) :
    3 ≤ s ∧ 16389 ≤ p ∧ p^3 ∣ 3^(p-1)-1 ∧
    ∃ b m : ℕ, 2*s=b+2*m ∧ s+2 ≤ b ∧ 2*3^(k+1)<3*p^b ∧ 2*p^b<3*3^(k+1) := by
  have hs3 : 3 ≤ s := by
    by_contra! h
    interval_cases s
    · exact cofactor_prime_square hp hp3 k ha
    exact cofactor_fourth hp hp3 k ha
  have hp2 : p ≠ 2 := by
    intro h;subst p;exact cofactor_power_two k (2*s-1) (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ 2*s)])
  have hp5 : 5 ≤ p := by
    have := hp.two_le
    obtain ⟨v,hv⟩ := hp.odd_of_ne_two hp2
    omega
  have hd := (pow_dvd_pow p hs3).trans (even_order hp hp3 hs ha).2.2.2
  have hp' : 16389 ≤ p := by
    by_contra! h
    exact fermatTest_ok fermat_checked hp5 (by omega) hd
  obtain ⟨_,b,m,hb,hb1,hb2⟩ := pure_window hp (by omega) (by omega) ha
  refine ⟨hs3,hp',hd,b,m,hb,?_,hb1,hb2⟩
  by_contra! h
  have h1 := Nat.pow_le_pow_right hp.pos (by omega : b ≤ s+1)
  have h2 := even_bound hp hp3 (by omega) ha
  rw [pow_succ] at h1
  have h3 := Nat.mul_le_mul_left (p^s) (by omega : 3*p ≤ 2*(2*p-1))
  nlinarith
#print axioms even_restriction
