import Qexact
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma totient_remainder {a b H : ℕ} (hs : Squarefree b)
    (hc : ∀ q c : ℕ, q.Prime → b = q*c → a*c ≤ H) :
    a*(b-b.totient) ≤ Nat.log 2 b * H := by
  induction b using Nat.strong_induction_on generalizing a with
  | h b ih =>
    by_cases hb : b = 1
    · simp [hb]
    obtain ⟨q,hq,m,rfl⟩ := Nat.exists_prime_and_dvd hb
    have hm := Nat.pos_of_dvd_of_pos (dvd_mul_left m q) (Nat.pos_of_ne_zero hs.ne_zero)
    have hm' : m < q*m := by nlinarith [hq.two_le]
    have hs' := hs.squarefree_of_dvd (dvd_mul_left ..)
    have h1 : a*q*(m-m.totient) ≤ Nat.log 2 m * H := by
      apply ih m hm' hs'
      intro r c hr he
      rw [mul_assoc]
      apply hc r _ hr
      rw [he,mul_left_comm]
    have h2 := hc q m hq rfl
    have h3 : Nat.log 2 m + 1 ≤ Nat.log 2 (q*m) := by
      rw [← Nat.log_mul_base (by decide : 1 < 2) hm.ne']
      exact Nat.log_mono_right (by nlinarith [hq.two_le])
    have h4 : q*m-(q*m).totient ≤ q*(m-m.totient)+m := by
      rw [Nat.totient_mul (Nat.coprime_of_squarefree_mul hs),Nat.totient_prime hq,
        Nat.mul_sub,Nat.sub_mul,one_mul]
      have := Nat.totient_le m
      omega
    apply (Nat.mul_le_mul_left a h4).trans
    rw [mul_add,← mul_assoc]
    refine (Nat.add_le_add h1 h2).trans ?_
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ h3

lemma smaller_side {x u v : ℕ} (hx : u*v ≤ x) (hu : x.sqrt < u) :
    v ≤ x.sqrt := by
  rcases Nat.le_sqrt_of_eq_mul (rfl : u*v = u*v) with h|h
  · exact False.elim (hu.not_ge (h.trans (Nat.sqrt_le_sqrt hx)))
  exact h.trans (Nat.sqrt_le_sqrt hx)
#print axioms totient_remainder
end OMA.A277312
