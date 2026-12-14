import FiveModEnd
open Finset OMA.S_oeis_a268298
namespace A268298

lemma five_pair_eq {k q t : ℕ} (hq : q.Prime) (h5 : 5<q) (ht : t=3^(k+1)) (hk : 1 ≤ k)
    (he : a (3^k*(5*q))=1) :
    q<5*t ∧ t<5*q ∧ F (t*q) 5+F (t*5) q-F (5*q) t=0 := by
  have hq3 : ¬3 ∣ q := fun h => (by have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h;omega)
  have h3 : ¬3 ∣ 5*q := fun h => (Nat.prime_three.dvd_or_dvd h).elim (by decide) hq3
  have ht3 : 3 ∣ t := ht ▸ dvd_pow_self _ (by omega)
  have h9 : 9 ≤ t := by rw [ht];exact Nat.pow_le_pow_right (by decide : 0<3) (by omega : 2 ≤ k+1)
  have ho := hq.odd_of_ne_two (by omega)
  have ht' : Odd t := by rw [ht];exact (by decide : Odd 3).pow
  have hq' : q<5*t := by
    by_contra! h
    have hh : 5*t ≠ q := fun h' => hq3 (by rw [← h'];exact dvd_mul_of_dvd_right ht3 _)
    have hh' : 3^(k+1)*5<q := by rw [← ht,mul_comm];omega
    have := larger_minFac hq (by decide : 1<5) (by decide) (by decide) hh' he
    rw [(by decide : Nat.Prime 5).minFac_eq,← ht] at this
    omega
  have hl : t<5*q := by
    by_contra! h
    have hh : t ≠ 5*q := fun h' => h3 (h' ▸ ht3)
    exact high_odd (by omega : 1<5*q) h3 ((by decide : Odd 5).mul ho)
      (by rw [← ht];omega : 5*q < 3^(k+1)) he
  refine ⟨hq',hl,?_⟩
  have hs := semi_variable (k:=k) (by decide : Nat.Prime 5) hq (by decide) (by omega) h5
  rw [← ht,he,sub_self,G_F (by decide : 1<5) (by nlinarith),
    G_F hq.one_lt (odd_step ho (ht'.mul (by decide)) (by omega)),G_swap t,
    G_F (by omega : 1<t) (odd_step ht' ((by decide : Odd 5).mul ho) hl)] at hs
  omega
