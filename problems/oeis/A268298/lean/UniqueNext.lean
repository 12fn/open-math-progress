import UniqueThree
open Finset OMA.S_oeis_a268298
namespace A268298


lemma sign_next {q : ℕ} (hq : 2 < q) (u : ℕ) :
    reducedG q u (q+1) = -(u:ℤ) := by
  have hh : ¬q ∣ q+1+1 := by
    rw [Nat.add_assoc,Nat.dvd_add_right (dvd_refl _)]
    exact Nat.not_dvd_of_pos_of_lt (by decide) hq
  simp [reducedG,Nat.div_self (by omega : 0<q),hh,show q≠0 by omega,F]

theorem sign_next_prime {p r k L : ℕ} (hp : p.Prime) (ho : Odd p)
    (hc : L.Coprime p) (hr : 0 < r) (h3 : ¬3 ∣ L*p^r) (he : a (3^k*(L*p^r))=1)
    (hd : p^r+1 ∣ 3^(k+1)*L) (hv : p^r+1 ∣ L ∨ 3^(k+1) ∣ p^r+1) :
    p^r*(p^r-1) ≤ 2*(3^(k+1)*L) := by
  by_contra! hb
  obtain ⟨u,h⟩ := hd
  rw [mul_comm (p^r+1)] at h
  have hu : 0 < u := Nat.pos_of_ne_zero (by
    intro hu
    rw [hu,zero_mul] at h
    have hL : 0 < L := Nat.pos_of_ne_zero (fun hz => h3 (by rw [hz,zero_mul];simp))
    exact (by positivity : 0 < 3^(k+1)*L).ne h.symm)
  have hp2 := hp.two_le
  have hodd := Nat.odd_iff.mp ho
  have hq : 2<p^r := lt_of_lt_of_le (by omega : 2<p) (Nat.le_self_pow hr.ne' p)
  have hh := sign_large_prime hp ho hc hr h3 he hu (by omega : 1<p^r+1) h.symm
    (by rwa [← h]) (.inl (by simp)) hv
  rw [sign_next hq,dvd_neg] at hh
  have hh' : p ∣ u := by exact_mod_cast hh
  have hh'' : p ∣ 3^(k+1)*L := by rw [h];exact dvd_mul_of_dvd_left hh' _
  have hp3 : p≠3 := fun h => h3 (dvd_mul_of_dvd_right (by rw [h];exact dvd_pow_self 3 hr.ne' : 3 ∣ p^r) _)
  rcases hp.dvd_mul.mp hh'' with h'|h'
  · exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h'))
  · exact (hp.coprime_iff_not_dvd.mp hc.symm) h'

theorem sign_next_three {k M : ℕ} (h3 : ¬3 ∣ M)
    (he : a (3^k*M)=1) (hd : 3^(k+1)+1 ∣ M) :
    3^(k+1)*(3^(k+1)-1) ≤ 2*M := by
  by_contra! hb
  obtain ⟨u,rfl⟩ := hd
  have hu : 0 < u := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at h3;simp at h3)
  have hq : 2 < 3^(k+1) := lt_of_lt_of_le (by decide : 2<3) (Nat.le_self_pow (by omega) _)
  rw [mul_comm (3^(k+1)+1)] at hb
  have hh := sign_large_three h3 he hu (by omega) hb (.inl (by simp))
  rw [sign_next hq,dvd_neg] at hh
  exact h3 (dvd_mul_of_dvd_right (by exact_mod_cast hh : 3 ∣ u) _)

