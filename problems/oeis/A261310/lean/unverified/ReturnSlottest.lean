import ClockSlot
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j k s t u v p q r d e : ℕ}

theorem Cycle.return_drift (h : Cycle b n) (hb : b < i) (hij : i < j) (hn : j ≤ n)
    (hr : 1 < r) (hc : r.Coprime 10) (hi : r ∣ g i) (hj : r ∣ g j) :
    r < drift (i+1) j := by
  have h1 := hi.trans (jump_coords.mp (dvd_refl (g i))).2
  have h2 := hj.trans (jump_coords.mp (dvd_refl (g j))).2
  rw [h.shift_single hb (hij.trans_le hn),h.shift_candidate (show b < i+1 by omega) hij hn,
    add_assoc,←Nat.mul_add] at h1
  have he := hc.dvd_of_dvd_mul_left ((Nat.dvd_add_iff_right h2).mpr h1)
  have he' := drift_even (i+1) j
  have hg := g_positive i
  by_cases hw : drift (i+1) j = 0
  · have hh := Nat.dvd_sub hi he
    rw [show g i-(drift (i+1) j+(g i-1))=1 by omega] at hh
    exact absurd (Nat.dvd_one.mp hh) (by omega)
  have hh := Nat.dvd_sub he hi
  exact lt_of_le_of_lt (Nat.le_of_dvd (by omega) hh) (by omega)

theorem X_add_multiple (h : d ∣ X t) (l : ℕ) : d ∣ X (t+d*l) := by
  rw [show X (t+d*l)=X t+10*(d*l) by unfold X;ring]
  exact dvd_add h (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)

namespace TrioCycle
variable (f : TrioCycle b n p q r)
include f

theorem obstruction (hr : 36*q < r) (ht : b+r ≤ t) (hn : t+r ≤ prevJump b n n)
    (hd : r ∣ X t) (hf : ∀ i ∈ events b n, t < i → i ≤ t+6*q → g i ∣ i-t) :
    False := by
  have hl := f.primes.2.2.1.one_lt
  have hm : prevJump b n n < n := (previousAt_bound _ f.chain.lt).2
  have h1 := f.forced (by omega) ht (by omega) hd
  have h2 := f.forced (by omega) (by omega : b+r ≤ t+r) hn
    (by simpa using X_add_multiple hd 1)
  have h3 := f.chain.return_drift (by omega) (by omega) (by omega) hl f.primes.2.2.2 h1 h2
  have h4 := f.away (by omega : b ≤ t) (by omega : t < t+r) (by omega)
    (fun _ hi hj _ => f.interior hd hi hj)
  have h5 : drift (t+1) (t+r) ≤ (J (t+r)-J (t+1))*(6*q-1) := by
    apply drift_card (by omega)
    intro i hi hj hg
    have he : i ∈ events b n := mem_events.mpr ⟨⟨by omega,by omega⟩,hg⟩
    have hk := f.interior_span hd (by omega) he hi hj
    exact (Nat.le_of_dvd (by omega) (hf i he hi hk)).trans (by omega)
  have h6 := Nat.mul_le_mul_right (6*q-1) (show J (t+r)-J (t+1) ≤ 6 by omega)
  omega

end TrioCycle
end ZeroSpacing
#check Nat.factorization_le_iff_dvd
#check Nat.dvd_iff_prime_pow_dvd_dvd
#check Nat.dvd_iff_prime_pow_dvd_dvd'
#check Nat.pow_succ_log_self
#check Nat.pow_log_le_self
#check Nat.Coprime.pow_left
#check Nat.Prime.coprime_iff_not_dvd
#check Nat.coprime_primes
#check Nat.dvd_mul_right
