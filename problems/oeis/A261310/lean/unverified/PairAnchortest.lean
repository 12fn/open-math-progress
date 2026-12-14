import PowerSlots
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j k s t u v p q r d e : ℕ}

variable {M N F G D : ℕ}
namespace TrioCycle
variable (f : TrioCycle b n p q r)
include f

theorem order : 3 ≤ p ∧ 7 ≤ q := by
  obtain ⟨⟨hp,hp'⟩,⟨hq,hq'⟩,_⟩ := f.primes
  have hl : 3 ≤ p := by by_contra! h;interval_cases p <;> first | revert hp;decide | revert hp';decide
  refine ⟨hl,?_⟩
  have hh : 4 ≤ q := hl.trans_lt f.pq
  by_contra! he
  interval_cases q <;> first | revert hq;decide | revert hq';decide

theorem coprimes : p.Coprime q ∧ p.Coprime r ∧ q.Coprime r := by
  obtain ⟨⟨hp,_⟩,⟨hq,_⟩,hr,_⟩ := f.primes
  exact ⟨(Nat.coprime_primes hp hq).mpr f.pq.ne,
    (Nat.coprime_primes hp hr).mpr (f.pq.trans f.qr).ne,(Nat.coprime_primes hq hr).mpr f.qr.ne⟩

theorem slot_divisor (ht : t < i) (hb : i ≤ t+D) (hp : Aligned t p D) (hq : Aligned t q D)
    (he : i ∈ events b n) (hr : ¬ r ∣ g i) : g i ∣ i-t := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro a k ha hd
  have hx := hd.trans (show g i ∣ X i from Nat.gcd_dvd_right _ _)
  by_cases hk : k = 0
  · simp [hk]
  have hh := (dvd_pow_self a hk).trans hd
  rcases f.letter he ha hh with h|h|h
  · subst a;exact hp i ht hb k hx
  · subst a;exact hq i ht hb k hx
  exact (hr (h ▸ hh)).elim

theorem against_pair (hr : 36*q < r) (hm : 0 < M) (hc : M.Coprime 10)
    (hd : r ∣ M) (hn : F+G < N) (hb : M*N ≤ 2^160)
    (h1 : Options M N (6*q) p F) (h2 : Options M N (6*q) q G) : False := by
  obtain ⟨t,ht,ht',htm,hp,hq⟩ := aligned_pair (b+r) f.primes.1.2 f.primes.2.1.2 hm hc hn h1 h2
  have hdn := f.duration
  have hmax := f.max_lt
  apply f.obstruction hr ht (by omega) (hd.trans htm)
  intro i he hti hi
  exact f.slot_divisor hti hi hp hq he (f.interior (hd.trans htm) hti (by omega))

end TrioCycle

def higher (a D : ℕ) := a^(Nat.log a D+1)

theorem higher_dvd (a D : ℕ) : a ∣ higher a D := dvd_pow_self _ (by omega)
theorem higher_gt (ha : 1 < p) (D : ℕ) : D < higher p D := Nat.lt_pow_succ_log_self ha D
theorem higher_le (p : ℕ) (hD : 0 < D) : higher p D ≤ D*p := by
  unfold higher;rw [pow_succ];exact Nat.mul_le_mul_right _ (Nat.pow_log_le_self p hD.ne')
end ZeroSpacing

