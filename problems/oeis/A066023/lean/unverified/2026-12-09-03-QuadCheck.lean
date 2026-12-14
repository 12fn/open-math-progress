import salvage
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A066023Investigation

def quadCandidate (n p q r s : ℕ) (hpq : p.Coprime q)
    (hpqr : (p*q).Coprime r) (hpqrs : (p*q*r).Coprime s)
    (i j k l : Fin 7) : ℕ :=
  (Nat.chineseRemainder hpqrs (tripleCandidate n p q r hpq hpqr i j k)
    (residue s n l)).val

lemma no_interior_of_four_primes {n p q r s : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpD : p ∣ n^7+1) (hqD : q ∣ n^7+1) (hrD : r ∣ n^7+1) (hsD : s ∣ n^7+1)
    (hpN : ¬ p ∣ n+1) (hqN : ¬ q ∣ n+1) (hrN : ¬ r ∣ n+1) (hsN : ¬ s ∣ n+1)
    (hpq : p.Coprime q) (hpqr : (p*q).Coprime r) (hpqrs : (p*q*r).Coprime s)
    (hsize : n^3 ≤ p*q*r*s)
    (hcheck : ∀ i j k l : Fin 7,
      let m := quadCandidate n p q r s hpq hpqr hpqrs i j k l
      n < m → m < n^3 → ¬ n^7+1 ∣ m^7+1)
    {m : ℕ} (hl : n < m) (hu : m < n^3) : ¬ n^7+1 ∣ m^7+1 := by
  intro hd
  obtain ⟨i,hi⟩ := prime_root_residue hp hpD hpN (hpD.trans hd)
  obtain ⟨j,hj⟩ := prime_root_residue hq hqD hqN (hqD.trans hd)
  obtain ⟨k,hk⟩ := prime_root_residue hr hrD hrN (hrD.trans hd)
  obtain ⟨l,hl'⟩ := prime_root_residue hs hsD hsN (hsD.trans hd)
  have hpi : m ≡ residue p n i [MOD p] := by
    change m%p = residue p n i % p
    rw [← hi,Nat.mod_mod]
  have hqj : m ≡ residue q n j [MOD q] := by
    change m%q = residue q n j % q
    rw [← hj,Nat.mod_mod]
  have hrk : m ≡ residue r n k [MOD r] := by
    change m%r = residue r n k % r
    rw [← hk,Nat.mod_mod]
  have hsl : m ≡ residue s n l [MOD s] := by
    change m%s = residue s n l % s
    rw [← hl',Nat.mod_mod]
  have h12 := Nat.chineseRemainder_modEq_unique hpq hpi hqj
  have h123 := Nat.chineseRemainder_modEq_unique hpqr h12 hrk
  have h1234 := Nat.chineseRemainder_modEq_unique hpqrs h123 hsl
  have hbound := Nat.chineseRemainder_lt_mul hpqrs
    (tripleCandidate n p q r hpq hpqr i j k) (residue s n l)
    (mul_ne_zero (mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero) hs.ne_zero
  have he : m = quadCandidate n p q r s hpq hpqr hpqrs i j k l :=
    h1234.eq_of_lt_of_lt (hu.trans_le hsize) hbound
  have hc := hcheck i j k l
  change n < quadCandidate n p q r s hpq hpqr hpqrs i j k l →
    quadCandidate n p q r s hpq hpqr hpqrs i j k l < n^3 →
    ¬ n^7+1 ∣ (quadCandidate n p q r s hpq hpqr hpqrs i j k l)^7+1 at hc
  rw [← he] at hc
  exact hc hl hu hd

lemma crt_check_large_cube : ∀ i j k l : Fin 7,
    let m := quadCandidate 10578455953408 1266889762657 28927311337 1994659633 164630467
      (by norm_num) (by norm_num) (by norm_num) i j k l
    10578455953408 < m → m < 10578455953408^3 → ¬ 10578455953408^7+1 ∣ m^7+1 := by
  decide +kernel

end A066023Investigation
