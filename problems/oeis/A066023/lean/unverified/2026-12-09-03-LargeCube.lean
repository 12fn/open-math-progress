import salvage
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A066023Investigation
lemma prime_2 : Nat.Prime 2 := by norm_num
lemma prime_3 : Nat.Prime 3 := by norm_num
lemma prime_7 : Nat.Prime 7 := by norm_num
lemma prime_5 : Nat.Prime 5 := by norm_num
lemma prime_181 : Nat.Prime 181 := by norm_num
lemma prime_2411 : Nat.Prime 2411 := by norm_num
lemma prime_43399 : Nat.Prime 43399 := by
  apply lucas_primality 43399 (13 : ZMod 43399)
  · reduce_mod_char
  · intro q hq hd
    have hf : 43399-1 = 2*3*3*2411 := by norm_num
    rw [hf] at hd
    simp only [hq.dvd_mul, or_assoc, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_3, Nat.prime_dvd_prime_iff_eq hq prime_2411] at hd
    rcases hd with h | h | h | h <;> subst q <;> reduce_mod_char <;> decide +kernel

lemma prime_31420877 : Nat.Prime 31420877 := by
  apply lucas_primality 31420877 (2 : ZMod 31420877)
  · reduce_mod_char
  · intro q hq hd
    have hf : 31420877-1 = 2*2*181*43399 := by norm_num
    rw [hf] at hd
    simp only [hq.dvd_mul, or_assoc, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_181, Nat.prime_dvd_prime_iff_eq hq prime_43399] at hd
    rcases hd with h | h | h | h <;> subst q <;> reduce_mod_char <;> decide +kernel

lemma prime_628417541 : Nat.Prime 628417541 := by
  apply lucas_primality 628417541 (2 : ZMod 628417541)
  · reduce_mod_char
  · intro q hq hd
    have hf : 628417541-1 = 2*2*5*31420877 := by norm_num
    rw [hf] at hd
    simp only [hq.dvd_mul, or_assoc, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_5, Nat.prime_dvd_prime_iff_eq hq prime_31420877] at hd
    rcases hd with h | h | h | h <;> subst q <;> reduce_mod_char <;> decide +kernel

lemma prime_1266889762657 : Nat.Prime 1266889762657 := by
  apply lucas_primality 1266889762657 (5 : ZMod 1266889762657)
  · reduce_mod_char
  · intro q hq hd
    have hf : 1266889762657-1 = 2*2*2*2*2*3*3*7*628417541 := by norm_num
    rw [hf] at hd
    simp only [hq.dvd_mul, or_assoc, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_3, Nat.prime_dvd_prime_iff_eq hq prime_7, Nat.prime_dvd_prime_iff_eq hq prime_628417541] at hd
    rcases hd with h | h | h | h | h | h | h | h | h <;> subst q <;> reduce_mod_char <;> decide +kernel

lemma prime_11 : Nat.Prime 11 := by norm_num
lemma prime_673 : Nat.Prime 673 := by norm_num
lemma prime_7753 : Nat.Prime 7753 := by norm_num
lemma prime_28927311337 : Nat.Prime 28927311337 := by
  apply lucas_primality 28927311337 (5 : ZMod 28927311337)
  · reduce_mod_char
  · intro q hq hd
    have hf : 28927311337-1 = 2*2*2*3*3*7*11*673*7753 := by norm_num
    rw [hf] at hd
    simp only [hq.dvd_mul, or_assoc, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_3, Nat.prime_dvd_prime_iff_eq hq prime_7, Nat.prime_dvd_prime_iff_eq hq prime_11, Nat.prime_dvd_prime_iff_eq hq prime_673, Nat.prime_dvd_prime_iff_eq hq prime_7753] at hd
    rcases hd with h | h | h | h | h | h | h | h | h <;> subst q <;> reduce_mod_char <;> decide +kernel

lemma prime_193 : Nat.Prime 193 := by norm_num
lemma prime_233 : Nat.Prime 233 := by norm_num
lemma prime_10253 : Nat.Prime 10253 := by
  apply lucas_primality 10253 (2 : ZMod 10253)
  · reduce_mod_char
  · intro q hq hd
    have hf : 10253-1 = 2*2*11*233 := by norm_num
    rw [hf] at hd
    simp only [hq.dvd_mul, or_assoc, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_11, Nat.prime_dvd_prime_iff_eq hq prime_233] at hd
    rcases hd with h | h | h | h <;> subst q <;> reduce_mod_char <;> decide +kernel

lemma prime_1994659633 : Nat.Prime 1994659633 := by
  apply lucas_primality 1994659633 (15 : ZMod 1994659633)
  · reduce_mod_char
  · intro q hq hd
    have hf : 1994659633-1 = 2*2*2*2*3*3*7*193*10253 := by norm_num
    rw [hf] at hd
    simp only [hq.dvd_mul, or_assoc, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_3, Nat.prime_dvd_prime_iff_eq hq prime_7, Nat.prime_dvd_prime_iff_eq hq prime_193, Nat.prime_dvd_prime_iff_eq hq prime_10253] at hd
    rcases hd with h | h | h | h | h | h | h | h | h <;> subst q <;> reduce_mod_char <;> decide +kernel

lemma prime_13 : Nat.Prime 13 := by norm_num
lemma prime_9137 : Nat.Prime 9137 := by norm_num
lemma prime_164630467 : Nat.Prime 164630467 := by
  apply lucas_primality 164630467 (5 : ZMod 164630467)
  · reduce_mod_char
  · intro q hq hd
    have hf : 164630467-1 = 2*3*3*7*11*13*9137 := by norm_num
    rw [hf] at hd
    simp only [hq.dvd_mul, or_assoc, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_3, Nat.prime_dvd_prime_iff_eq hq prime_7, Nat.prime_dvd_prime_iff_eq hq prime_11, Nat.prime_dvd_prime_iff_eq hq prime_13, Nat.prime_dvd_prime_iff_eq hq prime_9137] at hd
    rcases hd with h | h | h | h | h | h | h <;> subst q <;> reduce_mod_char <;> decide +kernel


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


lemma no_interior_large_cube {m : ℕ} (hl : 10578455953408 < m)
    (hu : m < 10578455953408^3) : ¬ 10578455953408^7+1 ∣ m^7+1 := by
  exact no_interior_of_four_primes
    prime_1266889762657 prime_28927311337 prime_1994659633 prime_164630467
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    crt_check_large_cube hl hu

lemma cube_large_cube : OMA.S_oeis_a066023.a 10578455953408 = 10578455953408^3 :=
  cube_of_no_interior (by norm_num) (fun _ hl hu => no_interior_large_cube hl hu)
end A066023Investigation
#print axioms A066023Investigation.cube_large_cube
