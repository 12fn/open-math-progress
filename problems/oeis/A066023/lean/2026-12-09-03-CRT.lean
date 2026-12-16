import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A066023Investigation

def residue (p n : ℕ) (i : Fin 7) : ℕ := ( -((- (n : ZMod p))^i.val)).val

/-- A prime factor with nontrivial base residue gives seven explicit residue classes. -/
lemma prime_root_residue {p n m : ℕ} (hp : p.Prime)
    (hnroot : p ∣ n^7+1) (hne : ¬ p ∣ n+1) (hmroot : p ∣ m^7+1) :
    ∃ i : Fin 7, m % p = residue p n i := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hnz := (ZMod.natCast_eq_zero_iff (n^7+1) p).mpr hnroot
  have hmz := (ZMod.natCast_eq_zero_iff (m^7+1) p).mpr hmroot
  push_cast at hnz hmz
  have hnP : (- (n : ZMod p))^7=1 := by linear_combination -hnz
  have hmP : (- (m : ZMod p))^7=1 := by linear_combination -hmz
  have hnNe : (- (n : ZMod p)) ≠ 1 := by
    intro he
    apply hne
    apply (ZMod.natCast_eq_zero_iff (n+1) p).mp
    push_cast
    linear_combination -he
  have hprim : IsPrimitiveRoot (- (n : ZMod p)) 7 :=
    isPrimitiveRoot_of_mem_nthRootsFinset (by norm_num)
      ((Polynomial.mem_nthRootsFinset (by norm_num) 1).2 hnP) hnNe
  obtain ⟨i,hi,he⟩ := hprim.eq_pow_of_pow_eq_one hmP
  refine ⟨⟨i,hi⟩,?_⟩
  have heq : (m : ZMod p) = -((- (n : ZMod p))^i) := by linear_combination he
  have hv := congrArg ZMod.val heq
  simpa [residue] using hv

def tripleCandidate (n p q r : ℕ) (hpq : p.Coprime q) (hpqr : (p*q).Coprime r)
    (i j k : Fin 7) : ℕ :=
  (Nat.chineseRemainder hpqr
    (Nat.chineseRemainder hpq (residue p n i) (residue q n j)).val
    (residue r n k)).val

lemma no_interior_of_three_primes {n p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpD : p ∣ n^7+1) (hqD : q ∣ n^7+1) (hrD : r ∣ n^7+1)
    (hpN : ¬ p ∣ n+1) (hqN : ¬ q ∣ n+1) (hrN : ¬ r ∣ n+1)
    (hpq : p.Coprime q) (hpqr : (p*q).Coprime r)
    (hsize : n^3 ≤ p*q*r)
    (hcheck : ∀ i j k : Fin 7,
      let m := tripleCandidate n p q r hpq hpqr i j k
      n < m → m < n^3 → ¬ n^7+1 ∣ m^7+1)
    {m : ℕ} (hl : n < m) (hu : m < n^3) : ¬ n^7+1 ∣ m^7+1 := by
  intro hd
  obtain ⟨i,hi⟩ := prime_root_residue hp hpD hpN (hpD.trans hd)
  obtain ⟨j,hj⟩ := prime_root_residue hq hqD hqN (hqD.trans hd)
  obtain ⟨k,hk⟩ := prime_root_residue hr hrD hrN (hrD.trans hd)
  have hpi : m ≡ residue p n i [MOD p] := by
    change m%p = residue p n i % p
    rw [← hi,Nat.mod_mod]
  have hqj : m ≡ residue q n j [MOD q] := by
    change m%q = residue q n j % q
    rw [← hj,Nat.mod_mod]
  have hrk : m ≡ residue r n k [MOD r] := by
    change m%r = residue r n k % r
    rw [← hk,Nat.mod_mod]
  have h12 := Nat.chineseRemainder_modEq_unique hpq hpi hqj
  have h123 := Nat.chineseRemainder_modEq_unique hpqr h12 hrk
  have hbound := Nat.chineseRemainder_lt_mul hpqr
    (Nat.chineseRemainder hpq (residue p n i) (residue q n j)).val
    (residue r n k) (mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero
  have he : m = tripleCandidate n p q r hpq hpqr i j k :=
    h123.eq_of_lt_of_lt (hu.trans_le hsize) hbound
  have hc := hcheck i j k
  change n < tripleCandidate n p q r hpq hpqr i j k →
    tripleCandidate n p q r hpq hpqr i j k < n^3 →
    ¬ n^7+1 ∣ (tripleCandidate n p q r hpq hpqr i j k)^7+1 at hc
  rw [← he] at hc
  exact hc hl hu hd

lemma crt_check_21952 : ∀ i j k : Fin 7,
    let m := tripleCandidate 21952 132679 35771 29443 (by norm_num) (by norm_num) i j k
    21952 < m → m < 21952^3 → ¬ 21952^7+1 ∣ m^7+1 := by
  decide +kernel

lemma no_interior_21952 {m : ℕ} (hl : 21952 < m) (hu : m < 21952^3) :
    ¬ 21952^7+1 ∣ m^7+1 := by
  apply no_interior_of_three_primes (p := 132679) (q := 35771) (r := 29443)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) crt_check_21952 hl hu

end A066023Investigation
#print axioms A066023Investigation.no_interior_of_three_primes
#print axioms A066023Investigation.no_interior_21952
