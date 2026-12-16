import single
import pairSize
namespace PrimeCollision.PairGrid
open OMA.S_oeis_a242292 Finset
variable {n k L t l h d e g p q v w N M E F C : ℕ}

def shift (n : ℕ) := n - n.factorization 2
def rest (n : ℕ) := n / 2^n.factorization 2

theorem split_two (n : ℕ) : 2^n.factorization 2 * rest n = n :=
  Nat.ordProj_mul_ordCompl_eq_self n 2

theorem rest_le (n : ℕ) : rest n ≤ n := Nat.div_le_self _ _

theorem rest_pos (hn : 0 < n) : 0 < rest n :=
  Nat.pos_of_mul_pos_left ((split_two n).symm ▸ hn : 0 < 2^n.factorization 2 * rest n)

theorem two_lt (hn : 0 < n) : n.factorization 2 < n := by
  exact (show n.factorization 2 < 2^n.factorization 2 from Nat.lt_two_pow_self).trans_le
    (Nat.le_of_dvd hn (Nat.ordProj_dvd n 2))

theorem split_sub (hn : 0 < n) :
    2^n-n = 2^n.factorization 2 * (2^shift n - rest n) := by
  rw [Nat.mul_sub,split_two,← pow_add,shift,Nat.add_sub_of_le (two_lt hn).le]

theorem rest_lt (hn : 0 < n) : rest n < 2^shift n := by
  have h : 0 < 2^n-n := Nat.sub_pos_of_lt Nat.lt_two_pow_self
  rw [split_sub hn] at h
  exact Nat.lt_of_sub_pos (Nat.pos_of_mul_pos_left h)

theorem rest_coprime (hn : 0 < n) : Nat.Coprime 2 (2^shift n - rest n) := by
  apply Nat.prime_two.coprime_iff_not_dvd.mpr
  have hd : 2 ∣ 2^shift n := dvd_pow_self 2 (Nat.sub_pos_of_lt (two_lt hn)).ne'
  rw [Nat.dvd_sub_iff_right (rest_lt hn).le hd]
  exact Nat.prime_two.coprime_iff_not_dvd.mp (Nat.coprime_ordCompl Nat.prime_two hn.ne')

theorem sub_factor_two (hn : 0 < n) : (2^n-n).factorization 2 = n.factorization 2 := by
  rw [split_sub hn,Nat.factorization_mul (by positivity) (Nat.sub_pos_of_lt (rest_lt hn)).ne',
    Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd
      (Nat.prime_two.coprime_iff_not_dvd.mp (rest_coprime hn)),add_zero,
    Nat.factorization_pow,Finsupp.smul_apply,Nat.prime_two.factorization_self,smul_eq_mul,mul_one]

theorem prime_odd (hp : p.Prime) (hp2 : p ≠ 2) : Nat.Coprime 2 p :=
  Nat.prime_two.coprime_iff_not_dvd.mpr
    (fun h => hp2 ((hp.dvd_iff_eq (by decide : 2 ≠ 1)).mp h))

theorem odd_split {z : ℕ} (hz : 0 < z) (hpq : p ≠ q)
    (he : z.primeFactors.erase 2 = {p,q}) :
    z = 2^z.factorization 2 * (p^z.factorization p * q^z.factorization q) := by
  have h := Nat.prod_primeFactors_pow_factorization hz.ne'
  by_cases h2 : 2 ∈ z.primeFactors
  · rw [← mul_prod_erase _ _ h2,he,prod_insert (by simpa using hpq),prod_singleton] at h
    exact h
  have h0 : z.factorization 2 = 0 := by
    by_contra hn
    exact h2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
      (Nat.prime_two.dvd_iff_one_le_factorization hz.ne').mpr (by omega),hz.ne'⟩)
  rw [erase_eq_of_notMem h2] at he
  rw [he,prod_insert (by simpa using hpq),prod_singleton] at h
  rwa [h0,pow_zero,one_mul]

theorem reduced (hn : 0 < n) (he : l*k = t*n+h)
    (hpow : k^l = 2^h*n^t) :
    l*shift k = t*shift n ∧ rest k ^ l = rest n ^ t := by
  have h2 := congrArg (fun x : ℕ => x.factorization 2) hpow
  simp only [Nat.factorization_mul (by positivity : (2:ℕ)^h ≠ 0) (by positivity : n^t ≠ 0),
    Finsupp.add_apply,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,
    Nat.prime_two.factorization_self,mul_one] at h2
  constructor
  · rw [shift,shift,Nat.mul_sub,Nat.mul_sub,he,h2]
    omega
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^(l*k.factorization 2))
  calc
    _ = k^l := by rw [mul_comm l,pow_mul,← mul_pow,split_two]
    _ = 2^h*n^t := hpow
    _ = _ := by
      rw [h2,pow_add,mul_assoc,mul_comm t,pow_mul,← mul_pow,split_two]

theorem common_base (ht : 0 < t) (htl : t < l) (hL : l ≤ L)
    (h : l*M = t*N) (he : F^l = E^t) :
    ∃ g C d e : ℕ, 0 < e ∧ e < d ∧ d ≤ L ∧ d.Coprime e ∧
      N = g*d ∧ M = g*e ∧ E = C^d ∧ F = C^e := by
  let r := Nat.gcd l t
  let d := l/r
  let e := t/r
  have hl := ht.trans htl
  have hr : 0 < r := Nat.gcd_pos_of_pos_left _ hl
  have hd : d*r = l := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have he' : e*r = t := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hc : d.Coprime e := Nat.gcd_div_gcd_div_gcd_of_pos_left hl
  obtain ⟨C,hf,hc'⟩ := Nat.exists_eq_pow_of_pow_eq_pow (Or.inl hl.ne') he
  have hdm : d*M = e*N := by
    apply Nat.eq_of_mul_eq_mul_right hr
    rw [mul_right_comm,hd,mul_right_comm e,he',h]
  have hdv := hc.dvd_of_dvd_mul_left (show d ∣ e*N by rw [← hdm]; exact dvd_mul_right _ _)
  obtain ⟨g,hg⟩ := hdv
  have hm : M = g*e := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mul_pos_right (hd.trans_gt hl))
    rw [hdm,hg]; ring
  exact ⟨g,C,d,e,Nat.pos_of_mul_pos_right (he'.trans_gt ht),
    Nat.lt_of_mul_lt_mul_right (hd ▸ he'.trans_lt htl : e*r < d*r),
    (Nat.div_le_self l r).trans hL,hc,hg.trans (mul_comm _ _),hm,hc',hf⟩

theorem common_divisor {A B R : ℕ} (hA : A.Coprime R) (hle : B ≤ A)
    (hc : d.Coprime e) (hd : R ∣ A^d - B^d) (he : R ∣ A^e - B^e) :
    R ∣ A-B := by
  let u := ZMod.unitOfCoprime A hA
  let x := (B:ZMod R) * ↑u⁻¹
  have hu : (u : ZMod R) = A := ZMod.coe_unitOfCoprime _ _
  have heq {j : ℕ} (hj : R ∣ A^j - B^j) : x^j = 1 := by
    have hf := (ZMod.natCast_eq_natCast_iff _ _ _).mpr
      ((Nat.modEq_iff_dvd' (Nat.pow_le_pow_left hle j)).mpr hj)
    rw [Nat.cast_pow,Nat.cast_pow] at hf
    unfold x
    rw [mul_pow,hf,← hu,← mul_pow,
      Units.mul_inv,one_pow]
  have hx := (pow_eq_one_iff_of_coprime hc).mp ⟨heq hd,heq he⟩
  apply (Nat.modEq_iff_dvd' hle).mp
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  have hf := congrArg (fun y : ZMod R => y*u) hx
  rw [← hu]
  simpa [x,mul_assoc] using hf

theorem quotient_power {A B R : ℕ} (hp : p.Prime) (hc : A.Coprime R)
    (hle : B < A) (hde : d.Coprime e) (he : R ∣ A^e-B^e)
    (h : A^d-B^d = p^v*R) (hr : 0 < R) :
    ∃ j ≤ v, (A-B)*p^j = A^d-B^d := by
  obtain ⟨x,hx⟩ := Nat.sub_dvd_pow_sub_pow A B d
  obtain ⟨y,hy⟩ := common_divisor hc hle.le hde (h.symm ▸ dvd_mul_left R (p^v)) he
  have hv : x ∣ p^v := by
    refine ⟨y,?_⟩
    apply Nat.eq_of_mul_eq_mul_right hr
    rw [← h,hx,hy]; ring
  obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow hp).mp hv
  exact ⟨j,hj,hx.symm⟩

theorem normalized_relation (hr : Related n k) (hpow : ¬∃ j : ℕ, n = 2^j)
    (hn : n ≤ 2^L) :
    ∃ t l h : ℕ, 0 < t ∧ t < l ∧ l ≤ L ∧ 0 < h ∧
      l*k = t*n+h ∧ k^l = 2^h*n^t := by
  have hn' : 0 < n := by have := hr.1; have := hr.2.1; omega
  obtain ⟨q,hq,hq2,hd⟩ : ∃ q : ℕ, q.Prime ∧ ¬q ∣ 2 ∧ q ∣ n := by
    by_contra! h
    refine hpow ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hn'.ne' ?_⟩
    intro q hq hd
    exact ((Nat.prime_two.dvd_iff_eq hq.ne_one).mp (by by_contra hh; exact h q hq hh hd)).symm
  obtain ⟨ht,htl,h,hh,h1,h2⟩ := normalize_relation hr hq hq2 hd
  exact ⟨_,_,h,ht,htl,factor_bound hn' hq (hn.trans (Nat.pow_le_pow_left hq.two_le _)),hh,h1,h2⟩

theorem exception_power (hp : p.Prime) (hq : q.Prime) (hq2 : q ≠ 2)
    (hn : n ≤ 2^L) (hr : Related n k) (hpow : ¬∃ j : ℕ, n = 2^j)
    (h : 2^shift n - rest n = p^v*q^w) (hd : q^w ∣ 2^k-k) :
    ∃ g C d j : ℕ, 2 ≤ d ∧ d ≤ L ∧ shift n = g*d ∧ rest n = C^d ∧
      C < 2^g ∧ j ≤ v ∧ (2^g-C)*p^j = 2^shift n - rest n := by
  obtain ⟨t,l,h',ht,htl,hl,_,he,hp'⟩ := normalized_relation hr hpow hn
  have hk : 0 < k := by have := hr.1; omega
  have hn' := hk.trans hr.2.1
  obtain ⟨h1,h2⟩ := reduced hn' he hp'
  obtain ⟨g,C,d,e,he',hed,hd',hc,hN,hM,hE,hF⟩ := common_base ht htl hl h1 h2
  have hqr := (prime_odd hq hq2).pow_right w
  rw [split_sub hk] at hd
  have hdv := (hqr.symm.pow_right _).dvd_of_dvd_mul_left hd
  rw [hM,hF,pow_mul] at hdv
  have hcn : C < 2^g := by
    have ht' := rest_lt hn'
    rw [hE,hN,pow_mul] at ht'
    exact Nat.lt_of_not_ge fun hge => ht'.not_ge (Nat.pow_le_pow_left hge _)
  rw [hN,hE,pow_mul] at h
  obtain ⟨j,hj,hj'⟩ := quotient_power hp (hqr.pow_left g) hcn hc hdv h (pow_pos hq.pos w)
  exact ⟨g,C,d,j,by omega,hd',hN,hE,hcn,hj,by rw [hN,hE,pow_mul,hj']⟩

end PrimeCollision.PairGrid
