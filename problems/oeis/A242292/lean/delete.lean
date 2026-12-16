import clean
namespace PrimeCollision
open OMA.S_oeis_a242292 Finset PairGrid
variable {n L X M p : ℕ}

def countExcept (m p : ℕ) := ∑ q ∈ (m.primeFactors.erase 2).erase p, m.factorization q

theorem cofactor_product (hx : 0 < X) (hp : p.Prime) :
    cofactor X p = ∏ q ∈ X.primeFactors.erase p, q^X.factorization q := by
  apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _ : 0 < p^X.factorization p)
  rw [show p^X.factorization p*cofactor X p = X from Nat.ordProj_mul_ordCompl_eq_self X p]
  have h := Nat.prod_primeFactors_pow_factorization hx.ne'
  by_cases h1 : p ∈ X.primeFactors
  · rw [← mul_prod_erase _ _ h1] at h
    exact h
  have h2 : ¬p ∣ X := fun hd => h1 (Nat.mem_primeFactors.mpr ⟨hp,hd,hx.ne'⟩)
  rwa [erase_eq_of_notMem h1,Nat.factorization_eq_zero_of_not_dvd h2,pow_zero,one_mul]

theorem cofactor_log (h : Large n L) (hh : Portion n L M X) (hp : p.Prime)
    (hbad : ¬∃ p, Prim n p) :
    Nat.log 2 (cofactor X p) ≤ 2*L*rootWidth n L*countExcept (2^n-n) p := by
  have hz : 0 < 2^n-n := Nat.sub_pos_of_lt Nat.lt_two_pow_self
  have hs : X.primeFactors.erase p ⊆ ((2^n-n).primeFactors.erase 2).erase p := by
    apply erase_subset_erase
    intro q hq
    obtain ⟨hq,hd,_⟩ := Nat.mem_primeFactors.mp hq
    exact mem_erase.mpr ⟨fun hq2 => Nat.prime_two.coprime_iff_not_dvd.mp hh.odd (hq2 ▸ hd),
      Nat.mem_primeFactors.mpr ⟨hq,hd.trans hh.dvd,hz.ne'⟩⟩
  let B := 2*L*rootWidth n L
  have hu : cofactor X p ≤ 2^(B*countExcept (2^n-n) p) := by
    rw [cofactor_product hh.pos hp,pow_mul]
    calc
      _ ≤ ∏ q ∈ X.primeFactors.erase p, (2^B)^(2^n-n).factorization q := by
        apply prod_le_prod'
        intro q hq
        obtain ⟨hq,hd,_⟩ := Nat.mem_primeFactors.mp (mem_erase.mp hq).2
        have hv := (hq.pow_dvd_iff_le_factorization hz.ne').mp ((Nat.ordProj_dvd X q).trans hh.dvd)
        exact (Nat.pow_le_pow_left (hh.limit h hbad hq hd) _).trans
          (Nat.pow_le_pow_right (by positivity) hv)
      _ = (2^B)^(∑ q ∈ X.primeFactors.erase p, (2^n-n).factorization q) := prod_pow_eq_pow_sum _ _ _
      _ ≤ _ := Nat.pow_le_pow_right (by positivity) (sum_le_sum_of_subset hs)
  have hx : 0 < cofactor X p := Nat.pos_of_mul_pos_left
    ((Nat.ordProj_mul_ordCompl_eq_self X p).trans_gt hh.pos)
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ((Nat.pow_log_le_self _ hx.ne').trans hu)

theorem residual_count (h : Large n L) (hp : p.Prime) (hbad : ¬∃ p, Prim n p) :
    n < L^26*(2*L*rootWidth n L*countExcept (2^n-n) p+1) := by
  obtain ⟨M,X,hh⟩ := h.portion
  exact (hh.excess h hbad hp).trans_le
    (Nat.mul_le_mul_left _ (Nat.succ_le_succ (cofactor_log h hh hp hbad)))

theorem residual_square (h : Large n L) (hp : p.Prime) (hbad : ¬∃ p, Prim n p) :
    n < 64*L^53*(countExcept (2^n-n) p)^2 := by
  have hu := residual_count h hp hbad
  have h1 := h.lower (by decide : 26 ≤ 63)
  have h2 := (root_params h).2.2.2
  let c := countExcept (2^n-n) p
  let r := rootWidth n L
  have h3 : n < 4*L^27*r*c := by
    change n < L^26*(2*L*r*c+1) at hu
    nlinarith only [hu,h1]
  have h4 := Nat.pow_lt_pow_left h3 (by decide : (2:ℕ) ≠ 0)
  have h5 := Nat.mul_le_mul_left (16*L^53*c^2) h2
  change 16*L^53*c^2*(L*r^2) ≤ _ at h5
  apply Nat.lt_of_mul_lt_mul_left (a := n)
  change n*n < n*(64*L^53*c^2)
  nlinarith only [h4,h5]

set_option exponentiation.threshold 2048 in
theorem primitive_after_deletion (hn : 2^1024 ≤ n) (hp : p.Prime)
    (hc : 64*(Nat.log 2 n+1)^53*(countExcept (2^n-n) p)^2 ≤ n) :
    ∃ q, Prim n q := by
  have hn' : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hl := Nat.le_log_of_pow_le (by decide : 1 < 2) hn
  have h : Large n (Nat.log 2 n+1) := ⟨by omega,(log_sixtyfour hl).trans
    (Nat.pow_log_le_self _ hn'.ne'),(Nat.lt_pow_succ_log_self (by decide) _).le⟩
  exact by_contra fun hb => (residual_square h hp hb).not_ge hc

#print axioms primitive_after_deletion
end PrimeCollision
