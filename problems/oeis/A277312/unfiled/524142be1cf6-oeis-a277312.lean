import OMAStatements.S_oeis_a277312

-- Problem: A277312: Smallest k such that k - lambda(k) = prime(n), where lambda(k) = A002322(k).

namespace OMA.A277312

open ArithmeticFunction Finset Filter Topology OMA.S_oeis_a277312

lemma lam_prime {q : ℕ} (hq : q.Prime) (ho : q ≠ 2) :
    carmichael q = q - 1 := by
  simpa [Nat.totient_prime hq] using carmichael_pow_of_prime_ne_two 1 hq ho

noncomputable def mass (S : Finset ℕ) : ℝ := ∑ n ∈ S, 1 / (n : ℝ)

lemma lam_pos {n : ℕ} (hn : 0 < n) : 0 < carmichael n := by
  let _ : NeZero n := ⟨hn.ne'⟩
  rw [carmichael_eq_exponent']
  exact Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite

lemma lam_lt {n : ℕ} (hn : 1 < n) : carmichael n < n :=
  (Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) (carmichael_dvd_totient n)).trans_lt
    (Nat.totient_lt n hn)

lemma lam_even {n : ℕ} (hn : 2 < n) : 2 ∣ carmichael n := by
  by_contra he
  have ho : Odd (carmichael n) := Nat.odd_iff.mpr (by omega)
  have hu := pow_carmichael (-1 : (ZMod n)ˣ)
  rw [ho.neg_one_pow] at hu
  have hz : (-1 : ZMod n) = 1 := by simpa using congrArg Units.val hu
  have hz' : ((2:ℕ) : ZMod n) = 0 := by push_cast; linear_combination -hz
  have hd := (ZMod.natCast_eq_zero_iff ..).mp hz'
  exact (not_le.mpr hn) (Nat.le_of_dvd (by decide) hd)

lemma odd_prime_sq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    carmichael (p^2) = p*(p-1) := by
  rw [carmichael_pow_of_prime_ne_two _ hp hp2, Nat.totient_prime_pow hp (by decide)]
  simp

lemma witness_shape {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : k < p^2) (he : k - carmichael k = p) :
    p < k ∧ Odd k ∧ Squarefree k ∧ ¬ k.Prime := by
  have hp' := hp.two_le
  have hk' : 2 < k := by omega
  have hl := lam_pos (show 0 < k by omega)
  have heven := lam_even hk'
  have hop := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have ho : Odd k := Nat.odd_iff.mpr (by omega)
  refine ⟨by omega, ho, Nat.squarefree_iff_prime_squarefree.mpr ?_, ?_⟩
  · intro q hq hqk
    have hd : q ∣ k := (dvd_mul_right q q).trans hqk
    have hq2 : q ≠ 2 := by rintro rfl; omega
    have hd' : q ∣ carmichael k := by
      rw [← sq] at hqk
      apply dvd_trans _ (carmichael_dvd hqk)
      rw [odd_prime_sq hq hq2]
      exact dvd_mul_right ..
    have eq := (Nat.prime_dvd_prime_iff_eq hq hp).mp
      (show q ∣ p from he ▸ Nat.dvd_sub hd hd')
    subst q
    exact (not_le.mpr hk) (Nat.le_of_dvd (by omega) (by rwa [sq]))
  · intro hpr
    rw [lam_prime hpr (by omega)] at he
    omega

lemma cofactor {m q : ℕ} (hm : 2 < m) (hq : q.Prime) (ho : q ≠ 2)
    (hc : m.Coprime q) :
    ∃ h : ℕ, 0 < h ∧ 2*h ≤ carmichael m ∧ carmichael (m*q) = h*(q-1) := by
  have hq' : 0 < q-1 := by have := hq.two_le; omega
  have hq'' := Nat.odd_iff.mp (hq.odd_of_ne_two ho)
  have hg : 2 ∣ Nat.gcd (carmichael m) (q-1) := Nat.dvd_gcd (lam_even hm) (by omega)
  have hgp : 0 < Nat.gcd (carmichael m) (q-1) := Nat.gcd_pos_of_pos_right _ hq'
  obtain ⟨h,he⟩ := Nat.dvd_lcm_right (carmichael m) (q-1)
  have h1 : 0 < h := by
    have hl := Nat.lcm_pos (lam_pos (show 0 < m by omega)) hq'
    rw [he] at hl
    exact Nat.pos_of_mul_pos_left hl
  refine ⟨h,h1,?_,?_⟩
  · have ht := Nat.gcd_mul_lcm (carmichael m) (q-1)
    rw [he, mul_comm (q-1), ← mul_assoc] at ht
    rw [← Nat.eq_of_mul_eq_mul_right hq' ht]
    exact Nat.mul_le_mul_right _ (Nat.le_of_dvd hgp hg)
  · rw [carmichael_mul hc, lam_prime hq ho, he, mul_comm]

lemma factor_composite {k : ℕ} (hk : 2 < k) (ho : Odd k) (hn : ¬ k.Prime) :
    ∃ m q : ℕ, 2 < m ∧ q.Prime ∧ q ≠ 2 ∧ k = m*q := by
  obtain ⟨q,hq,m,he⟩ := Nat.exists_prime_and_dvd (show k ≠ 1 by omega)
  rw [mul_comm] at he
  have hqo : q ≠ 2 := by rintro rfl; rw [Nat.odd_iff] at ho; omega
  have hm : 2 < m := by
    by_contra! ht
    interval_cases m
    · simp at he; omega
    · simp at he; exact hn (he.symm ▸ hq)
    · rw [Nat.odd_iff] at ho; omega
  exact ⟨m,q,hm,hq,hqo,he⟩

lemma two_lam_lt {k : ℕ} (hk : 2 < k) (ho : Odd k) (hs : Squarefree k)
    (hn : ¬ k.Prime) : 2*carmichael k < k := by
  obtain ⟨m,q,hm,hq,hq2,rfl⟩ := factor_composite hk ho hn
  obtain ⟨h,hh,hb,he⟩ := cofactor hm hq hq2 (Nat.coprime_of_squarefree_mul hs)
  have hlt := hb.trans_lt (lam_lt (by omega))
  rw [he, ← mul_assoc]
  exact Nat.mul_lt_mul_of_lt_of_le hlt (Nat.sub_le ..) (by have := hq.two_le; omega)

lemma square_solution {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) :
    p^2 - carmichael (p^2) = p := by
  rw [odd_prime_sq hp ho, Nat.mul_sub, mul_one, sq]
  exact Nat.sub_sub_self (Nat.le_mul_of_pos_right _ hp.pos)

lemma index_of_clean {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hn : ∀ k < p^2, k - carmichael k ≠ p) :
    p ∈ prime '' {n : ℕ | 1 ≤ n ∧ a n = prime n ^ 2} := by
  let n := Nat.count Nat.Prime p + 1
  have hn' : prime n = p := by simpa [prime, n] using Nat.nth_count hp
  refine ⟨n,⟨by unfold n; omega,?_⟩,hn'⟩
  unfold a
  rw [hn']
  let S := {k : ℕ | k - carmichael k = p}
  have ht : p^2 ∈ S := square_solution hp hp2
  exact le_antisymm (Nat.sInf_le ht) (le_of_not_gt fun h =>
    hn (sInf S) h (Nat.sInf_mem ⟨p^2,ht⟩))

end OMA.A277312
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c660daf760d1c8aed5f8ff31efbf604df996df5e/proofs/oeis-a301587.R1.H2.lean#L16-L1662
section
open Finset ArithmeticFunction Filter Asymptotics
open scoped Topology
namespace OMA.TotientPrimePairs
theorem sum_inv_sq_Icc_le {Y X : ℕ} (hY : 2 ≤ Y) :
    (∑ p ∈ Icc Y X, (1 : ℝ) / (p*p)) ≤ 1 / ((Y : ℝ)-1) := by
  by_cases hYX : Y ≤ X
  · calc
      _ ≤ ∑ p ∈ Icc Y X, ((1 : ℝ) / ((p : ℝ)-1) - (1 : ℝ) / p) := by
        apply Finset.sum_le_sum
        intro p hp
        have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hY.trans (Finset.mem_Icc.mp hp).1
        have hp0 : 0 < (p : ℝ) := by linarith
        have hp1 : 0 < (p : ℝ)-1 := by linarith
        field_simp [hp0.ne',hp1.ne']
        nlinarith
      _ = (1 : ℝ) / ((Y : ℝ)-1) - (1 : ℝ) / X := by
        have hYX' : X = Y + (X-Y) := by omega
        rw [hYX']
        clear hYX hYX'
        induction (X-Y) with
        | zero => simp
        | succ k ih =>
          rw [← Nat.add_assoc, Finset.sum_Icc_succ_top (by omega), ih]
          push_cast
          have h : (Y : ℝ) + k + 1 - 1 = Y + k := by ring
          rw [h]
          ring
      _ ≤ _ := sub_le_self _ (by positivity)
  · rw [Finset.Icc_eq_empty_of_lt (lt_of_not_ge hYX), Finset.sum_empty]
    have h : (2 : ℝ) ≤ Y := by exact_mod_cast hY
    exact div_nonneg zero_le_one (by linarith)

end OMA.TotientPrimePairs
open Finset Real Filter
open scoped Topology

namespace OMA.TotientPrimePairs

theorem factorial_factorization_ge_div (N p : ℕ) (hp : p.Prime) :
    N / p ≤ N.factorial.factorization p := by
  rw [Nat.factorization_factorial hp (b := Nat.log p N + 2) (by omega)]
  have h1 : 1 ∈ Ico 1 (Nat.log p N + 2) := by simp
  simpa only [pow_one] using
    (Finset.single_le_sum (f := fun i => N / p ^ i) (fun _ _ => Nat.zero_le _) h1)

theorem factorial_factorization_log (N : ℕ) :
    Real.log (N.factorial : ℝ) =
      ∑ p ∈ Nat.primesLE N, (N.factorial.factorization p : ℝ) * Real.log (p : ℝ) := by
  nth_rw 1 [← Nat.prod_factorization_pow_eq_self (Nat.factorial_ne_zero N)]
  rw [Finsupp.prod, Nat.support_factorization, Nat.cast_prod, Real.log_prod]
  · simp only [Nat.cast_pow, Real.log_pow]
    refine Finset.sum_subset ?_ ?_
    · intro p hp
      have hprime := Nat.prime_of_mem_primeFactors hp
      rw [Nat.mem_primesLE]
      refine ⟨le_of_not_gt (fun h => ?_), hprime⟩
      have hn : p ∈ N.factorial.factorization.support := by
        rwa [Nat.support_factorization]
      rw [Finsupp.mem_support_iff] at hn
      exact hn (Nat.factorization_factorial_eq_zero_of_lt h)
    · intro p hp h
      rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at h
      simp [h]
  · intro p hp
    simp only [Nat.cast_pow, ne_eq]
    exact pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)

theorem sum_log_prime_div_le (N : ℕ) :
    (∑ p ∈ Nat.primesLE N, Real.log (p : ℝ) / p) ≤ 2 * Real.log N := by
  by_cases hN : 0 < N
  · have hnr : 0 < (N : ℝ) := by exact_mod_cast hN
    have hlogfac : Real.log (N.factorial : ℝ) ≤ N * Real.log N := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow N)
    rw [factorial_factorization_log] at hlogfac
    have hsum : (N : ℝ) * (∑ p ∈ Nat.primesLE N, Real.log (p : ℝ) / p) ≤
        2 * ∑ p ∈ Nat.primesLE N, (N.factorial.factorization p : ℝ) * Real.log (p : ℝ) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hpN, hprime⟩ := Nat.mem_primesLE.mp hp
      have hpR : 0 < (p : ℝ) := by exact_mod_cast hprime.pos
      have hq : 1 ≤ N / p := (Nat.le_div_iff_mul_le hprime.pos).mpr (by simpa)
      have hqN : N < p * (N / p + 1) := by
        simpa [Nat.mul_comm] using (Nat.div_lt_iff_lt_mul hprime.pos).mp
          (Nat.lt_succ_self (N / p))
      have hqR : (1 : ℝ) ≤ (N / p : ℕ) := by exact_mod_cast hq
      have hqNR : (N : ℝ) < (p : ℝ) * ((N / p : ℕ) + 1) := by exact_mod_cast hqN
      have hfrac : (N : ℝ) / p ≤ 2 * (N / p : ℕ) := by
        apply (div_le_iff₀ hpR).mpr
        nlinarith
      have hf : ((N / p : ℕ) : ℝ) ≤ N.factorial.factorization p := by
        exact_mod_cast factorial_factorization_ge_div N p hprime
      have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hprime.one_lt.le)
      calc
        _ = ((N : ℝ) / p) * Real.log p := by ring
        _ ≤ (2 * (N / p : ℕ)) * Real.log p :=
          mul_le_mul_of_nonneg_right hfrac hlogp
        _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hf hlogp]
    apply (mul_le_mul_iff_right₀ hnr).mp
    nlinarith only [hsum,hlogfac]
  · have : N = 0 := by omega
    subst N
    simp

end OMA.TotientPrimePairs
section

open Finset Real Filter Set
open scoped Topology

namespace OMA.TotientPrimePairs

noncomputable def natRpowHom (s : ℝ) : ℕ →* ℝ where
  toFun n := (n : ℝ) ^ s
  map_one' := by simp
  map_mul' a b := by
    rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b)]

theorem tsum_nat_rpow_le {s : ℝ} (hs : s < -1) :
    (∑' n : ℕ, (n : ℝ) ^ s) ≤ 1 + 1 / (-s - 1) := by
  have hsum : Summable (fun n : ℕ => (n : ℝ) ^ s) := Real.summable_nat_rpow.2 hs
  rw [hsum.tsum_eq_zero_add]
  have hsplit := (hsum.comp_injective Nat.succ_injective).tsum_eq_zero_add
  change (∑' b : ℕ, ((b+1 : ℕ) : ℝ) ^ s) = _ at hsplit
  rw [hsplit]
  have ha : AntitoneOn (fun x : ℝ => x ^ s) (Set.Ici (1 : ℝ)) := by
    intro a ha b hb hab
    apply Real.rpow_le_rpow_of_nonpos (by linarith [show 1 ≤ a from ha]) hab
    linarith
  have hInt := AntitoneOn.tsum_comp_add_le_integral (f := fun x : ℝ => x ^ s) 1
    (by exact_mod_cast ha) (integrableOn_Ioi_rpow_of_lt hs (by norm_num))
    (fun x hx => Real.rpow_nonneg (by
      have hx' : (1 : ℝ) < x := by exact_mod_cast hx
      linarith) s)
  norm_num only [Nat.cast_one] at hInt
  rw [integral_Ioi_rpow_of_lt hs zero_lt_one] at hInt
  simp only [Real.one_rpow, Nat.cast_zero, Real.zero_rpow (by linarith : s ≠ 0),
    zero_add] at *
  have hh : -1 / (s + 1) = 1 / (-s - 1) := by
    rw [show -s - 1 = -(s + 1) by ring, div_neg, neg_div]
  rw [hh] at hInt
  have h1 : ((fun n : ℕ => (n : ℝ) ^ s) ∘ Nat.succ) 0 = 1 := by simp
  rw [h1]
  exact add_le_add le_rfl hInt

theorem prod_inv_one_sub_rpow_le {s : ℝ} (hs : s < -1) (V : ℕ) :
    (∏ p ∈ Nat.primesLE V, (1 - (p : ℝ) ^ s)⁻¹) ≤ 1 + 1 / (-s - 1) := by
  have hsum : Summable (natRpowHom s) := Real.summable_nat_rpow.2 hs
  have he := EulerProduct.prod_filter_prime_geometric_eq_tsum_factoredNumbers hsum (Nat.primesLE V)
  simp only [Finset.filter_eq_self.mpr (fun p hp => (Nat.mem_primesLE.mp hp).2)] at he
  unfold natRpowHom at he
  calc
    _ = ∑' n : Nat.factoredNumbers (Nat.primesLE V), (n.1 : ℝ) ^ s := by
      simpa [one_div] using he
    _ ≤ ∑' n : ℕ, (n : ℝ) ^ s := by
      exact Summable.tsum_subtype_le (fun n : ℕ => (n : ℝ) ^ s)
        (Nat.factoredNumbers (Nat.primesLE V))
        (fun n => Real.rpow_nonneg (Nat.cast_nonneg n) s) hsum
    _ ≤ _ := tsum_nat_rpow_le hs

end OMA.TotientPrimePairs
end

namespace OMA.TotientPrimePairs

theorem inv_euler_at_one_le_shift {t p : ℝ} (ht : 0 ≤ t) (hp : 2 ≤ p) :
    (1 - p⁻¹)⁻¹ ≤ (1 - p ^ (-(1+t)))⁻¹ * Real.exp (2 * t * (Real.log p / p)) := by
  have hp0 : 0 < p := by linarith
  have hl := Real.log_nonneg (show 1 ≤ p by linarith)
  have hq0 : 0 ≤ p⁻¹ := by positivity
  have hq : p⁻¹ ≤ 1/2 := by
    rw [inv_eq_one_div]; gcongr
  let a := t * Real.log p
  have ha : 0 ≤ a := mul_nonneg ht hl
  have hdef : p ^ (-(1+t)) = p⁻¹ * Real.exp (-a) := by
    rw [show -(1+t) = -1 + -t by ring, Real.rpow_add hp0, Real.rpow_neg_one,
      Real.rpow_def_of_pos hp0]
    congr 2
    dsimp [a]
    ring
  have hleft : 0 < 1 - p⁻¹ := by linarith
  have hright : 0 < 1 - p ^ (-(1+t)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith))
  rw [inv_eq_one_div (1-p⁻¹), inv_eq_one_div (1-p ^ (-(1+t))), div_mul_eq_mul_div, one_mul]
  apply (div_le_div_iff₀ hleft hright).mpr
  rw [hdef, one_mul]
  have h1 := Real.add_one_le_exp (-a)
  have h2 : p⁻¹ * (1 - Real.exp (-a)) ≤ p⁻¹ * a :=
    mul_le_mul_of_nonneg_left (by linarith) hq0
  have h3 : p⁻¹ * a ≤ (1-p⁻¹) * (2 * a * p⁻¹) := by
    have ha' : 0 ≤ a * p⁻¹ := mul_nonneg ha hq0
    nlinarith only [mul_nonneg (show 0 ≤ 1-2*p⁻¹ by linarith) ha']
  have h4 : 2 * a * p⁻¹ = 2 * t * (Real.log p / p) := by
    dsimp [a]
    ring
  rw [← h4]
  have h5 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2*a*p⁻¹)) hleft.le
  nlinarith only [h2,h3,h5]

theorem primeEulerProduct_le {V : ℕ} (hV : 2 ≤ V) :
    (∏ p ∈ Nat.primesLE V, (1 - (p : ℝ)⁻¹)⁻¹) ≤ Real.exp 4 * (1 + Real.log V) := by
  let t := (Real.log V)⁻¹
  have hV' : (1 : ℝ) < V := by exact_mod_cast hV
  have hlog := Real.log_pos hV'
  have ht : 0 < t := by positivity
  have hterm (p : ℕ) (hp : p ∈ Nat.primesLE V) :
      (1 - (p : ℝ)⁻¹)⁻¹ ≤
        (1 - (p : ℝ) ^ (-(1+t)))⁻¹ * Real.exp (2*t*(Real.log p / p)) :=
    inv_euler_at_one_le_shift ht.le (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le)
  have hnon (p : ℕ) (hp : p ∈ Nat.primesLE V) : 0 ≤ (1 - (p : ℝ)⁻¹)⁻¹ :=
    inv_nonneg.mpr (sub_nonneg.mpr (inv_le_one_of_one_le₀
      (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt.le)))
  have hc := Finset.prod_le_prod hnon hterm
  rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum] at hc
  have hsum : 2*t*(∑ p ∈ Nat.primesLE V, Real.log p / p) ≤ 4 := by
    calc
      _ ≤ 2*t*(2*Real.log V) := mul_le_mul_of_nonneg_left
        (sum_log_prime_div_le V) (by positivity)
      _ = 4 := by dsimp [t]; field_simp; norm_num
  have heuler := prod_inv_one_sub_rpow_le (s := -(1+t)) (by linarith) V
  have ht' : - -(1+t) - 1 = t := by ring
  rw [ht'] at heuler
  have hlogt : 1 / t = Real.log V := by simp [t]
  rw [hlogt] at heuler
  exact hc.trans (by
    rw [mul_comm (Real.exp 4)]
    exact mul_le_mul heuler (Real.exp_le_exp.mpr hsum) (Real.exp_pos _).le (by positivity))

end OMA.TotientPrimePairs

namespace OMA.TotientPrimePairs

open Finset Real

theorem primeEulerProduct_ge (V : ℕ) :
    Real.log (V : ℝ) ≤ ∏ p ∈ Nat.primesLE V, (1 - (p : ℝ)⁻¹)⁻¹ := by
  have hgeom {p : ℕ} (hp : p.Prime) : ‖natRpowHom (-1) p‖ < 1 := by
    change ‖(p : ℝ) ^ (-1 : ℝ)‖ < 1
    rw [Real.rpow_neg_one, Real.norm_of_nonneg (by positivity)]
    apply inv_lt_one_of_one_lt₀
    exact_mod_cast hp.one_lt
  have hsum := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    hgeom (Nat.primesLE V)).2
  simp only [Finset.filter_eq_self.mpr (fun p hp => (Nat.mem_primesLE.mp hp).2)] at hsum
  have hT (n : ℕ) (hn : n ∈ Icc 1 V) : n ∈ Nat.factoredNumbers (Nat.primesLE V) := by
    obtain ⟨ha,hb⟩ := Finset.mem_Icc.mp hn
    apply Nat.mem_factoredNumbers_of_primeFactors_subset (by omega)
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primeFactors hp).trans hb,
      Nat.prime_of_mem_primeFactors hp⟩
  let I : (↥(Icc 1 V) : Type) → Nat.factoredNumbers (Nat.primesLE V) :=
    fun i => ⟨i.1,hT i.1 i.2⟩
  have hi : Function.Injective I := fun x y h => Subtype.ext (congrArg (fun a : Nat.factoredNumbers (Nat.primesLE V) => a.1) h)
  have hpart : (∑ n ∈ Icc 1 V, (n : ℝ)⁻¹) ≤
      ∏ p ∈ Nat.primesLE V, (1 - (p : ℝ)⁻¹)⁻¹ := by
    have hbound := hsum.summable.sum_le_tsum
      (Finset.univ.map ⟨I,hi⟩) (fun n _ => by change 0 ≤ (n.1 : ℝ)^(-1:ℝ); positivity)
    rw [hsum.tsum_eq, Finset.sum_map] at hbound
    change (∑ i : (Icc 1 V), ((i.1 : ℕ) : ℝ)^(-1:ℝ)) ≤
      ∏ p ∈ Nat.primesLE V, (1 - (p : ℝ)^(-1:ℝ))⁻¹ at hbound
    simp only [Real.rpow_neg_one] at hbound
    rw [← Finset.sum_attach (s := Icc 1 V) (fun n => (n : ℝ)⁻¹)]
    exact hbound
  apply le_trans _ hpart
  have hlog := log_add_one_le_harmonic V
  rw [harmonic_eq_sum_Icc] at hlog
  push_cast at hlog
  by_cases hV : V = 0
  · simp [hV]
  · refine (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hV) (by norm_cast; omega)).trans hlog

end OMA.TotientPrimePairs

/-
Copyright (c) 2023 Arend Mellendijk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Arend Mellendijk

! This file was ported from Lean 3 source module aux_results
-/
section
noncomputable section

open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.omega

open Nat ArithmeticFunction Finset

namespace Aux
theorem sum_over_dvd_ite {α : Type _} [Ring α] {P : ℕ} (hP : P ≠ 0) {n : ℕ} (hn : n ∣ P)
    {f : ℕ → α} : ∑ d ∈ n.divisors, f d = ∑ d ∈ P.divisors, if d ∣ n then f d else 0 :=
  by
  rw [←Finset.sum_filter, Nat.divisors_filter_dvd_of_dvd hP hn]

theorem moebius_inv_dvd_lower_bound (l m : ℕ) (hm : Squarefree m) :
    (∑ d ∈ m.divisors, if l ∣ d then (μ d:ℤ) else 0) = if l = m then (μ l:ℤ) else 0 := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm.ne_zero
  revert hm
  revert m
  apply (ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq_on
    {n | Squarefree n} (fun _ _ => Squarefree.squarefree_of_dvd)).mpr
  intro m hm_pos hm
  rw [sum_divisorsAntidiagonal' (f:= fun x y => μ x • if l=y then μ l else 0)]
  by_cases hl : l ∣ m
  · rw [if_pos hl, sum_eq_single l]
    · have hmul : m / l * l = m := Nat.div_mul_cancel hl
      rw [if_pos rfl, smul_eq_mul, ←isMultiplicative_moebius.map_mul_of_coprime,
        hmul]

      apply coprime_of_squarefree_mul; rw [hmul]; exact hm
    · intro d _ hdl; rw [if_neg hdl.symm, smul_zero]
    · intro h; rw[mem_divisors] at h; exfalso; exact h ⟨hl, (Nat.ne_of_lt hm_pos).symm⟩
  · rw [if_neg hl, sum_eq_zero]; intro d hd
    rw [if_neg, smul_zero]
    by_contra h; rw [←h] at hd; exact hl (dvd_of_mem_divisors hd)

theorem moebius_inv_dvd_lower_bound' {P : ℕ} (hP : Squarefree P) (l m : ℕ) (hm : m ∣ P) :
    (∑ d ∈ P.divisors, if l ∣ d ∧ d ∣ m then μ d else 0) = if l = m then μ l else 0 := by
  rw [←moebius_inv_dvd_lower_bound _ _ (Squarefree.squarefree_of_dvd hm hP),
    sum_over_dvd_ite hP.ne_zero hm]
  simp_rw[ite_and, ←sum_filter, filter_comm]

theorem moebius_inv_dvd_lower_bound_real {P : ℕ} (hP : Squarefree P) (l m : ℕ) (hm : m ∣ P) :
    (∑ d ∈ P.divisors, if l ∣ d ∧ d ∣ m then (μ d : ℝ) else 0) =
      if l = m then (μ l : ℝ) else 0 := by
  norm_cast
  apply moebius_inv_dvd_lower_bound' hP l m hm

theorem inv_sub_antitoneOn_gt
    {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] (c : R) :
    AntitoneOn (fun x:R ↦ (x-c)⁻¹) (Set.Ioi c) := by
  refine antitoneOn_iff_forall_lt.mpr ?_
  intro a ha b hb hab
  rw [Set.mem_Ioi] at ha hb
  gcongr

theorem inv_sub_antitoneOn_Icc
    {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (a b c : R) (ha : c < a) :
    AntitoneOn (fun x ↦ (x-c)⁻¹) (Set.Icc a b) := by
  by_cases hab : a ≤ b
  · exact inv_sub_antitoneOn_gt c |>.mono <| (Set.Icc_subset_Ioi_iff hab).mpr ha
  · simp [hab, Set.Subsingleton.antitoneOn]

theorem inv_antitoneOn_Icc {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (a b : R) (ha : 0 < a) :
    AntitoneOn (fun x ↦ x⁻¹) (Set.Icc a b) := by
  convert inv_sub_antitoneOn_Icc a b 0 ha; ring

theorem log_add_one_le_sum_inv (n : ℕ) :
    Real.log ↑(n+1) ≤ ∑ d ∈ Finset.Icc 1 n, (d:ℝ)⁻¹ := by
  calc _ = ∫ x in (1)..↑(n+1), x⁻¹ := ?_
       _ = ∫ x in (1:ℕ)..↑(n+1), x⁻¹ := ?_
       _ ≤ _ := ?_
  · rw[integral_inv (by simp[(show ¬ (1:ℝ) ≤ 0 by norm_num)] )]; congr; ring
  · congr; norm_num
  · apply AntitoneOn.integral_le_sum_Ico (by norm_num)
    apply inv_antitoneOn_Icc
    norm_num

theorem sum_inv_le_log (n : ℕ) (hn : 1 ≤ n) :
    ∑ d ∈ Finset.Icc 1 n, (d : ℝ)⁻¹ ≤ 1 + Real.log ↑n :=
  by
  rw [← Finset.sum_erase_add (Icc 1 n) _ (by simp [hn] : 1 ∈ Icc 1 n), add_comm]
  gcongr
  · norm_num
  simp only [Icc_erase_left]
  calc
    ∑ d ∈ Ico 2 (n + 1), (d : ℝ)⁻¹ = ∑ d ∈ Ico 2 (n + 1), (↑(d + 1) - 1)⁻¹ := ?_
    _ ≤ ∫ x in (2).. ↑(n + 1), (x - 1)⁻¹  := ?_
    _ = Real.log ↑n := ?_
  · congr; norm_num;
  · apply @AntitoneOn.sum_le_integral_Ico 2 (n + 1) fun x : ℝ => (x - 1)⁻¹
    · linarith [hn]
    apply inv_sub_antitoneOn_Icc; norm_num
  rw [intervalIntegral.integral_comp_sub_right _ 1, integral_inv]
  · norm_num
  norm_num; simp[hn, show (0:ℝ) < 1 by norm_num]

theorem sum_inv_le_log_real (y : ℝ) (hy : 1 ≤ y) :
    ∑ d ∈ Finset.Icc 1 (⌊y⌋₊), (d:ℝ)⁻¹ ≤ 1 + Real.log y := by
  trans (1 + Real.log (⌊y⌋₊))
  · apply sum_inv_le_log (⌊y⌋₊)
    apply le_floor; norm_cast
  gcongr
  · norm_cast; apply Nat.lt_of_succ_le; apply le_floor; norm_cast
  · apply floor_le; linarith

theorem sum_pow_cardDistinctFactors_div_self_le_log_pow {P k : ℕ} (x : ℝ) (hx : 1 ≤ x)
    (hP : Squarefree P) :
    (∑ d ∈ P.divisors, if d ≤ x then (k:ℝ) ^ (ω d) / (d : ℝ) else (0 : ℝ))
    ≤ (1 + Real.log x) ^ k := by
  have hx_pos : 0 < x := by
    linarith
  calc
    _ = ∑ d ∈ P.divisors,
          ∑ a ∈ Fintype.piFinset fun _i : Fin k => P.divisors,
            if ∏ i, a i = d ∧ d ∣ P then if ↑d ≤ x then (d : ℝ)⁻¹ else 0 else 0 := ?_
    _ = ∑ a ∈ Fintype.piFinset fun _i : Fin k => P.divisors,
          if ∏ i, a i ∣ P then if ↑(∏ i, a i) ≤ x then ∏ i, (a i : ℝ)⁻¹ else 0 else 0 := ?_
    _ ≤ ∑ a ∈ Fintype.piFinset fun _i : Fin k => P.divisors,
          if ↑(∏ i, a i) ≤ x then ∏ i, (a i : ℝ)⁻¹ else 0 := ?_
    _ ≤ ∑ a ∈ Fintype.piFinset fun _i : Fin k => P.divisors,
          ∏ i, if ↑(a i) ≤ x then (a i : ℝ)⁻¹ else 0 := ?_
    _ = ∏ _i : Fin k, ∑ d ∈ P.divisors, if ↑d ≤ x then (d : ℝ)⁻¹ else 0 := by rw [prod_univ_sum]
    _ = (∑ d ∈ P.divisors, if ↑d ≤ x then (d : ℝ)⁻¹ else 0) ^ k := by
      rw [prod_const, Finset.card_fin]
    _ ≤ (1 + Real.log x) ^ k := ?_

  · apply sum_congr rfl; intro d hd
    rw [mem_divisors] at hd
    simp_rw [ite_and];
    rw [← sum_filter, Finset.sum_const, ← finMulAntidiag_eq_piFinset_divisors_filter hd.1 hd.2,
      card_finMulAntidiag_of_squarefree <| hP.squarefree_of_dvd hd.1, if_pos hd.1]
    simp only [div_eq_mul_inv, nsmul_eq_mul, cast_pow, mul_ite, mul_zero]
  · rw [sum_comm]; apply sum_congr rfl; intro a _; rw [sum_eq_single (∏ i, a i)]
    · apply if_ctx_congr _ _ (fun _ => rfl)
      · rw [Iff.comm, iff_and_self]; exact fun _ => rfl
      · intro; rw [cast_prod, ← prod_inv_distrib]
    · exact fun d _ hd_ne ↦ if_neg fun h => hd_ne.symm h.1
    · exact fun h ↦ if_neg fun h' => h (mem_divisors.mpr ⟨h'.2, hP.ne_zero⟩)
  · apply sum_le_sum; intro a _
    by_cases h : (∏ i, a i ∣ P)
    · rw [if_pos h]
    rw [if_neg h]
    split_ifs with h'
    · apply prod_nonneg; intro i _; norm_num
    · rfl
  · apply sum_le_sum; intro a ha
    split_ifs with h
    · gcongr with i hi
      rw [if_pos]
      apply le_trans _ h
      norm_cast
      rw [←prod_erase_mul (a:=i) (h:= hi)]
      apply Nat.le_mul_of_pos_left
      rw [Fintype.mem_piFinset] at ha
      apply prod_pos; intro j _; apply pos_of_mem_divisors (ha j)
    · apply prod_nonneg; intro j _
      split_ifs
      · norm_num
      · rfl
  · rw [←sum_filter]
    gcongr
    trans (∑ d ∈ Icc 1 (floor x), (d:ℝ)⁻¹)
    · apply sum_le_sum_of_subset_of_nonneg
      · intro d; rw[mem_filter, mem_Icc]
        intro hd
        constructor
        · rw [Nat.succ_le_iff]; exact pos_of_mem_divisors hd.1
        · rw [le_floor_iff hx_pos.le]
          exact hd.2
      · norm_num
    apply sum_inv_le_log_real
    linarith

theorem sum_pow_cardDistinctFactors_le_self_mul_log_pow {P h : ℕ} (x : ℝ) (hx : 1 ≤ x)
    (hP : Squarefree P) :
    (∑ d ∈ P.divisors, if ↑d ≤ x then (h : ℝ) ^ ω d else (0 : ℝ)) ≤
      x * (1 + Real.log x) ^ h := by
  trans (∑ d ∈ P.divisors, x * if ↑d ≤ x then (h : ℝ) ^ ω d / d else (0 : ℝ))
  · simp_rw [mul_ite, mul_zero, ←sum_filter]
    gcongr with i hi
    rw [div_eq_mul_inv, mul_comm _ (i:ℝ)⁻¹, ←mul_assoc]
    trans (1*(h:ℝ)^ω i)
    · rw [one_mul]
    gcongr
    rw [mem_filter] at hi
    rw [←div_eq_mul_inv]
    apply one_le_div (by norm_cast; apply Nat.pos_of_mem_divisors hi.1) |>.mpr hi.2
  rw [←mul_sum];
  gcongr
  apply sum_pow_cardDistinctFactors_div_self_le_log_pow x hx hP

end Aux
end
end

/-
Copyright (c) 2023 Arend Mellendijk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Arend Mellendijk

! This file was ported from Lean 3 source module sieve
-/
section
noncomputable section

open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius

open Finset Real Nat Aux BoundingSieve

namespace SelbergSieve

variable (s : BoundingSieve)

abbrev selbergTerms := BoundingSieve.selbergTerms (s := s)

theorem selbergTerms_apply (d : ℕ) :
    (SelbergSieve.selbergTerms s) d = s.nu d * ∏ p ∈ d.primeFactors, 1/(1 - s.nu p) := by
  simpa only [selbergTerms, one_div] using BoundingSieve.selbergTerms_apply (s := s) d
section UpperBoundSieve

structure UpperBoundSieve where mk ::
  μPlus : ℕ → ℝ
  hμPlus : IsUpperMoebius μPlus

instance ubToμPlus : CoeFun UpperBoundSieve fun _ => ℕ → ℝ where coe ub := ub.μPlus

end UpperBoundSieve

section SieveLemmas

theorem selbergTerms_pos (l : ℕ) (hl : l ∣ s.prodPrimes) : 0 < (SelbergSieve.selbergTerms s) l := by
  exact BoundingSieve.selbergTerms_pos hl
theorem selbergTerms_mult : ArithmeticFunction.IsMultiplicative (SelbergSieve.selbergTerms s) := by
  exact BoundingSieve.selbergTerms_isMultiplicative
theorem conv_selbergTerms_eq_selbergTerms_mul_nu {d : ℕ} (hd : d ∣ s.prodPrimes) :
    (∑ l ∈ divisors s.prodPrimes, if l ∣ d then (SelbergSieve.selbergTerms s) l else 0) = (SelbergSieve.selbergTerms s) d * (s.nu d)⁻¹ := by
  exact BoundingSieve.sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv hd
theorem siftedSum_le_mainSum_errSum_of_UpperBoundSieve (μPlus : UpperBoundSieve) :
    siftedSum (s := s) ≤ s.totalMass * mainSum (s := s) μPlus + errSum (s := s) μPlus := by
  apply siftedSum_le_mainSum_errSum_of_upperMoebius _ μPlus.hμPlus

end SieveLemmas

section LambdaSquared

private theorem lambdaSquared_eq_zero_of_support_wlog {w : ℕ → ℝ} {y : ℝ}
    (hw : ∀ (d : ℕ), ¬d ^ 2 ≤ y → w d = 0)
    {d : ℕ} (hd : ¬↑d ≤ y) (d1 : ℕ) (d2 : ℕ) (h : d = Nat.lcm d1 d2) (hle : d1 ≤ d2) :
    w d1 * w d2 = 0 := by
  rw [hw d2, mul_zero]
  by_contra hyp; apply hd
  apply le_trans _ hyp
  norm_cast
  calc _ ≤ (d1.lcm d2) := by rw [h]
      _ ≤ (d1*d2) := Nat.div_le_self _ _
      _ ≤ _       := ?_
  · rw [sq]; gcongr

theorem lambdaSquared_eq_zero_of_support (w : ℕ → ℝ) (y : ℝ)
    (hw : ∀ d : ℕ, ¬d ^ 2 ≤ y → w d = 0) (d : ℕ) (hd : ¬d ≤ y) :
    lambdaSquared w d = 0 := by
  dsimp only [lambdaSquared]
  by_cases hy : 0 ≤ y
  swap
  · push Not at hd hy
    have : ∀ d' : ℕ, w d' = 0 := by
      intro d'; apply hw
      have : (0:ℝ) ≤ (d') ^ 2 := by norm_num
      linarith
    apply sum_eq_zero; intro d1 _
    apply sum_eq_zero; intro d2 _
    rw [this d1, this d2]
    simp only [mul_zero, ite_self]
  apply sum_eq_zero; intro d1 _
  apply sum_eq_zero; intro d2 _
  split_ifs with h
  swap
  · rfl
  rcases Nat.le_or_le d1 d2 with hle | hle
  · apply lambdaSquared_eq_zero_of_support_wlog hw hd d1 d2 h hle
  · rw [mul_comm]
    apply lambdaSquared_eq_zero_of_support_wlog hw hd d2 d1
      (Nat.lcm_comm d1 d2 ▸ h) hle

theorem lambdaSquared_mainSum_eq_diag_quad_form (w : ℕ → ℝ) :
    mainSum (s := s) (lambdaSquared w) =
      ∑ l ∈ divisors s.prodPrimes,
        1 / (SelbergSieve.selbergTerms s) l * (∑ d ∈ divisors s.prodPrimes, if l ∣ d then s.nu d * w d else 0) ^ 2 :=
  by simpa only [selbergTerms, one_div] using BoundingSieve.mainSum_lambdaSquared_eq_sum_mul_sum_sq (s := s) w
end LambdaSquared

end SelbergSieve
end
end

/-
Copyright (c) 2023 Arend Mellendijk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Arend Mellendijk

! This file was ported from Lean 3 source module selberg
-/
section
noncomputable section

open scoped BigOperators Classical SelbergSieve ArithmeticFunction.Moebius ArithmeticFunction.omega

open Finset Real Nat SelbergSieve.UpperBoundSieve ArithmeticFunction SelbergSieve BoundingSieve

namespace SelbergSieve

variable (s : SelbergSieve)

@[simp]
def selbergBoundingSum : ℝ :=
  ∑ l ∈ divisors s.prodPrimes, if l ^ 2 ≤ s.level then (SelbergSieve.selbergTerms (s.toBoundingSieve)) l else 0

theorem selbergBoundingSum_pos :
    0 < (SelbergSieve.selbergBoundingSum s) := by
  dsimp only [selbergBoundingSum]
  rw [← sum_filter]
  apply sum_pos;
  · intro l hl
    rw [mem_filter, mem_divisors] at hl
    · apply selbergTerms_pos _ _ (hl.1.1)
  · simp_rw [Finset.Nonempty, mem_filter]; use 1
    constructor
    · apply one_mem_divisors.mpr prodPrimes_ne_zero
    rw [cast_one, one_pow]
    exact s.one_le_level

theorem selbergBoundingSum_ne_zero : (SelbergSieve.selbergBoundingSum s) ≠ 0 := by
  apply _root_.ne_of_gt
  exact s.selbergBoundingSum_pos

theorem selbergBoundingSum_nonneg : 0 ≤ (SelbergSieve.selbergBoundingSum s) := _root_.le_of_lt s.selbergBoundingSum_pos

def selbergWeights : ℕ → ℝ := fun d =>
  if d ∣ s.prodPrimes then
    (s.nu d)⁻¹ * (SelbergSieve.selbergTerms (s.toBoundingSieve)) d * μ d * (SelbergSieve.selbergBoundingSum s)⁻¹ *
      ∑ m ∈ divisors s.prodPrimes, if (d * m) ^ 2 ≤ s.level ∧ m.Coprime d then (SelbergSieve.selbergTerms (s.toBoundingSieve)) m else 0
  else 0

theorem selbergWeights_eq_zero_of_not_dvd {d : ℕ} (hd : ¬ d ∣ s.prodPrimes) :
    (SelbergSieve.selbergWeights s) d = 0 := by
  rw [selbergWeights, if_neg hd]

theorem selbergWeights_eq_zero (d : ℕ) (hd : ¬d ^ 2 ≤ s.level) :
    (SelbergSieve.selbergWeights s) d = 0 := by
  dsimp only [selbergWeights]
  split_ifs with h
  · rw [mul_eq_zero_of_right _]
    apply Finset.sum_eq_zero
    refine fun m hm => if_neg ?_
    intro hyp
    have : (d^2:ℝ) ≤ (d*m)^2 := by
      norm_cast;
      refine Nat.pow_le_pow_left ?h 2
      exact Nat.le_mul_of_pos_right _ (Nat.pos_of_mem_divisors hm)
    linarith [hyp.1]
  · rfl

theorem selbergWeights_mul_mu_nonneg (d : ℕ) (hdP : d ∣ s.prodPrimes) :
    0 ≤ (SelbergSieve.selbergWeights s) d * μ d := by
  dsimp only [selbergWeights]
  rw [if_pos hdP, mul_assoc]
  trans ((μ d :ℝ)^2 * (s.nu d)⁻¹ * (SelbergSieve.selbergTerms (s.toBoundingSieve)) d * (SelbergSieve.selbergBoundingSum s)⁻¹ * ∑ m ∈ divisors s.prodPrimes,
          if (d * m) ^ 2 ≤ s.level ∧ Coprime m d then (SelbergSieve.selbergTerms (s.toBoundingSieve)) m else 0)
  swap
  · apply le_of_eq; ring
  refine mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg ?_ ?_) ?_) ?_) ?_
  · apply sq_nonneg
  · rw [inv_nonneg]
    exact le_of_lt <| nu_pos_of_dvd_prodPrimes hdP
  · exact le_of_lt <| selbergTerms_pos _ d hdP
  · exact s.selbergBoundingSum_nonneg
  apply sum_nonneg; intro m hm
  split_ifs with h
  · exact le_of_lt <| selbergTerms_pos _ m (dvd_of_mem_divisors hm)
  · rfl

theorem sum_mul_subst (k n : ℕ) {f : ℕ → ℝ} (h : ∀ l, l ∣ n → ¬ k ∣ l → f l = 0) :
      ∑ l ∈ n.divisors, f l
    = ∑ m ∈ n.divisors, if k*m ∣ n then f (k*m) else 0 := by
  by_cases hn: n = 0
  · simp [hn]
  by_cases hkn : k ∣ n
  swap
  · rw [sum_eq_zero, sum_eq_zero]
    · rintro m _
      rw [if_neg]
      rintro h
      apply hkn
      exact (Nat.dvd_mul_right k m).trans h
    · intro l hl; apply h l (dvd_of_mem_divisors hl)
      apply fun hkl => hkn <| hkl.trans (dvd_of_mem_divisors hl)
  trans (∑ l ∈ n.divisors, ∑ m ∈ n.divisors, if l=k*m then f l else 0)
  · rw [sum_congr rfl]; intro l hl
    by_cases hkl : k ∣ l
    swap
    · rw [h l (dvd_of_mem_divisors hl) hkl, sum_eq_zero];
      intro m _; rw [ite_id]
    rw [sum_eq_single (l/k)]
    · rw[if_pos]; rw [Nat.mul_div_cancel' hkl]
    · intro m _ hmlk
      apply if_neg; revert hmlk; contrapose!; intro hlkm
      rw [hlkm, mul_comm, Nat.mul_div_cancel];
      apply Nat.pos_of_dvd_of_pos hkn (Nat.pos_of_ne_zero hn)
    · contrapose!; intro _
      rw [mem_divisors]
      exact ⟨Trans.trans (Nat.div_dvd_of_dvd hkl) (dvd_of_mem_divisors hl), hn⟩
  · rw [sum_comm, sum_congr rfl]; intro m _
    split_ifs with hdvd
    · rw [sum_ite_eq_of_mem']
      simp only [mem_divisors, hdvd, ne_eq, hn, not_false_eq_true, and_self]
    · apply sum_eq_zero; intro l hl
      apply if_neg;
      rintro rfl
      simp only [mem_divisors, ne_eq] at hl
      exact hdvd hl.1

theorem selbergWeights_eq_dvds_sum (d : ℕ) :
    s.nu d * (SelbergSieve.selbergWeights s) d =
      (SelbergSieve.selbergBoundingSum s)⁻¹ * μ d *
        ∑ l ∈ divisors s.prodPrimes, if d ∣ l ∧ l ^ 2 ≤ s.level then (SelbergSieve.selbergTerms (s.toBoundingSieve)) l else 0 := by
  by_cases h_dvd : d ∣ s.prodPrimes
  swap
  · dsimp only [selbergWeights]; rw [if_neg h_dvd]
    rw [sum_eq_zero]
    · ring
    intro l hl; rw [mem_divisors] at hl
    rw [if_neg]; push Not; intro h
    exfalso; exact h_dvd (dvd_trans h hl.left)
  dsimp only [selbergWeights]
  rw [if_pos h_dvd]
  repeat rw [mul_sum]

  apply symm
  rw [sum_mul_subst d s.prodPrimes]
  · apply sum_congr rfl
    intro m hm
    rw [mul_ite_zero, ←ite_and, mul_ite_zero, mul_ite_zero]
    apply if_ctx_congr _ _ fun _ => rfl
    · rw [coprime_comm]
      constructor
      · intro h
        push_cast at h
        exact ⟨h.2.2, coprime_of_squarefree_mul
          <| Squarefree.squarefree_of_dvd h.1 s.prodPrimes_squarefree⟩
      · intro h
        push_cast
        exact ⟨ Coprime.mul_dvd_of_dvd_of_dvd h.2 h_dvd (dvd_of_mem_divisors hm),
          Nat.dvd_mul_right d m, h.1⟩
    · intro h
      trans ((s.nu d)⁻¹ * (s.nu d) * (SelbergSieve.selbergTerms (s.toBoundingSieve)) d * μ d / (SelbergSieve.selbergBoundingSum s) * (SelbergSieve.selbergTerms (s.toBoundingSieve)) m)
      · rw [inv_mul_cancel₀ (nu_ne_zero h_dvd),
          (selbergTerms_mult _).map_mul_of_coprime <| coprime_comm.mp h.2]
        ring
      ring
  · intro l _ hdl
    rw [if_neg, mul_zero]
    push Not; intro h; contradiction

theorem selbergWeights_diagonalisation (l : ℕ) (hl : l ∈ divisors s.prodPrimes) :
    (∑ d ∈ divisors s.prodPrimes, if l ∣ d then s.nu d * (SelbergSieve.selbergWeights s) d else 0) =
      if l ^ 2 ≤ s.level then (SelbergSieve.selbergTerms (s.toBoundingSieve)) l * μ l * (SelbergSieve.selbergBoundingSum s)⁻¹ else 0 := by
  calc
    (∑ d ∈ divisors s.prodPrimes, if l ∣ d then s.nu d * (SelbergSieve.selbergWeights s) d else 0) =
        ∑ d ∈ divisors s.prodPrimes, ∑ k ∈ divisors s.prodPrimes,
          if l ∣ d ∧ d ∣ k ∧ k ^ 2 ≤ s.level then (SelbergSieve.selbergTerms (s.toBoundingSieve)) k * (SelbergSieve.selbergBoundingSum s)⁻¹ * (μ d:ℝ) else 0 := by
      apply sum_congr rfl; intro d _
      rw [selbergWeights_eq_dvds_sum, ← boole_mul, mul_sum, mul_sum]
      apply sum_congr rfl; intro k _
      rw [mul_ite_zero, ite_zero_mul_ite_zero]
      apply if_ctx_congr Iff.rfl _ (fun _ => rfl);
      intro _; ring
    _ = ∑ k ∈ divisors s.prodPrimes, if k ^ 2 ≤ s.level then
            (∑ d ∈ divisors s.prodPrimes, if l ∣ d ∧ d ∣ k then (μ d:ℝ) else 0) * (SelbergSieve.selbergTerms (s.toBoundingSieve)) k * (SelbergSieve.selbergBoundingSum s)⁻¹
          else 0 := by
      rw [sum_comm]; apply sum_congr rfl; intro k _
      apply symm
      rw [← boole_mul, sum_mul, sum_mul, mul_sum, sum_congr rfl]
      intro d _
      rw [ite_zero_mul, ite_zero_mul, ite_zero_mul, one_mul, ←ite_and]
      apply if_ctx_congr _ _ (fun _ => rfl)
      · tauto
      intro _; ring
    _ = if l ^ 2 ≤ s.level then (SelbergSieve.selbergTerms (s.toBoundingSieve)) l * μ l * (SelbergSieve.selbergBoundingSum s)⁻¹ else 0 := by
      rw [← sum_ite_eq_of_mem' (divisors s.prodPrimes) l (fun _ => if l^2 ≤ s.level then (SelbergSieve.selbergTerms (s.toBoundingSieve)) l * μ l * (SelbergSieve.selbergBoundingSum s)⁻¹ else 0) hl]
      apply sum_congr rfl; intro k hk
      rw [Aux.moebius_inv_dvd_lower_bound_real s.prodPrimes_squarefree l _ (dvd_of_mem_divisors hk),
        ←ite_and, ite_zero_mul, ite_zero_mul, ← ite_and]
      apply if_ctx_congr _ _ fun _ => rfl
      · rw [and_comm, eq_comm]; apply and_congr_right
        intro heq; rw [heq]
      · intro h; rw [h.1]; ring

def selbergMuPlus : ℕ → ℝ :=
  lambdaSquared (SelbergSieve.selbergWeights s)

theorem weight_one_of_selberg : (SelbergSieve.selbergWeights s) 1 = 1 := by
  dsimp only [selbergWeights]
  rw [if_pos (one_dvd s.prodPrimes), s.nu_mult.left, (selbergTerms_mult _).map_one]
  simp only [inv_one, mul_one, isUnit_one, IsUnit.squarefree, moebius_apply_of_squarefree,
    cardFactors_one, _root_.pow_zero, Int.cast_one, selbergBoundingSum, one_mul,
    coprime_one_right_eq_true, and_true, cast_one]
  rw [inv_mul_cancel₀]
  convert! s.selbergBoundingSum_ne_zero

theorem selbergμPlus_eq_zero (d : ℕ) (hd : ¬d ≤ s.level) : (SelbergSieve.selbergMuPlus s) d = 0 := by
  apply lambdaSquared_eq_zero_of_support _ s.level _ d hd
  apply s.selbergWeights_eq_zero

def selbergUbSieve : UpperBoundSieve :=
  ⟨(SelbergSieve.selbergMuPlus s), BoundingSieve.upperMoebius_lambdaSquared (SelbergSieve.selbergWeights s) (s.weight_one_of_selberg)⟩

theorem mainSum_eq_diag_quad_form :
    mainSum (s := s.toBoundingSieve) (SelbergSieve.selbergMuPlus s) =
      ∑ l ∈ divisors s.prodPrimes,
        1 / (SelbergSieve.selbergTerms (s.toBoundingSieve)) l *
          (∑ d ∈ divisors s.prodPrimes, if l ∣ d then s.nu d * (SelbergSieve.selbergWeights s) d else 0) ^ 2 :=
  by apply lambdaSquared_mainSum_eq_diag_quad_form

theorem selberg_bound_simple_mainSum :
    mainSum (s := s.toBoundingSieve) (SelbergSieve.selbergMuPlus s) = (SelbergSieve.selbergBoundingSum s)⁻¹ := by
  rw [mainSum_eq_diag_quad_form]
  trans (∑ l ∈ divisors s.prodPrimes, (if l ^ 2 ≤ s.level then (SelbergSieve.selbergTerms (s.toBoundingSieve)) l * ((SelbergSieve.selbergBoundingSum s)⁻¹) ^ 2 else 0))
  · apply sum_congr rfl; intro l hl
    rw [s.selbergWeights_diagonalisation l hl, ite_pow, zero_pow two_ne_zero, mul_ite_zero]
    apply if_congr Iff.rfl _ rfl
    trans (1/(SelbergSieve.selbergTerms (s.toBoundingSieve)) l * (SelbergSieve.selbergTerms (s.toBoundingSieve)) l * (SelbergSieve.selbergTerms (s.toBoundingSieve)) l * (μ l:ℝ)^2  * ((SelbergSieve.selbergBoundingSum s)⁻¹) ^ 2)
    · ring
    norm_cast; rw [moebius_sq_eq_one_of_squarefree <| squarefree_of_mem_divisors_prodPrimes hl]
    rw [one_div_mul_cancel <| _root_.ne_of_gt <| selbergTerms_pos _ l <| dvd_of_mem_divisors hl]
    ring
  conv => {lhs; congr; {skip}; {ext i; rw [← ite_zero_mul]}}
  dsimp only [selbergBoundingSum]
  rw [←sum_mul, sq, ←mul_assoc, mul_inv_cancel₀]
  · ring
  · apply _root_.ne_of_gt; apply selbergBoundingSum_pos

theorem eq_gcd_mul_of_dvd_of_coprime {k d m : ℕ} (hkd : k ∣ d) (hmd : Coprime m d) (hk : k ≠ 0) :
    k = d.gcd (k*m) := by
  obtain ⟨r, hr⟩ := hkd
  have hrdvd : r ∣ d := by use k; rw [mul_comm]; exact hr
  apply symm; rw [hr, Nat.gcd_mul_left, mul_eq_left₀ hk, Nat.gcd_comm]
  apply Coprime.coprime_dvd_right hrdvd hmd

private theorem _helper {k m d : ℕ} (hkd : k ∣ d) (hk : k ∈ divisors s.prodPrimes) (hm : m ∈ divisors s.prodPrimes) :
    k * m ∣ s.prodPrimes ∧ k = Nat.gcd d (k * m) ∧ (k * m) ^ 2 ≤ s.level ↔
    (k * m) ^ 2 ≤ s.level ∧ Coprime m d := by
  constructor
  · intro h
    constructor
    · exact h.2.2
    · obtain ⟨r, hr⟩ := hkd
      rw [hr, Nat.gcd_mul_left, eq_comm, mul_eq_left₀ (by rintro rfl; simp at hk ⊢)] at h
      rw [hr, coprime_comm]; apply Coprime.mul_left
      · apply coprime_of_squarefree_mul <| Squarefree.squarefree_of_dvd h.1 s.prodPrimes_squarefree
      · exact h.2.1
  · intro h
    constructor
    · apply Nat.Coprime.mul_dvd_of_dvd_of_dvd
      · rw [coprime_comm]; exact Coprime.coprime_dvd_right hkd h.2
      · exact dvd_of_mem_divisors hk
      · exact dvd_of_mem_divisors hm
    constructor
    · exact eq_gcd_mul_of_dvd_of_coprime hkd h.2 (by rintro rfl; simp at hk ⊢)
    · exact h.1

theorem selbergBoundingSum_ge {d : ℕ} (hdP : d ∣ s.prodPrimes) :
    (SelbergSieve.selbergBoundingSum s) ≥ (SelbergSieve.selbergWeights s) d * ↑(μ d) * (SelbergSieve.selbergBoundingSum s) := by
  calc
  _ = (∑ k ∈ divisors s.prodPrimes, ∑ l ∈ divisors s.prodPrimes, if k = d.gcd l ∧ l ^ 2 ≤ s.level then (SelbergSieve.selbergTerms (s.toBoundingSieve)) l else 0) := by
    dsimp only [selbergBoundingSum]
    rw [sum_comm, sum_congr rfl]; intro l _
    simp_rw [ite_and]
    rw [sum_ite_eq_of_mem']
    · rw [mem_divisors]
      exact ⟨(Nat.gcd_dvd_left d l).trans (hdP), prodPrimes_ne_zero⟩
  _ = (∑ k ∈ divisors s.prodPrimes,
          if k ∣ d then
            (SelbergSieve.selbergTerms (s.toBoundingSieve)) k * ∑ m ∈ divisors s.prodPrimes, if (k * m) ^ 2 ≤ s.level ∧ m.Coprime d then (SelbergSieve.selbergTerms (s.toBoundingSieve)) m else 0
          else 0) := by
    apply sum_congr rfl; intro k hk
    rw [mul_sum]
    split_ifs with hkd
    swap
    · rw [sum_eq_zero]; intro l _
      rw [if_neg]
      push Not; intro h; exfalso
      rw [h] at hkd
      exact hkd <| Nat.gcd_dvd_left d l
    rw [sum_mul_subst k s.prodPrimes, sum_congr rfl]
    · intro m hm
      rw [mul_ite_zero, ← ite_and]
      apply if_ctx_congr _ _ fun _ => rfl
      · exact_mod_cast s._helper hkd hk hm
      · intro h
        apply (selbergTerms_mult _).map_mul_of_coprime
        rw [gcd_comm]; apply h.2.coprime_dvd_right hkd
    · intro l _ hkl; apply if_neg
      push Not; intro h; exfalso
      rw [h] at hkl; exact hkl (Nat.gcd_dvd_right d l)
  _ ≥ (∑ k ∈ divisors s.prodPrimes, if k ∣ d
          then (SelbergSieve.selbergTerms (s.toBoundingSieve)) k * ∑ m ∈ divisors s.prodPrimes, if (d * m) ^ 2 ≤ s.level ∧ m.Coprime d then (SelbergSieve.selbergTerms (s.toBoundingSieve)) m else 0
          else 0 ) := by
    apply sum_le_sum; intro k _
    split_ifs with hkd
    swap
    · rfl
    apply mul_le_mul le_rfl _ _ (le_of_lt <| selbergTerms_pos _ k <| hkd.trans hdP)
    · apply sum_le_sum; intro m hm
      split_ifs with h h' h'
      · rfl
      · exfalso; apply h'
        refine ⟨?_, h.2⟩
        · trans ((d*m)^2:ℝ)
          · norm_cast; gcongr
            refine Nat.le_of_dvd ?_ hkd
            apply Nat.pos_of_ne_zero; apply ne_zero_of_dvd_ne_zero prodPrimes_ne_zero hdP
          exact h.1
      · refine le_of_lt <| selbergTerms_pos _ m <| dvd_of_mem_divisors hm
      · rfl
    apply sum_nonneg; intro m hm
    split_ifs
    · apply le_of_lt <| selbergTerms_pos _ m <| dvd_of_mem_divisors hm
    · rfl
  _ = _ := by
    conv => enter [1, 2, k]; rw [← ite_zero_mul]
    rw [←sum_mul, conv_selbergTerms_eq_selbergTerms_mul_nu _ hdP]
    trans ((SelbergSieve.selbergBoundingSum s) * (SelbergSieve.selbergBoundingSum s)⁻¹ * (μ d:ℝ)^2 * (s.nu d)⁻¹ * (SelbergSieve.selbergTerms (s.toBoundingSieve)) d * (∑ m ∈ divisors s.prodPrimes, if (d*m) ^ 2 ≤ s.level ∧
      Coprime m d then (SelbergSieve.selbergTerms (s.toBoundingSieve)) m else 0))
    · rw [mul_inv_cancel₀, ←Int.cast_pow, moebius_sq_eq_one_of_squarefree]
      · ring
      · exact Squarefree.squarefree_of_dvd hdP s.prodPrimes_squarefree
      · exact _root_.ne_of_gt <| s.selbergBoundingSum_pos
    dsimp only [selbergWeights]; rw [if_pos hdP]
    ring

theorem selberg_bound_weights (d : ℕ) : |(SelbergSieve.selbergWeights s) d| ≤ 1 := by
  by_cases hdP : d ∣ s.prodPrimes
  swap
  · rw [s.selbergWeights_eq_zero_of_not_dvd hdP]; simp only [zero_le_one, abs_zero]
  have : 1*(SelbergSieve.selbergBoundingSum s) ≥ (SelbergSieve.selbergWeights s) d * ↑(μ d) * (SelbergSieve.selbergBoundingSum s) := by
    rw[one_mul]
    exact s.selbergBoundingSum_ge hdP
  replace this : (SelbergSieve.selbergWeights s) d * μ d ≤ 1 := by
    apply le_of_mul_le_mul_of_pos_right this (s.selbergBoundingSum_pos)
  convert this using 1
  rw [← abs_of_nonneg <| s.selbergWeights_mul_mu_nonneg d hdP,
    abs_mul, ←Int.cast_abs, abs_moebius_eq_one_of_squarefree <|
    (s.prodPrimes_squarefree.squarefree_of_dvd hdP), Int.cast_one, mul_one]

theorem selberg_bound_muPlus (n : ℕ) (hn : n ∈ divisors s.prodPrimes) :
    |(SelbergSieve.selbergMuPlus s) n| ≤ (3:ℝ) ^ ω n := by
  let f : ℕ → ℕ → ℝ := fun x z : ℕ => if n = x.lcm z then 1 else 0
  dsimp only [selbergMuPlus, lambdaSquared]
  calc
    |∑ d1 ∈ n.divisors, ∑ d2 ∈ n.divisors, if n = d1.lcm d2 then (SelbergSieve.selbergWeights s) d1 * (SelbergSieve.selbergWeights s) d2 else 0| ≤
        ∑ d1 ∈ n.divisors, |∑ d2 ∈ n.divisors, if n = d1.lcm d2 then (SelbergSieve.selbergWeights s) d1 * (SelbergSieve.selbergWeights s) d2 else 0| := ?_
    _ ≤ ∑ d1 ∈ n.divisors, ∑ d2 ∈ n.divisors, |if n = d1.lcm d2 then (SelbergSieve.selbergWeights s) d1 * (SelbergSieve.selbergWeights s) d2 else 0| := ?_
    _ ≤ ∑ d1 ∈ n.divisors, ∑ d2 ∈ n.divisors, f d1 d2 := ?_
    _ = (n.divisors ×ˢ n.divisors).sum fun p => f p.fst p.snd := ?_
    _ = Finset.card ((n.divisors ×ˢ n.divisors).filter fun p : ℕ × ℕ => n = p.fst.lcm p.snd) := ?_
    _ = (3:ℕ) ^ ω n := ?_
    _ = (3:ℝ) ^ ω n := ?_
  · apply abs_sum_le_sum_abs
  · gcongr; apply abs_sum_le_sum_abs
  · gcongr with d1 _ d2
    rw [apply_ite abs, abs_zero, abs_mul]
    simp only [f]
    by_cases h : n = d1.lcm d2
    · rw [if_pos h, if_pos h]
      apply mul_le_one₀ (s.selberg_bound_weights d1) (abs_nonneg <| (SelbergSieve.selbergWeights s) d2)
        (s.selberg_bound_weights d2)
    rw [if_neg h, if_neg h]
  · rw [← Finset.sum_product']
  · rw [← sum_filter, Finset.sum_const, smul_one_eq_cast]
  · norm_cast
    simp [← card_pair_lcm_eq (squarefree_of_mem_divisors_prodPrimes hn), eq_comm]
  norm_num

theorem selberg_bound_simple_errSum :
    errSum (s := s.toBoundingSieve) (SelbergSieve.selbergMuPlus s) ≤
      ∑ d ∈ divisors s.prodPrimes, if (d : ℝ) ≤ s.level then (3:ℝ) ^ ω d * |(BoundingSieve.rem (s := s.toBoundingSieve)) d| else 0 := by
  dsimp only [errSum]
  gcongr with d hd
  split_ifs with h
  · apply mul_le_mul _ le_rfl (abs_nonneg <| (BoundingSieve.rem (s := s.toBoundingSieve)) d) (pow_nonneg _ <| ω d)
    · apply s.selberg_bound_muPlus d hd
    · norm_num
  · rw [s.selbergμPlus_eq_zero d h, abs_zero, zero_mul]

theorem selberg_bound_simple :
    siftedSum (s := s.toBoundingSieve) ≤
      s.totalMass / (SelbergSieve.selbergBoundingSum s) +
        ∑ d ∈ divisors s.prodPrimes, if (d : ℝ) ≤ s.level then (3:ℝ) ^ ω d * |(BoundingSieve.rem (s := s.toBoundingSieve)) d| else 0 := by
  let μPlus := s.selbergUbSieve
  calc
    siftedSum ≤ s.totalMass * mainSum μPlus + errSum μPlus :=
      siftedSum_le_mainSum_errSum_of_UpperBoundSieve _ μPlus
    _ ≤ _ := ?_
  gcongr
  · erw [s.selberg_bound_simple_mainSum, div_eq_mul_inv]
  · apply s.selberg_bound_simple_errSum

end SelbergSieve
end
end

namespace OMA.TotientPrimePairs

open Finset ArithmeticFunction BoundingSieve
open scoped ArithmeticFunction.omega

noncomputable def residueDensity (K : ℕ → ℕ) : ArithmeticFunction ℝ :=
  ArithmeticFunction.prodPrimeFactors (fun p => (K p : ℝ) / p)

theorem residueDensity_prime {K : ℕ → ℕ} {p : ℕ} (hp : p.Prime) :
    residueDensity K p = (K p : ℝ) / p := by
  rw [residueDensity, ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero,
    Nat.Prime.primeFactors hp, Finset.prod_singleton]

noncomputable def intervalSieve (F K : ℕ → ℕ) (N P : ℕ) (z : ℝ)
    (hP : Squarefree P) (hz : 1 ≤ z)
    (hK : ∀ p : ℕ, p.Prime → p ∣ P → 0 < K p ∧ K p < p) : SelbergSieve where
  support := P.divisors
  prodPrimes := P
  prodPrimes_squarefree := hP
  weights d := ((range N).filter (fun n => (F n).gcd P = d)).card
  weights_nonneg _ := by positivity
  totalMass := N
  nu := residueDensity K
  nu_mult := IsMultiplicative.prodPrimeFactors _
  nu_pos_of_prime p hp hd := by
    rw [residueDensity_prime hp]
    exact div_pos (by exact_mod_cast (hK p hp hd).1) (by exact_mod_cast hp.pos)
  nu_lt_one_of_prime p hp hd := by
    rw [residueDensity_prime hp]
    apply (div_lt_one (by exact_mod_cast hp.pos)).2
    exact_mod_cast (hK p hp hd).2
  level := z
  one_le_level := hz

theorem gcd_in_divisors {P : ℕ} (hP : Squarefree P) (n : ℕ) :
    n.gcd P ∈ P.divisors :=
  Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,hP.ne_zero⟩

theorem intervalSieve_multSum (F K : ℕ → ℕ) (N P : ℕ) (z : ℝ)
    (hP : Squarefree P) (hz : 1 ≤ z) (hK)
    {d : ℕ} (hd : d ∣ P) :
    (intervalSieve F K N P z hP hz hK).multSum d =
      ((range N).filter (fun n => d ∣ F n)).card := by
  classical
  unfold BoundingSieve.multSum
  change (∑ k ∈ P.divisors, if d ∣ k then
    (((range N).filter (fun n => (F n).gcd P = k)).card : ℝ) else 0) = _
  rw [← Finset.sum_filter]
  have hfilter (k : ℕ) (hk : k ∈ P.divisors.filter (fun k => d ∣ k)) :
      ((range N).filter (fun n => (F n).gcd P = k)) =
        (((range N).filter (fun n => d ∣ F n)).filter (fun n => (F n).gcd P = k)) := by
    ext n
    simp only [Finset.mem_filter]
    constructor
    · intro ⟨hn,he⟩
      exact ⟨⟨hn,((Finset.mem_filter.mp hk).2.trans (he ▸ Nat.gcd_dvd_left (F n) P))⟩,he⟩
    · rintro ⟨⟨hn,_⟩,he⟩
      exact ⟨hn,he⟩
  have hmap (n : ℕ) (hn : n ∈ (range N).filter (fun n => d ∣ F n)) :
      (F n).gcd P ∈ P.divisors.filter (fun k => d ∣ k) :=
    Finset.mem_filter.mpr ⟨gcd_in_divisors hP _, Nat.dvd_gcd (Finset.mem_filter.mp hn).2 hd⟩
  apply Eq.trans (Finset.sum_congr rfl (fun k hk => by rw [hfilter k hk]))
  norm_cast
  exact (Finset.card_eq_sum_card_fiberwise hmap).symm

theorem intervalSieve_siftedSum (F K : ℕ → ℕ) (N P : ℕ) (z : ℝ)
    (hP : Squarefree P) (hz : 1 ≤ z) (hK) :
    (intervalSieve F K N P z hP hz hK).siftedSum =
      ((range N).filter (fun n => P.Coprime (F n))).card := by
  classical
  unfold BoundingSieve.siftedSum
  change (∑ k ∈ P.divisors, if P.Coprime k then
    (((range N).filter (fun n => (F n).gcd P = k)).card : ℝ) else 0) = _
  have hfilter : P.divisors.filter (fun k => P.Coprime k) = {1} := by
    ext k
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
    constructor
    · intro ⟨⟨hk,_⟩,hc⟩
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_eq_right hk] at hc
      exact hc
    · rintro rfl
      exact ⟨⟨one_dvd _,hP.ne_zero⟩,Nat.coprime_one_right _⟩
  rw [← Finset.sum_filter, hfilter, Finset.sum_singleton]
  apply congrArg (fun s : Finset ℕ => (s.card : ℝ))
  ext n
  simp only [Finset.mem_filter, Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm P]

end OMA.TotientPrimePairs

namespace OMA.TotientPrimePairs

open Finset

theorem nat_quotient_roundoff (N d : ℕ) (hd : 0 < d) :
    ((N/d : ℕ) : ℝ) ≤ N / d ∧
      (N : ℝ) / d < ((N/d : ℕ) : ℝ) + 1 := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  constructor
  · apply (le_div_iff₀ hdR).mpr
    exact_mod_cast Nat.div_mul_le_self N d
  · apply (div_lt_iff₀ hdR).mpr
    have h := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (N/d))
    exact_mod_cast h

theorem modEq_card_roundoff (N d a : ℕ) (hd : 0 < d) :
    |((Finset.range N).filter (fun n => n ≡ a [MOD d])).card - ((N : ℝ) / d)| ≤ 1 := by
  rw [← Nat.count_eq_card_filter_range, Nat.count_modEq_card N hd a]
  have h := nat_quotient_roundoff N d hd
  push_cast
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith [h.1,h.2]

theorem residues_roundoff (R : Finset ℕ) {N d : ℕ} (hd : 0 < d)
    (hR : R ⊆ Finset.range d) :
    |(((Finset.range N).filter (fun n => n % d ∈ R)).card : ℝ) -
       (R.card : ℝ) * ((N : ℝ) / d)| ≤ R.card := by
  have hmap (n : ℕ) (hn : n ∈ (range N).filter (fun n => n%d ∈ R)) : n%d ∈ R :=
    (Finset.mem_filter.mp hn).2
  have hcard := Finset.card_eq_sum_card_fiberwise hmap
  have hterm (a : ℕ) (ha : a ∈ R) :
      ((range N).filter (fun n => n%d ∈ R) |>.filter (fun n => n%d = a)) =
        (range N).filter (fun n => n ≡ a [MOD d]) := by
    ext n
    have hd' : a < d := Finset.mem_range.mp (hR ha)
    simp only [Finset.mem_filter, Nat.ModEq, Nat.mod_eq_of_lt hd']
    exact ⟨fun ⟨⟨hn,_⟩,he⟩ => ⟨hn,he⟩, fun ⟨hn,he⟩ => ⟨⟨hn,he.symm ▸ ha⟩,he⟩⟩
  rw [hcard]
  push_cast
  have hconst : (R.card : ℝ) * ((N : ℝ) / d) = ∑ _ ∈ R, (N : ℝ) / d := by
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [hconst, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h := Finset.sum_le_sum (s := R)
    (g := fun _ => (1 : ℝ)) (f := fun a => |(((range N).filter (fun n => n%d ∈ R) |>.filter
      (fun n => n%d = a)).card : ℝ) - (N : ℝ) / d|) (fun a ha => by
        rw [hterm a ha]
        exact modEq_card_roundoff N d a hd)
  simpa using h

theorem intervalSieve_abs_rem_le (F K : ℕ → ℕ) (N P : ℕ) (z : ℝ)
    (hP : Squarefree P) (hz : 1 ≤ z) (hK)
    {d : ℕ} (hd : d ∣ P) (R : Finset ℕ) (hR : R ⊆ Finset.range d)
    (hclasses : ∀ n : ℕ, d ∣ F n ↔ n % d ∈ R)
    (hRcard : R.card = ∏ p ∈ d.primeFactors, K p) :
    |(intervalSieve F K N P z hP hz hK).rem d| ≤ R.card := by
  have hdsq := hP.squarefree_of_dvd hd
  rw [BoundingSieve.rem, intervalSieve_multSum _ _ _ _ _ _ _ _ hd]
  change |(((range N).filter (fun n => d ∣ F n)).card : ℝ) - residueDensity K d * N| ≤ _
  simp_rw [hclasses, residueDensity, ArithmeticFunction.prodPrimeFactors_apply hdsq.ne_zero]
  rw [Finset.prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod, ← hRcard,
    Nat.prod_primeFactors_of_squarefree hdsq]
  have he : ((R.card : ℝ) / d) * N = (R.card : ℝ) * ((N : ℝ) / d) := by ring
  rw [he]
  exact residues_roundoff R (Nat.pos_of_ne_zero hdsq.ne_zero) hR

end OMA.TotientPrimePairs

namespace OMA.TotientPrimePairs

open Finset
open scoped Function

def residues (F : ℕ → ℕ) (d : ℕ) : Finset ℕ :=
  (range d).filter (fun n => d ∣ F n)

theorem prime_modEq_imp_modEq {a b d : ℕ} (hd : Squarefree d)
    (h : ∀ p ∈ d.primeFactors, a ≡ b [MOD p]) :
    a ≡ b [MOD d] := by
  have hcop : d.primeFactorsList.Pairwise Nat.Coprime :=
    hd.nodup_primeFactorsList.pairwise_of_forall_ne (fun x hx y hy hne =>
      (Nat.coprime_primes (Nat.prime_of_mem_primeFactorsList hx)
        (Nat.prime_of_mem_primeFactorsList hy)).mpr hne)
  rw [← Nat.prod_primeFactorsList hd.ne_zero]
  exact (Nat.modEq_list_prod_iff hcop).mpr
    (fun i => h _ (List.mem_toFinset.mpr (List.get_mem ..)))

theorem dvd_iff_prime_dvd {n d : ℕ} (hd : Squarefree d) :
    d ∣ n ↔ ∀ p ∈ d.primeFactors, p ∣ n := by
  simp only [← Nat.modEq_zero_iff_dvd]
  exact ⟨fun h p hp => h.of_dvd (Nat.dvd_of_mem_primeFactors hp),
    fun h => prime_modEq_imp_modEq hd h⟩

theorem residues_card_crt (F : ℕ → ℕ)
    (hper : ∀ p a b : ℕ, a ≡ b [MOD p] → (p ∣ F a ↔ p ∣ F b))
    {d : ℕ} (hd : Squarefree d) :
    (residues F d).card = ∏ p ∈ d.primeFactors, (residues F p).card := by
  classical
  let P := d.primeFactors
  let R := Fintype.piFinset (fun p : P => residues F p.1)
  have hpos (p : ℕ) (hp : p ∈ P) : p ≠ 0 :=
    (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hcop : Set.Pairwise (P : Set ℕ) (Nat.Coprime on id) := by
    intro p hp q hq hne
    exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hne
  let small (n : ℕ) (p : P) := n % p.val
  suffices hh : (residues F d).card = R.card by
    rw [hh]
    rw [Fintype.card_piFinset, ← Finset.prod_attach P (fun p => (residues F p).card)]
    rfl
  refine Finset.card_bij (fun n _ => small n) ?_ ?_ ?_
  · intro n hn
    apply Fintype.mem_piFinset.mpr
    intro p
    have h := ((dvd_iff_prime_dvd hd).mp (Finset.mem_filter.mp hn).2) p.1 p.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (Nat.pos_of_ne_zero (hpos p.1 p.2))),
      (hper p.1 n (n % p.1) (by simp [Nat.ModEq])).mp h⟩
  · intro a ha b hb he
    have hab := prime_modEq_imp_modEq hd (fun p hp => congrFun he ⟨p,hp⟩)
    exact hab.eq_of_lt_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
      (Finset.mem_range.mp (Finset.mem_filter.mp hb).1)
  · intro f hf
    let A := fun p => if h : p ∈ P then f ⟨p,h⟩ else 0
    let c := Nat.chineseRemainderOfFinset A id P hpos hcop
    have hc : c.val < d := by
      simpa [P, Nat.prod_primeFactors_of_squarefree hd] using
        (Nat.chineseRemainderOfFinset_lt_prod A id hpos hcop)
    have hmod (p : P) : c.val ≡ f p [MOD p.val] := by
      simpa [A] using c.property p.1 p.2
    have hf' := Fintype.mem_piFinset.mp hf
    refine ⟨c.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc, ?_⟩, ?_⟩
    · apply (dvd_iff_prime_dvd hd).mpr
      intro p hp
      exact (hper p c.val (f ⟨p,hp⟩) (hmod ⟨p,hp⟩)).mpr
        (Finset.mem_filter.mp (hf' ⟨p,hp⟩)).2
    · funext p
      exact Eq.trans (hmod p : c.val % p.val = f p % p.val) (Nat.mod_eq_of_lt
        (Finset.mem_range.mp (Finset.mem_filter.mp (hf' p)).1))

end OMA.TotientPrimePairs

namespace OMA.TotientPrimePairs

open Finset

def linearPair (a b c e t : ℕ) : ℕ := (a*t+c)*(b*t+e)

theorem linearPair_periodic (a b c e p r s : ℕ) (h : r ≡ s [MOD p]) :
    p ∣ linearPair a b c e r ↔ p ∣ linearPair a b c e s := by
  have hh : linearPair a b c e r ≡ linearPair a b c e s [MOD p] :=
    ((h.mul_left a).add_right c).mul ((h.mul_left b).add_right e)
  rw [← Nat.modEq_zero_iff_dvd, ← Nat.modEq_zero_iff_dvd]
  exact ⟨fun h0 => hh.symm.trans h0, fun h0 => hh.trans h0⟩

theorem linear_root_nat {p a c : ℕ} (hp : p.Prime) (ha : ¬p ∣ a) :
    ∃ r : ℕ, r < p ∧ ∀ t : ℕ, t < p → (p ∣ a*t+c ↔ t = r) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let y : ZMod p := -(c : ZMod p) / a
  have ha' : (a : ZMod p) ≠ 0 := fun h => ha ((ZMod.natCast_eq_zero_iff a p).mp h)
  refine ⟨y.val, ZMod.val_lt y, ?_⟩
  intro t ht
  have hy : ((y.val : ℕ) : ZMod p) = y := ZMod.natCast_zmod_val y
  simp only [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, Nat.cast_add]
  constructor
  · intro h
    have h' : (t : ZMod p) = y := by
      apply (eq_div_iff ha').mpr
      linear_combination h
    exact (ZMod.val_natCast_of_lt ht).symm.trans (congrArg ZMod.val h')
  · intro h
    rw [h,hy,show (a : ZMod p) * y = -(c : ZMod p) by dsimp [y]; field_simp]
    abel

end OMA.TotientPrimePairs
namespace OMA.TotientPrimePairs

open Finset Real

theorem sum_divisors_prime_product {P : ℕ} (hP : Squarefree P)
    (g : ℕ → ℝ) :
    (∑ d ∈ P.divisors, ∏ p ∈ d.primeFactors, g p) =
      ∏ p ∈ P.primeFactors, (1 + g p) := by
  rw [Finset.prod_one_add]
  refine Finset.sum_bij (fun d _ => d.primeFactors) ?_ ?_ ?_ (by simp)
  · intro d hd
    exact Finset.mem_powerset.mpr (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) hP.ne_zero)
  · intro d hd e he hex
    rw [← Nat.prod_primeFactors_of_squarefree (hP.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd)),
      ← Nat.prod_primeFactors_of_squarefree (hP.squarefree_of_dvd (Nat.dvd_of_mem_divisors he)), hex]
  · intro T hT
    have ht := Finset.mem_powerset.mp hT
    refine ⟨∏ p ∈ T, p, Nat.mem_divisors.mpr ⟨?_,hP.ne_zero⟩, ?_⟩
    · rw [← Nat.prod_primeFactors_of_squarefree hP]
      exact Finset.prod_dvd_prod_of_subset _ _ _ ht
    · exact Nat.primeFactors_prod (fun p hp => Nat.prime_of_mem_primeFactors (ht hp))

theorem selberg_product_lower_of_tail (s : SelbergSieve) (g : ℕ → ℝ)
    (hg : ∀ d ∈ s.prodPrimes.divisors, SelbergSieve.selbergTerms s.toBoundingSieve d =
      ∏ p ∈ d.primeFactors, g p)
    (htail : (∑ d ∈ s.prodPrimes.divisors,
      if (d : ℝ)^2 ≤ s.level then 0 else ∏ p ∈ d.primeFactors, g p) ≤
      (∏ p ∈ s.prodPrimes.primeFactors, (1 + g p)) / 2) :
    (∏ p ∈ s.prodPrimes.primeFactors, (1 + g p)) / 2 ≤ s.selbergBoundingSum := by
  unfold SelbergSieve.selbergBoundingSum
  have hsum := sum_divisors_prime_product s.prodPrimes_squarefree g
  have hsplit :
      (∑ d ∈ s.prodPrimes.divisors,
        if (d : ℝ)^2 ≤ s.level then SelbergSieve.selbergTerms s.toBoundingSieve d else 0) +
      (∑ d ∈ s.prodPrimes.divisors,
        if (d : ℝ)^2 ≤ s.level then 0 else ∏ p ∈ d.primeFactors, g p) =
      ∑ d ∈ s.prodPrimes.divisors, ∏ p ∈ d.primeFactors, g p := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d hd
    rw [hg d hd]
    split_ifs <;> simp
  linarith

end OMA.TotientPrimePairs

namespace OMA.TotientPrimePairs

open Finset Real Nat

theorem exp_sub_one_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1/2) :
    Real.exp x - 1 ≤ 2 * x := by
  apply sub_le_iff_le_add.mpr
  refine (Real.exp_le_two_add_div_two_sub hx0 (by linarith)).trans ?_
  apply (div_le_iff₀ (by linarith : 0 < 2-x)).mpr
  nlinarith [mul_nonneg hx0 (show 0 ≤ 1-x by linarith)]

theorem selberg_terms_prime_product (s : SelbergSieve) {d : ℕ} (hd : d ∣ s.prodPrimes) :
    SelbergSieve.selbergTerms s.toBoundingSieve d =
      ∏ p ∈ d.primeFactors, s.nu p / (1 - s.nu p) := by
  rw [SelbergSieve.selbergTerms_apply, ← s.toBoundingSieve.prod_primeFactors_nu hd,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun p hp => by ring

theorem selberg_product_lower (s : SelbergSieve) {V : ℕ} (hV : 2 ≤ V)
    (hlevel : s.level = (V : ℝ)^128)
    (hP : s.prodPrimes.primeFactors ⊆ Nat.primesLE V)
    (hnu : ∀ p ∈ s.prodPrimes.primeFactors, s.nu p ≤ 2/(p : ℝ)) :
    (∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)⁻¹) / 2 ≤
      s.selbergBoundingSum := by
  classical
  let P := s.prodPrimes
  let g := fun p => s.nu p / (1 - s.nu p)
  let t := (2 * Real.log (V : ℝ))⁻¹
  have hlog : 0 < Real.log (V : ℝ) := Real.log_pos (by exact_mod_cast hV)
  have ht : 0 < t := by positivity
  have hpos (p : ℕ) (hp : p ∈ P.primeFactors) : 0 < s.nu p :=
    s.nu_pos_of_prime p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
  have hlt (p : ℕ) (hp : p ∈ P.primeFactors) : s.nu p < 1 :=
    s.nu_lt_one_of_prime p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
  have hg (p : ℕ) (hp : p ∈ P.primeFactors) : 0 ≤ g p :=
    div_nonneg (hpos p hp).le (sub_nonneg.mpr (hlt p hp).le)
  have hiden (p : ℕ) (hp : p ∈ P.primeFactors) : 1+g p = (1-s.nu p)⁻¹ := by
    dsimp [g]
    field_simp [(sub_pos.mpr (hlt p hp)).ne']
    ring
  rw [show (∏ p ∈ P.primeFactors, (1-s.nu p)⁻¹) = ∏ p ∈ P.primeFactors, (1+g p) from
    Finset.prod_congr rfl fun p hp => (hiden p hp).symm]
  apply selberg_product_lower_of_tail s g
  · intro d hd
    exact selberg_terms_prime_product s (Nat.dvd_of_mem_divisors hd)
  let u := fun p : ℕ => t * Real.log (p : ℝ)
  have hu (p : ℕ) (hp : p ∈ P.primeFactors) : 0 ≤ u p ∧ u p ≤ 1/2 := by
    have hpR : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le
    have hpV : (p : ℝ) ≤ V := by exact_mod_cast (Nat.mem_primesLE.mp (hP hp)).1
    refine ⟨mul_nonneg ht.le (Real.log_nonneg hpR), ?_⟩
    calc
      _ ≤ t * Real.log V := mul_le_mul_of_nonneg_left
        (Real.log_le_log (by linarith) hpV) ht.le
      _ = _ := by dsimp [t]; field_simp
  have hloc (p : ℕ) (hp : p ∈ P.primeFactors) :
      1+g p * Real.exp (u p) ≤ (1+g p) * Real.exp (2 * s.nu p * u p) := by
    have hgap : 0 < 1-s.nu p := sub_pos.mpr (hlt p hp)
    have hid : 1 + g p * Real.exp (u p) =
        (1+g p) * (1+s.nu p * (Real.exp (u p)-1)) := by
      dsimp [g]
      field_simp [hgap.ne']
      ring
    rw [hid]
    apply mul_le_mul_of_nonneg_left _ (by linarith [hg p hp])
    refine (show 1+s.nu p*(Real.exp (u p)-1) ≤ 2*s.nu p*u p+1 by
      nlinarith only [mul_le_mul_of_nonneg_left
        (exp_sub_one_le_two_mul (hu p hp).1 (hu p hp).2) (hpos p hp).le]).trans
      (Real.add_one_le_exp _)
  have htot : ∑ p ∈ P.primeFactors, 2*s.nu p*u p ≤ 4 := by
    calc
      _ ≤ ∑ p ∈ P.primeFactors, (4*t) * (Real.log (p : ℝ) / p) := by
        apply Finset.sum_le_sum
        intro p hp
        have hi := mul_le_mul_of_nonneg_left (hnu p hp) (show 0 ≤ 2*u p by linarith [(hu p hp).1])
        dsimp [u] at hi
        convert hi using 1 <;> ring
      _ ≤ ∑ p ∈ Nat.primesLE V, (4*t) * (Real.log (p : ℝ) / p) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hP
        intro p hp _
        have hpR : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt.le
        exact mul_nonneg (by positivity) (div_nonneg (Real.log_nonneg hpR) (by positivity))
      _ ≤ (4*t) * (2*Real.log V) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_log_prime_div_le V) (by positivity)
      _ = 4 := by dsimp [t]; field_simp
  have hexp : ∏ p ∈ P.primeFactors, (1+g p * Real.exp (u p)) ≤
      (∏ p ∈ P.primeFactors, (1+g p)) * Real.exp 4 := by
    have h := Finset.prod_le_prod
      (fun p hp => add_nonneg zero_le_one (mul_nonneg (hg p hp) (Real.exp_pos _).le)) hloc
    rw [Finset.prod_mul_distrib, ← Real.exp_sum] at h
    exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr htot)
      (Finset.prod_nonneg (fun p hp => by linarith [hg p hp])))
  have h32 : t * (64 * Real.log (V : ℝ)) = 32 := by dsimp [t]; field_simp; norm_num
  have hterm (d : ℕ) (hd : d ∈ P.divisors) :
      (if (d : ℝ)^2 ≤ s.level then 0 else ∏ p ∈ d.primeFactors, g p) ≤
      Real.exp (-32) * ∏ p ∈ d.primeFactors, (g p * Real.exp (u p)) := by
    have hdsq := s.prodPrimes_squarefree.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd)
    have dsub := Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) s.prodPrimes_squarefree.ne_zero
    rw [Finset.prod_mul_distrib, ← Real.exp_sum]
    have hnon : 0 ≤ ∏ p ∈ d.primeFactors, g p :=
      Finset.prod_nonneg fun p hp => hg p (dsub hp)
    split_ifs with hdlev
    · positivity
    · rw [show Real.exp (-32) * ((∏ p ∈ d.primeFactors, g p) *
          Real.exp (∑ p ∈ d.primeFactors, u p)) =
          (∏ p ∈ d.primeFactors, g p) * Real.exp ((∑ p ∈ d.primeFactors, u p)-32) by
        rw [Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg]; ring]
      conv_lhs => rw [← mul_one (∏ p ∈ d.primeFactors, g p)]
      apply mul_le_mul_of_nonneg_left _ hnon
      rw [Real.one_le_exp_iff]
      have hpr : ∑ p ∈ d.primeFactors, Real.log (p : ℝ) = Real.log d := by
        rw [← Real.log_prod, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hdsq]
        exact fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
      have hdpos : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hdsq.ne_zero
      have hVpos : (0 : ℝ) < V := by positivity
      have hdlog : 64*Real.log (V : ℝ) ≤ Real.log d := by
        have H := Real.log_le_log (pow_pos hVpos 128) (lt_of_not_ge (hlevel ▸ hdlev)).le
        rw [Real.log_pow, Real.log_pow] at H
        norm_num at H
        linarith
      dsimp [u]
      rw [← Finset.mul_sum, hpr]
      linarith only [mul_le_mul_of_nonneg_left hdlog ht.le,h32]
  calc
    _ ≤ ∑ d ∈ P.divisors, Real.exp (-32) * ∏ p ∈ d.primeFactors, (g p * Real.exp (u p)) :=
      Finset.sum_le_sum hterm
    _ = Real.exp (-32) * ∏ p ∈ P.primeFactors, (1+g p * Real.exp (u p)) := by
      rw [← Finset.mul_sum, sum_divisors_prime_product s.prodPrimes_squarefree]
    _ ≤ Real.exp (-32) * ((∏ p ∈ P.primeFactors, (1+g p)) * Real.exp 4) :=
      mul_le_mul_of_nonneg_left hexp (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← mul_assoc, mul_comm (Real.exp (-32)), mul_assoc, ← Real.exp_add]
      have he : Real.exp ((-32) + 4) ≤ 1/2 := by
        have h := Real.add_one_le_exp 28
        rw [show ((-32) + 4 : ℝ) = -28 by norm_num, Real.exp_neg]
        apply (inv_le_comm₀ (Real.exp_pos _) (by positivity)).2
        norm_num at *
        linarith
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left he
        (Finset.prod_nonneg (fun p hp => by linarith [hg p hp]))

end OMA.TotientPrimePairs
namespace OMA.TotientPrimePairs

open Finset Real Nat

noncomputable def singlePrimeWeight (p : ℕ) : ℝ := ((p - 1 : ℕ) : ℝ)⁻¹

theorem sum_singlePrimeWeight_le {V : ℕ} (hV : 2 ≤ V) :
    (∑ p ∈ Nat.primesLE V, singlePrimeWeight p) ≤ Real.log (1+Real.log V) + 6 := by
  let P := Nat.primesLE V
  have hmain : (∑ p ∈ P, (p : ℝ)⁻¹) ≤ Real.log (1+Real.log V)+4 := by
    have hpos (p : ℕ) (hp : p ∈ P) : (0:ℝ) < 1-(p:ℝ)⁻¹ := by
      apply sub_pos.mpr
      apply inv_lt_one_of_one_lt₀
      exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt
    have hc := Real.log_le_log (Finset.prod_pos (fun p hp => inv_pos.mpr (hpos p hp)))
      (primeEulerProduct_le hV)
    have hpV : (1:ℝ) < V := by exact_mod_cast hV
    rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_prod] at hc
    · have hbound : (∑ p ∈ P, (p : ℝ)⁻¹) ≤ ∑ p ∈ P, Real.log ((1-(p:ℝ)⁻¹)⁻¹) := by
        apply Finset.sum_le_sum
        intro p hp
        rw [Real.log_inv]
        linarith [Real.log_le_sub_one_of_pos (hpos p hp)]
      linarith
    · exact fun p hp => (inv_pos.mpr (hpos p hp)).ne'
  have htail : (∑ p ∈ P, 2 / ((p : ℝ)^2)) ≤ 2 := by
    have hsub : P ⊆ Icc 2 V := fun p hp =>
      Finset.mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hp).2.two_le,(Nat.mem_primesLE.mp hp).1⟩
    have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => 2 / ((p : ℝ)^2))
      hsub (by intros; positivity)
    refine h.trans ?_
    have hrewrite : (∑ p ∈ Icc 2 V, 2 / (p : ℝ)^2) =
        2 * ∑ p ∈ Icc 2 V, (1 : ℝ)/(p*p) := by
      rw [Finset.mul_sum]
      simp only [sq,mul_one_div]
    rw [hrewrite]
    have hh := mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le (X := V) (Y := 2) (by decide))
      (show (0 : ℝ) ≤ 2 by norm_num)
    norm_num at hh ⊢
    exact hh
  have hc : (∑ p ∈ P, singlePrimeWeight p) ≤
      (∑ p ∈ P, (p : ℝ)⁻¹) + ∑ p ∈ P, 2 / ((p : ℝ)^2) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p hp
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
    have hp0 : (0:ℝ) < p := by linarith
    have hp1 : (0:ℝ) < (p:ℝ)-1 := by linarith
    rw [singlePrimeWeight, Nat.cast_sub (by exact_mod_cast (show (1:ℝ) ≤ p by linarith)), Nat.cast_one]
    field_simp [hp0.ne',hp1.ne']
    nlinarith
  linarith

end OMA.TotientPrimePairs
namespace OMA.TotientPrimePairs

open Finset Real Nat ArithmeticFunction
open scoped ArithmeticFunction.omega

noncomputable def primeEulerFactor (p : ℕ) : ℝ := 1-(p : ℝ)⁻¹

theorem primeEulerFactor_bounds {p : ℕ} (hp : p.Prime) :
    0 < primeEulerFactor p ∧ primeEulerFactor p ≤ 1 := by
  unfold primeEulerFactor
  constructor
  · apply sub_pos.mpr
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  · exact sub_le_self _ (by positivity)

theorem totient_cast_euler (n : ℕ) :
    (n.totient : ℝ) = (n : ℝ) * ∏ p ∈ n.primeFactors, primeEulerFactor p := by
  have h := congrArg (fun x : ℚ => (x : ℝ)) (Nat.totient_eq_mul_prod_factors n)
  simpa [primeEulerFactor,Rat.cast_sum,Rat.cast_prod] using h

end OMA.TotientPrimePairs
end
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c660daf760d1c8aed5f8ff31efbf604df996df5e/proofs/oeis-a384336.R1.H1.lean#L3550-L3605
namespace FactorCounting
open Finset
lemma succ_pow_le {k : ℕ} (hk : 1 ≤ k) (a : ℕ) : (a + 1) ^ k ≤ k ^ k * 2 ^ a := by
  set q := a / k
  have hq : k * q ≤ a := Nat.mul_div_le a k
  have ha : a + 1 ≤ k * (q + 1) := Nat.lt_mul_div_succ a (show 0 < k by omega)
  have hq2 : q + 1 ≤ 2 ^ q := Nat.lt_two_pow_self
  calc (a + 1) ^ k ≤ (k * (q + 1)) ^ k := Nat.pow_le_pow_left ha k
    _ = k ^ k * (q + 1) ^ k := by rw [mul_pow]
    _ ≤ k ^ k * (2 ^ q) ^ k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq2 k)
    _ = k ^ k * 2 ^ (k * q) := by rw [← pow_mul, mul_comm q k]
    _ ≤ k ^ k * 2 ^ a := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hq)

lemma card_divisors_pow_le {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    m.divisors.card ^ k ≤ (k ^ k) ^ ((m.primeFactors.filter (· < 2 ^ k)).card) * m := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => simp only [Nat.divisors_zero, card_empty, mul_zero]; exact (Nat.zero_pow (by omega)).le
  | one => simp
  | prime_pow p n hp hn =>
    have hpn : (p ^ n).divisors.card = n + 1 := by
      rw [Nat.divisors_prime_pow hp]; simp
    rw [hpn, Nat.primeFactors_prime_pow (by omega) hp]
    by_cases hsmall : p < 2 ^ k
    · rw [filter_singleton, if_pos hsmall, card_singleton, pow_one]
      calc (n + 1) ^ k ≤ k ^ k * 2 ^ n := succ_pow_le hk n
        _ ≤ k ^ k * p ^ n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp.two_le n)
    · rw [filter_singleton, if_neg hsmall, card_empty, pow_zero, one_mul]
      push Not at hsmall
      calc (n + 1) ^ k ≤ (2 ^ n) ^ k := Nat.pow_le_pow_left Nat.lt_two_pow_self k
        _ = (2 ^ k) ^ n := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ ≤ p ^ n := Nat.pow_le_pow_left hsmall n
  | coprime a b ha hb hab iha ihb =>
    rw [Nat.Coprime.card_divisors_mul hab, mul_pow, Nat.Coprime.primeFactors_mul hab,
      filter_union, card_union_of_disjoint (disjoint_filter_filter hab.disjoint_primeFactors),
      pow_add]
    calc a.divisors.card ^ k * b.divisors.card ^ k
        ≤ ((k ^ k) ^ (a.primeFactors.filter (· < 2 ^ k)).card * a) *
          ((k ^ k) ^ (b.primeFactors.filter (· < 2 ^ k)).card * b) := Nat.mul_le_mul iha ihb
      _ = _ := by ring

lemma card_divisors_pow_le' {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    m.divisors.card ^ k ≤ (k ^ k) ^ (2 ^ k) * m := by
  refine (card_divisors_pow_le hk m).trans (Nat.mul_le_mul_right _ ?_)
  apply Nat.pow_le_pow_right (pow_pos (by omega) k)
  calc (m.primeFactors.filter (· < 2 ^ k)).card ≤ (range (2 ^ k)).card := by
        apply card_le_card; intro p hp; simp only [mem_filter, mem_range] at hp ⊢; exact hp.2
    _ = 2 ^ k := card_range _

end FactorCounting
namespace OMA.A277312
open OMA.TotientPrimePairs Finset Real Nat ArithmeticFunction
open scoped ArithmeticFunction.omega

noncomputable def ratio (E : ℕ) : ℝ := ∏ p ∈ E.primeFactors, (primeEulerFactor p)⁻¹

lemma ratio_pos (E : ℕ) : 0 < ratio E :=
  prod_pos fun _ h => inv_pos.mpr (primeEulerFactor_bounds (prime_of_mem_primeFactors h)).1

def goodPrimes (E V : ℕ) := (Nat.primesLE V).filter fun p => ¬ p ∣ E

def modulus (E V : ℕ) := ∏ p ∈ goodPrimes E V, p

lemma good_mem {p E V : ℕ} (hp : p ∈ goodPrimes E V) : p.Prime ∧ p ≤ V ∧ ¬p ∣ E := by
  simp only [goodPrimes, mem_filter, Nat.mem_primesLE] at hp
  exact ⟨hp.1.2,hp.1.1,hp.2⟩

lemma good_factors (E V : ℕ) : (modulus E V).primeFactors = goodPrimes E V :=
  Nat.primeFactors_prod fun _ hp => (good_mem hp).1

lemma modulus_sqfree (E V : ℕ) : Squarefree (modulus E V) := by
  apply (squarefree_primorial V).squarefree_of_dvd
  exact Finset.prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)

lemma good_prod {E V : ℕ} (hE : 0 < E) (he : 2 ∣ E) (hV : 2 ≤ V) :
    (Real.log V / ratio E)^2 ≤ ∏ p ∈ goodPrimes E V, (1-2/(p:ℝ))⁻¹ := by
  have hsmall : ∏ p ∈ (Nat.primesLE V).filter (fun p => p ∣ E), (primeEulerFactor p)⁻¹
      ≤ ratio E := by
    apply prod_le_prod_of_subset_of_one_le
    · intro p hp
      obtain ⟨h,hd⟩ := mem_filter.mp hp
      exact Nat.mem_primeFactors.mpr ⟨(Nat.mem_primesLE.mp h).2,hd,hE.ne'⟩
    · intro p hp; exact (inv_pos.mpr (primeEulerFactor_bounds (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2).1).le
    · intro p hp _
      obtain ⟨h1,h2⟩ := primeEulerFactor_bounds (prime_of_mem_primeFactors hp)
      exact one_le_inv₀ h1 |>.mpr h2
  have hlog : Real.log V / ratio E ≤ ∏ p ∈ goodPrimes E V, (primeEulerFactor p)⁻¹ := by
    have ha := primeEulerProduct_ge V
    rw [div_le_iff₀ (ratio_pos E), mul_comm]
    apply ha.trans
    rw [← prod_filter_mul_prod_filter_not _ (fun p => p ∣ E)]
    exact mul_le_mul_of_nonneg_right hsmall (prod_nonneg fun _ hp =>
      (inv_pos.mpr (primeEulerFactor_bounds (good_mem hp).1).1).le)
  have h0 : 0 ≤ Real.log V := Real.log_nonneg (by exact_mod_cast (show 1 ≤ V by omega))
  apply (pow_le_pow_left₀ (div_nonneg h0 (ratio_pos E).le) hlog 2).trans
  rw [← prod_pow]
  apply prod_le_prod (fun _ _ => sq_nonneg _)
  intro p hp
  obtain ⟨hpr,_,hd⟩ := good_mem hp
  have h2 : p ≠ 2 := by rintro rfl; contradiction
  have h3 : (2:ℝ) < p := by exact_mod_cast (show 2 < p by have := hpr.two_le; omega)
  rw [inv_pow]
  apply inv_anti₀ (sub_pos.mpr ((div_lt_one (by linarith : (0:ℝ) < p)).mpr h3))
  unfold primeEulerFactor
  rw [div_eq_mul_inv]
  nlinarith [sq_nonneg ((p:ℝ)⁻¹)]

lemma two_roots {p g b m L : ℕ} (hp : p.Prime) (hg : ¬p ∣ g) (hb : ¬p ∣ b)
    (hL : ¬p ∣ L) (he : g*m = b+L) :
    (residues (linearPair g b 1 m) p).card = 2 := by
  obtain ⟨r,hr,hr'⟩ := linear_root_nat (c := 1) hp hg
  obtain ⟨s,hs,hs'⟩ := linear_root_nat (c := m) hp hb
  have hn : r ≠ s := by
    rintro rfl
    have hd := dvd_mul_of_dvd_right ((hr' _ hr).mpr rfl) b
    have hd' := dvd_mul_of_dvd_right ((hs' _ hr).mpr rfl) g
    apply hL
    apply (Nat.dvd_add_iff_right hd).mpr
    rw [show b*(g*r+1) + L = g*(b*r+m) by linear_combination -he]
    exact hd'
  have heq : residues (linearPair g b 1 m) p = {r,s} := by
    ext t
    simp only [residues, mem_filter, mem_range, linearPair, hp.dvd_mul, mem_insert, mem_singleton]
    by_cases ht : t < p
    · simp [ht,hr' t ht,hs' t ht]
    · simp [ht,show t ≠ r by omega,show t ≠ s by omega]
  simp [heq,hn]

-- The interval sieve and its remainder estimate are adapted from
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c660daf760d1c8aed5f8ff31efbf604df996df5e/proofs/oeis-a301587.R1.H2.lean#L1669-L1767
lemma sieve_pair {g b m L E V N : ℕ} (hV : 2 ≤ V)
    (hE : 0 < E) (he2 : 2 ∣ E) (he : g*m = b+L)
    (hsep : ∀ p ∈ goodPrimes E V, ¬ p ∣ g ∧ ¬ p ∣ b ∧ ¬ p ∣ L) :
    (((range N).filter (fun n => (modulus E V).Coprime
      (linearPair g b 1 m n))).card : ℝ) ≤
      2 * N * (ratio E)^2 / (Real.log (V : ℝ))^2 + (V : ℝ)^640 := by
  let F := linearPair g b 1 m
  let K := fun _ : ℕ => 2
  let P := modulus E V
  let Z := (V : ℝ)^128
  have hP := modulus_sqfree E V
  have hZ : 1 ≤ Z := one_le_pow₀ (by exact_mod_cast (show 1 ≤ V by omega))
  have hmem (p : ℕ) (hp : p.Prime) (hd : p ∣ P) : p ∈ goodPrimes E V :=
    (good_factors E V) ▸ (Nat.mem_primeFactors.mpr ⟨hp,hd,hP.ne_zero⟩)
  have hK (p : ℕ) (hp : p.Prime) (hpdvd : p ∣ P) : 0 < K p ∧ K p < p := by
    have hd := (good_mem (hmem p hp hpdvd)).2.2
    have h2 : p ≠ 2 := by rintro rfl; contradiction
    have := hp.two_le
    unfold K; omega
  have hroots (p : ℕ) (hp : p.Prime) (hd : p ∣ P) : (residues F p).card = K p := by
    obtain ⟨h1,h2,h3⟩ := hsep p (hmem p hp hd)
    exact two_roots hp h1 h2 h3 he
  let s := intervalSieve F K N P Z hP hZ hK
  have hbound := SelbergSieve.selberg_bound_simple s
  have hprime : P.primeFactors ⊆ Nat.primesLE V := by
    rw [show P.primeFactors = goodPrimes E V from good_factors E V]
    exact filter_subset _ _
  have hnu (p : ℕ) (hp : p ∈ P.primeFactors) : s.nu p = 2/(p:ℝ) := by
    change residueDensity K p = _
    rw [residueDensity_prime (Nat.prime_of_mem_primeFactors hp)]
    norm_num [K]
  have hprod := selberg_product_lower s hV rfl hprime fun p hp => (hnu p hp).le
  have hprod' : (Real.log V / ratio E)^2 / 2 ≤ s.selbergBoundingSum := by
    refine le_trans (div_le_div_of_nonneg_right (good_prod hE he2 hV) (by norm_num)) ?_
    have heq : (∏ p ∈ goodPrimes E V, (1-2/(p:ℝ))⁻¹) =
        ∏ p ∈ P.primeFactors, (1-s.nu p)⁻¹ := by
      rw [← good_factors]
      exact prod_congr rfl fun p hp => by rw [hnu p hp]
    rw [heq]
    exact hprod
  have hlog : 0 < Real.log (V:ℝ) := Real.log_pos (by exact_mod_cast hV)
  have hr := ratio_pos E
  have hmain : s.totalMass / s.selbergBoundingSum ≤
      2 * N * (ratio E)^2 / (Real.log (V:ℝ))^2 := by
    refine (div_le_div_of_nonneg_left (by change (0:ℝ) ≤ N; positivity)
      (by positivity) hprod').trans ?_
    change (N:ℝ) / _ ≤ _
    field_simp
    exact le_rfl
  have herror :
      (∑ d ∈ P.divisors, if (d:ℝ) ≤ Z then (3:ℝ)^ω d * |s.rem d| else 0) ≤ (V:ℝ)^640 := by
    rw [← Finset.sum_filter]
    let D := P.divisors.filter (fun d : ℕ => (d:ℝ) ≤ Z)
    have hrem (d : ℕ) (hd : d ∈ D) : |s.rem d| ≤ Z := by
      obtain ⟨hdiv,hle⟩ := Finset.mem_filter.mp hd
      have hdP := Nat.dvd_of_mem_divisors hdiv
      have hdsq := hP.squarefree_of_dvd hdP
      let R := residues F d
      have hR : R ⊆ range d := Finset.filter_subset _ _
      have hclasses (n : ℕ) : d ∣ F n ↔ n%d ∈ R := by
        have hdpos : 0 < d := Nat.pos_of_ne_zero hdsq.ne_zero
        change d ∣ F n ↔ n%d ∈ (range d).filter (fun x => d ∣ F x)
        simp only [Finset.mem_filter,Finset.mem_range,Nat.mod_lt _ hdpos,true_and]
        exact linearPair_periodic g b 1 m d n (n%d) (by simp [Nat.ModEq])
      have hRcard : R.card = ∏ p ∈ d.primeFactors, K p := by
        rw [residues_card_crt F (linearPair_periodic g b 1 m) hdsq]
        exact Finset.prod_congr rfl fun p hp =>
          hroots p (Nat.prime_of_mem_primeFactors hp) ((Nat.dvd_of_mem_primeFactors hp).trans hdP)
      exact (intervalSieve_abs_rem_le F K N P Z hP hZ hK hdP R hR hclasses hRcard).trans
        ((by exact_mod_cast (Finset.card_le_card hR).trans_eq (Finset.card_range d) :
          (R.card : ℝ) ≤ d).trans hle)
    calc
      _ ≤ ∑ d ∈ D, (3:ℝ)^ω d * Z := by
        apply Finset.sum_le_sum
        intro d hd
        exact mul_le_mul_of_nonneg_left (hrem d hd) (by positivity)
      _ ≤ Z * (Z * (1+Real.log Z)^3) := by
        rw [← Finset.sum_mul,mul_comm Z]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        dsimp [D]
        rw [Finset.sum_filter]
        exact Aux.sum_pow_cardDistinctFactors_le_self_mul_log_pow (h := 3) Z hZ hP
      _ ≤ Z * (Z * Z^3) := by
        have h1 : 0 ≤ 1+Real.log Z := by linarith [Real.log_nonneg hZ]
        have h2 : 1+Real.log Z ≤ Z := by linarith [Real.log_le_sub_one_of_pos (show 0 < Z by positivity)]
        gcongr
      _ = _ := by dsimp [Z]; ring
  rw [intervalSieve_siftedSum F K N P Z hP hZ hK] at hbound
  exact hbound.trans (add_le_add hmain herror)

lemma sieve_bound {g b m L V N : ℕ} (hV : 2 ≤ V) (hg : 0 < g) (hb : 0 < b)
    (hL : 0 < L) (he : g*m = b+L) :
    (((range N).filter (fun n => (modulus (2*g*b*L) V).Coprime
      (linearPair g b 1 m n))).card : ℝ) ≤
      2 * N * (ratio (2*g*b*L))^2 / (Real.log (V : ℝ))^2 + (V : ℝ)^640 := by
  apply sieve_pair hV (by positivity) (by simp [mul_assoc]) he
  intro p hp
  obtain ⟨hpr,_,hn⟩ := good_mem hp
  simp only [hpr.dvd_mul,not_or] at hn
  exact ⟨hn.1.1.2,hn.1.2,hn.2⟩

end OMA.A277312
namespace OMA.A277312
open OMA.TotientPrimePairs Finset Real Nat ArithmeticFunction

lemma ratio_mono {m n : ℕ} (hd : m ∣ n) (hn : 0 < n) : ratio m ≤ ratio n := by
  apply prod_le_prod_of_subset_of_one_le (primeFactors_mono hd hn.ne')
  · exact fun _ hp => (inv_pos.mpr (primeEulerFactor_bounds (prime_of_mem_primeFactors hp)).1).le
  · intro p hp _
    obtain ⟨h1,h2⟩ := primeEulerFactor_bounds (prime_of_mem_primeFactors hp)
    exact (one_le_inv₀ h1).mpr h2

lemma ratio_totient {n : ℕ} (_hn : 0 < n) : ratio n * (n.totient:ℝ) = n := by
  rw [totient_cast_euler, ratio, prod_inv_distrib, mul_left_comm,
    inv_mul_cancel₀ (prod_pos fun _ hp =>
      (primeEulerFactor_bounds (prime_of_mem_primeFactors hp)).1).ne', mul_one]

lemma divsum {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors, (d:ℝ)⁻¹ ≤ ratio n := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  calc
    _ = ∑ d ∈ n.divisors, (↑(n/d) : ℝ) / n := by
      refine sum_congr rfl fun d hd => ?_
      have hd' : (0:ℝ) < d := by exact_mod_cast Nat.pos_of_mem_divisors hd
      rw [Nat.cast_div (dvd_of_mem_divisors hd) hd'.ne']
      field_simp
    _ = ∑ d ∈ n.divisors, (d:ℝ) / n := Nat.sum_div_divisors n (fun a => (a:ℝ)/n)
    _ ≤ ∑ d ∈ n.divisors, ratio n * (d.totient:ℝ) / n := by
      refine sum_le_sum fun d hd => div_le_div_of_nonneg_right ?_ hn'.le
      calc
        _ = ratio d * (d.totient:ℝ) := (ratio_totient (Nat.pos_of_mem_divisors hd)).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right (ratio_mono (dvd_of_mem_divisors hd) hn) (by positivity)
    _ = ratio n := by
      rw [← sum_div, ← mul_sum, ← Nat.cast_sum, Nat.sum_totient]
      field_simp

lemma primeCard {n : ℕ} (hn : 0 < n) :
    (n.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log n := by
  have h : 2 ^ n.primeFactors.card ≤ n := calc
    _ = ∏ _p ∈ n.primeFactors, 2 := by simp
    _ ≤ ∏ p ∈ n.primeFactors, p := prod_le_prod' fun _ hp => (prime_of_mem_primeFactors hp).two_le
    _ ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd _)
  have h' := Real.log_le_log (by positivity : (0:ℝ) < 2 ^ n.primeFactors.card)
    (show (2:ℝ) ^ n.primeFactors.card ≤ n by exact_mod_cast h)
  rwa [Real.log_pow] at h'

noncomputable def W (X : ℕ) := Real.exp 14 * (8 + Real.log (1 + Real.log X))

lemma W_large {X : ℕ} (hX : 1 ≤ X) :
    7 + Real.log (1 + Real.log X) ≤ W X := by
  have hl := Real.log_nonneg (show (1:ℝ) ≤ X by exact_mod_cast hX)
  have hl' := Real.log_nonneg (show 1 ≤ 1 + Real.log X by linarith)
  unfold W
  nlinarith [Real.add_one_le_exp 14]

lemma W_pos {X : ℕ} (hX : 1 ≤ X) : 0 < W X := by
  have hl := Real.log_nonneg (show (1:ℝ) ≤ X by exact_mod_cast hX)
  have hl' := Real.log_nonneg (show 1 ≤ 1 + Real.log X by linarith)
  linarith [W_large hX]

lemma ratio_bound {n X : ℕ} (hX : 1 ≤ X) (hn : 0 < n) (hu : n ≤ X^5) :
    ratio n ≤ W X := by
  let M := ⌈Real.log X⌉₊ + 2
  let S := n.primeFactors.filter fun p => ¬p ≤ M
  have hM : 2 ≤ M := by unfold M; omega
  have hM0 : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hl := Real.log_nonneg (show (1:ℝ) ≤ X by exact_mod_cast hX)
  have hM' : Real.log X ≤ M := by unfold M; push_cast; linarith [Nat.le_ceil (Real.log X)]
  have hcard : (S.card:ℝ) ≤ 10 * (M:ℝ) := by
    have h := Real.log_le_log (by positivity : (0:ℝ) < n)
      (show (n:ℝ) ≤ (X:ℝ)^5 by exact_mod_cast hu)
    rw [Real.log_pow] at h
    have hle : (S.card:ℝ) ≤ n.primeFactors.card := by
      exact_mod_cast card_le_card (filter_subset _ _)
    norm_num at h
    nlinarith [primeCard hn, Real.log_two_gt_d9, Nat.cast_nonneg (α := ℝ) n.primeFactors.card]
  have ht : ∏ p ∈ S, (primeEulerFactor p)⁻¹ ≤ Real.exp 10 := by
    calc
      _ ≤ ∏ _p ∈ S, Real.exp ((M:ℝ)⁻¹) := by
        apply prod_le_prod
        · intro p hp
          exact (inv_pos.mpr (primeEulerFactor_bounds
            (prime_of_mem_primeFactors (mem_filter.mp hp).1)).1).le
        intro p hp
        have hp' : M + 1 ≤ p := Nat.lt_of_not_ge (mem_filter.mp hp).2
        have hp1 : (M:ℝ)+1 ≤ p := by exact_mod_cast hp'
        have hp0 : (0:ℝ) < p := by linarith
        have hp2 : 0 < (p:ℝ)-1 := by linarith
        calc
          _ = ((p:ℝ)-1)⁻¹ + 1 := by
            unfold primeEulerFactor; field_simp; ring
          _ ≤ (M:ℝ)⁻¹ + 1 := by gcongr; linarith
          _ ≤ _ := Real.add_one_le_exp _
      _ ≤ _ := by
        rw [prod_const, ← Real.exp_nat_mul, Real.exp_le_exp, ← div_eq_mul_inv]
        exact (div_le_iff₀ hM0).mpr hcard
  have hsmall : ∏ p ∈ n.primeFactors.filter (· ≤ M), (primeEulerFactor p)⁻¹ ≤
      Real.exp 4 * (1 + Real.log M) := by
    refine le_trans ?_ (primeEulerProduct_le hM)
    apply prod_le_prod_of_subset_of_one_le
    · intro p hp
      exact mem_primesLE.mpr ⟨(mem_filter.mp hp).2,prime_of_mem_primeFactors (mem_filter.mp hp).1⟩
    · intro p hp
      exact (inv_pos.mpr (primeEulerFactor_bounds (prime_of_mem_primeFactors (mem_filter.mp hp).1)).1).le
    · intro p hp _
      obtain ⟨h1,h2⟩ := primeEulerFactor_bounds (mem_primesLE.mp hp).2
      exact (one_le_inv₀ h1).mpr h2
  have hml : 1 + Real.log M ≤ 8 + Real.log (1 + Real.log X) := by
    have hmle : (M:ℝ) ≤ 3*(1+Real.log X) := by
      unfold M; push_cast; linarith [Nat.ceil_lt_add_one hl]
    have ht' := Real.log_le_log hM0 hmle
    rw [Real.log_mul (by norm_num) (by positivity)] at ht'
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]
  rw [ratio, ← prod_filter_mul_prod_filter_not _ (fun p => p ≤ M)]
  have hlog := Real.log_nonneg (show (1:ℝ) ≤ M by exact_mod_cast (show 1 ≤ M by omega))
  refine (mul_le_mul hsmall ht (by exact prod_nonneg fun _ hp =>
      (inv_pos.mpr (primeEulerFactor_bounds (prime_of_mem_primeFactors (mem_filter.mp hp).1)).1).le)
      (by positivity)).trans ?_
  rw [mul_right_comm, ← Real.exp_add, show (4:ℝ)+10 = 14 by norm_num]
  exact mul_le_mul_of_nonneg_left hml (by positivity)

end OMA.A277312
namespace OMA.A277312
open OMA.TotientPrimePairs Finset Real Nat ArithmeticFunction

def row (X V m g : ℕ) : Finset ℕ :=
  let b := g*m - carmichael m
  ((range (X/(m*g)+1)).filter fun t =>
    (modulus (2*g*b*carmichael m) V).Coprime (linearPair g b 1 m t)).image fun t => b*t+m

def divs (X m : ℕ) := (carmichael m).divisors.filter fun g => m*g ≤ X

def anyCover (X V : ℕ) (A : Finset ℕ) := A.biUnion fun m =>
  (divs X m).biUnion (row X V m)

lemma coprime_big {p E V : ℕ} (hp : p.Prime) (h : V < p) : (modulus E V).Coprime p := by
  apply Nat.Coprime.symm
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  have hm := Nat.mem_primeFactors.mpr ⟨hp,hd,(modulus_sqfree E V).ne_zero⟩
  rw [good_factors] at hm
  exact h.not_ge (good_mem hm).2.1

lemma row_data {p k X V : ℕ} (hV : 2 ≤ V) (hp : p.Prime) (hpV : V < p)
    (hpk : p < k) (hX : k ≤ X) (hs : Squarefree k)
    (he : k - carmichael k = p) (hn : ¬ k.Prime)
    (hqex : ∃ q ∈ k.primeFactors, V^1000 < q)
    : ∃ m ∈ Icc 3 (X / V^1000), Squarefree m ∧
      ∃ q, q.Prime ∧ k=m*q ∧ q = k.primeFactors.sup id ∧ ∃ g ∈ divs X m, g = Nat.gcd (carmichael m) (q-1) ∧ V < q ∧
        ∃ t ∈ range (X/(m*g)+1), g*t+1=q ∧ (g*m-carmichael m)*t+m=p := by
  obtain ⟨q₀,h₀,hv₀⟩ := hqex
  obtain ⟨q,hqk,heq⟩ := Finset.exists_mem_eq_sup k.primeFactors ⟨q₀,h₀⟩ id
  have hqV : V^1000 < q := hv₀.trans_le ((le_sup (f:=id) h₀).trans_eq heq)
  have hq := Nat.prime_of_mem_primeFactors hqk
  have hvq : V < q := lt_of_le_of_lt (Nat.le_self_pow (by decide) V) hqV
  obtain ⟨m,hm⟩ := Nat.dvd_of_mem_primeFactors hqk
  rw [mul_comm] at hm
  subst k
  have hoo := lam_even (show 2 < m*q by omega)
  have hop := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have ho := Nat.odd_mul.mp (show Odd (m*q) from Nat.odd_iff.mpr (by omega))
  have hm : 2 < m := by
    have hne : m ≠ 1 := by rintro rfl; simp [hq] at hn
    have := Nat.odd_iff.mp ho.1
    omega
  let L := carmichael m
  let g := Nat.gcd L (q-1)
  have hL : 0 < L := lam_pos (by omega)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hL
  obtain ⟨t,ht⟩ : g ∣ q-1 := Nat.gcd_dvd_right ..
  have ht' : g*t+1 = q := by omega
  have hmg : m*g ≤ X := (Nat.mul_le_mul_left m
    ((Nat.le_of_dvd (by omega) (show g ∣ q-1 from Nat.gcd_dvd_right ..)).trans
      (Nat.sub_le ..))).trans hX
  have hgd : g ∈ divs X m := mem_filter.mpr
    ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left .., hL.ne'⟩,hmg⟩
  have hl : carmichael (m*q) = L*t := by
    rw [carmichael_mul (Nat.coprime_of_squarefree_mul hs),lam_prime hq (by omega)]
    apply Nat.eq_of_mul_eq_mul_left hg
    calc
      g * Nat.lcm (carmichael m) (q-1) = L * (q-1) := Nat.gcd_mul_lcm ..
      _ = g * (L*t) := by rw [ht]; ring
  let b := g*m - L
  have hb : b + L = g*m := Nat.sub_add_cancel
    (le_trans (lam_lt (show 1 < m by omega)).le (Nat.le_mul_of_pos_left _ hg))
  have hpt : b*t+m = p := by
    have hh : m*q = b*t+m + L*t := by
      rw [← ht']
      rw [mul_add,mul_one, ← mul_assoc, mul_comm m g, ← hb]; ring
    rw [hl,hh, Nat.add_sub_cancel] at he
    exact he
  refine ⟨m,mem_Icc.mpr ⟨hm,(Nat.le_div_iff_mul_le (by positivity : 0 < V^1000)).mpr
    ((Nat.mul_le_mul_left m hqV.le).trans hX)⟩,hs.of_mul_left,q,hq,rfl,heq.symm,g,hgd,rfl,
    hvq,t,?_,ht',hpt⟩
  · rw [mem_range,Nat.lt_succ_iff,Nat.le_div_iff_mul_le (by positivity)]
    rw [mul_comm, mul_assoc, show g*t = q-1 by omega]
    exact (Nat.mul_le_mul_left _ (Nat.sub_le ..)).trans hX

lemma row_mem_prime {p k X V : ℕ} (hV : 2 ≤ V) (hp : p.Prime) (hpV : V < p)
    (hpk : p < k) (hX : k ≤ X) (hs : Squarefree k)
    (he : k - carmichael k = p) (hn : ¬ k.Prime)
    (hqex : ∃ q ∈ k.primeFactors, V^1000 < q)
    : ∃ m ∈ Icc 3 (X / V^1000), Squarefree m ∧
      ∃ q, q.Prime ∧ k=m*q ∧ ∃ g ∈ divs X m, g = Nat.gcd (carmichael m) (q-1) ∧ p ∈ row X V m g := by
  obtain ⟨m,hm,hms,q,hq,hk,_,g,hg,hgd,hvq,t,ht,ht',hpt⟩ :=
    row_data hV hp hpV hpk hX hs he hn hqex
  let b := g*m - carmichael m
  refine ⟨m,hm,hms,q,hq,hk,g,hg,hgd,mem_image.mpr ⟨t,mem_filter.mpr ⟨ht,?_⟩,hpt⟩⟩
  · change (modulus _ _).Coprime ((g*t+1)*((g*m-carmichael m)*t+m))
    rw [ht',hpt]
    exact (coprime_big hq hvq).mul_right (coprime_big hp hpV)

lemma anyCover_mem_prime {p k X V : ℕ} {A : Finset ℕ} (hV : 2 ≤ V) (hp : p.Prime) (hpV : V < p)
    (hpk : p < k) (hX : k ≤ X) (hs : Squarefree k)
    (he : k - carmichael k = p) (hn : ¬ k.Prime)
    (hqex : ∃ q ∈ k.primeFactors, V^1000 < q)
    (ha : ∀ m : ℕ, 2 < m → Squarefree m → m ∣ k → m * V ^ 1000 ≤ X → ∀ q, q.Prime → k = m*q → m ∈ A) :
    p ∈ anyCover X V A := by
  obtain ⟨m,hm,hms,q,hq,heq,g,hg,_,hrow⟩ := row_mem_prime hV hp hpV hpk hX hs he hn hqex
  obtain ⟨hl,hu⟩ := mem_Icc.mp hm
  have hd : m ∣ k := heq.symm ▸ dvd_mul_right ..
  exact mem_biUnion.mpr ⟨m,ha m hl hms hd ((Nat.le_div_iff_mul_le
    (by positivity : 0 < V^1000)).mp hu) q hq heq,mem_biUnion.mpr ⟨g,hg,hrow⟩⟩

lemma anyCover_mem {p k X V : ℕ} {A : Finset ℕ} (hV : 2 ≤ V) (hp : p.Prime) (hpV : V < p)
    (hpk : p < k) (hX : k ≤ X) (hs : Squarefree k)
    (he : k - carmichael k = p) (hn : ¬ k.Prime)
    (hqex : ∃ q ∈ k.primeFactors, V^1000 < q)
    (ha : ∀ m : ℕ, 2 < m → Squarefree m → m ∣ k → m * V ^ 1000 ≤ X → m ∈ A) :
    p ∈ anyCover X V A := by
  exact anyCover_mem_prime hV hp hpV hpk hX hs he hn hqex
    (fun m hm hs hd h _ _ _ => ha m hm hs hd h)

lemma row_count {X V m g : ℕ} (hX : 2 ≤ X) (hV : 2 ≤ V) (hm : 2 < m)
    (hd : g ∈ divs X m) :
    ((row X V m g).card:ℝ) ≤
      (4 * X * W X ^ 2 / (Real.log V)^2) * (m:ℝ)⁻¹ * (g:ℝ)⁻¹ + (V:ℝ)^640 := by
  obtain ⟨hgd,hmg⟩ := mem_filter.mp hd
  have hg := Nat.pos_of_mem_divisors hgd
  have hL := lam_pos (show 0 < m by omega)
  have hl := lam_lt (show 1 < m by omega)
  let b := g*m - carmichael m
  have hgm : g*m = b + carmichael m := (Nat.sub_add_cancel
    (hl.le.trans (Nat.le_mul_of_pos_left m hg))).symm
  have hb : 0 < b := by have := Nat.le_mul_of_pos_left m hg; omega
  have hE : 2*g*b*carmichael m ≤ X^5 := by
    have hg' := (Nat.le_mul_of_pos_left g (show 0 < m by omega)).trans hmg
    have hm' := (Nat.le_mul_of_pos_right m hg).trans hmg
    have hb' : b ≤ X := (Nat.sub_le _ _).trans ((mul_comm g m).le.trans hmg)
    calc
      _ ≤ X*X*X*X := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hX hg') hb') (hl.le.trans hm')
      _ = X^4 := by ring
      _ ≤ X^5 := Nat.pow_le_pow_right (by omega) (by decide)
  have hr := ratio_bound (show 1 ≤ X by omega)
    (show 0 < 2*g*b*carmichael m by positivity) hE
  have hN : ((X/(m*g)+1:ℕ):ℝ) * (m*g:ℝ) ≤ 2 * (X:ℝ) := by
    have ht : (X/(m*g)+1)*(m*g) ≤ 2*X := by
      rw [add_mul, one_mul]; have := Nat.div_mul_le_self X (m*g); omega
    exact_mod_cast ht
  unfold row
  refine le_trans (Nat.cast_le.mpr card_image_le)
    ((sieve_bound hV hg hb hL hgm).trans (add_le_add_left ?_ _))
  have h0 := ratio_pos (2*g*b*carmichael m)
  have hv0 := Real.log_pos (by exact_mod_cast hV : (1:ℝ) < V)
  have hm0 : 0 < m := by omega
  calc
    _ ≤ 2 * ((X/(m*g)+1:ℕ):ℝ) * W X ^ 2 / (Real.log V)^2 := by gcongr
    _ ≤ _ := by
      have ht := mul_le_mul_of_nonneg_right hN (sq_nonneg (W X))
      field_simp
      nlinarith only [ht]

lemma divs_count {X m : ℕ} (hX : 2 ≤ X) (hm : 2 < m) (h : m ≤ X) :
    ∑ g ∈ divs X m, (g:ℝ)⁻¹ ≤ W X := by
  have hl := lam_pos (show 0 < m by omega)
  refine le_trans ?_ ((divsum hl).trans (ratio_bound (by omega) hl ?_))
  · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
  · exact (lam_lt (show 1 < m by omega)).le.trans (h.trans (Nat.le_self_pow (by decide) X))

def rowUnion (F : ℕ → ℕ → ℕ → ℕ → Finset ℕ) (X V : ℕ) (A : Finset ℕ) :=
  A.biUnion fun m => (divs X m).biUnion (F X V m)

lemma fibers_count_for {F : ℕ → ℕ → ℕ → ℕ → Finset ℕ}
    (hF : ∀ {X V m g : ℕ}, 2 < m → g ∈ divs X m → (F X V m g).card ≤ (row X V m g).card)
    {X V m : ℕ} (hX : 2 ≤ X) (hV : 2 ≤ V) (hm : 2 < m) (h : m ≤ X)
    (hτ : (divs X m).card ≤ V^350) :
    (((divs X m).biUnion (F X V m)).card : ℝ) ≤
    (4 * X * W X ^ 3 / (Real.log V)^2) * (m:ℝ)⁻¹ + (V:ℝ)^990 := by
  refine le_trans (Nat.cast_le.mpr card_biUnion_le) ?_
  rw [Nat.cast_sum]
  refine (sum_le_sum (fun _ hd => (Nat.cast_le.mpr (hF hm hd)).trans (row_count hX hV hm hd))).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  apply _root_.add_le_add
  · refine (mul_le_mul_of_nonneg_left (divs_count hX hm h) (by positivity :
      0 ≤ (4 * (X:ℝ) * W X ^ 2 / (Real.log V)^2) * (m:ℝ)⁻¹)).trans ?_
    exact le_of_eq (by ring)
  · have hc : ((divs X m).card:ℝ) ≤ (V:ℝ)^350 := by exact_mod_cast hτ
    exact (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (V:ℝ)^640)).trans
      (le_of_eq (by rw [← pow_add]))

lemma rowUnion_count {F : ℕ → ℕ → ℕ → ℕ → Finset ℕ}
    (hF : ∀ {X V m g : ℕ}, 2 < m → g ∈ divs X m → (F X V m g).card ≤ (row X V m g).card)
    {X V : ℕ} (hX : 2 ≤ X) (hV : 2 ≤ V)
    (hτ : ∀ m ≤ X, (divs X m).card ≤ V^350) {A : Finset ℕ} (ha : A ⊆ Icc 3 (X / V^1000)) :
    ((rowUnion F X V A).card : ℝ) ≤
    4 * X * W X ^ 3 * (∑ m ∈ A, (m:ℝ)⁻¹) / (Real.log V)^2 + (X:ℝ)/(V:ℝ)^10 := by
  have hV0 : 0 < V := by omega
  unfold rowUnion
  refine le_trans (Nat.cast_le.mpr card_biUnion_le) ?_
  rw [Nat.cast_sum]
  have hstep (m : ℕ) (hm : m ∈ A) :
      (((divs X m).biUnion (F X V m)).card : ℝ) ≤
        (4 * X * W X ^ 3 / (Real.log V)^2) * (m:ℝ)⁻¹ + (V:ℝ)^990 := by
    obtain ⟨hl,hu⟩ := mem_Icc.mp (ha hm)
    have h := hu.trans (Nat.div_le_self ..)
    exact fibers_count_for hF hX hV hl h (hτ m h)
  refine (sum_le_sum hstep).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  apply _root_.add_le_add
  · exact le_of_eq (by ring)
  · have hc : (A).card ≤ X / V^1000 :=
      (card_le_card ha).trans (by rw [Nat.card_Icc]; generalize X / V^1000 = u; omega)
    have hh : ((A).card:ℝ) * (V:ℝ)^1000 ≤ X := by
      exact_mod_cast (Nat.le_div_iff_mul_le (by positivity)).mp hc
    rw [le_div_iff₀ (by positivity), mul_assoc, ← pow_add]
    exact hh

end OMA.A277312
namespace OMA.A277312
open Finset Real Filter Asymptotics ArithmeticFunction

lemma W_eventual (k : ℕ) {C : ℝ} (_hc : 0 < C) :
    ∀ᶠ X : ℕ in atTop, C * W X ^ k ≤ Real.log X := by
  let u (X : ℕ) := 8 + Real.log (1 + Real.log X)
  have ht : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hu : Tendsto u atTop atTop := by
    unfold u
    exact tendsto_atTop_add_const_left _ _ (Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_left _ _ ht))
  have h := (isLittleO_pow_exp_atTop (n := k)).const_mul_left (2 * Real.exp 8 * C * Real.exp 14 ^ k)
  filter_upwards [hu.eventually (h.bound (by norm_num : (0:ℝ) < 1)),
    ht.eventually (eventually_ge_atTop 1)] with X hX hx
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),one_mul] at hX
  have he : Real.exp (u X) = Real.exp 8 * (1 + Real.log X) := by
    unfold u; rw [Real.exp_add,Real.exp_log (by linarith : 0 < 1 + Real.log X)]
  have hh := (le_abs_self _).trans hX
  rw [he] at hh
  change C * (Real.exp 14 * u X)^k ≤ Real.log X
  rw [mul_pow]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2 * Real.exp 8)
  nlinarith only [hh, mul_le_mul_of_nonneg_left hx (Real.exp_pos 8).le]

lemma prime_lower :
    ∀ᶠ X : ℕ in atTop, (X:ℝ) / (8 * Real.log X) ≤
      ((Nat.primesLE ⌊(X:ℝ)/2⌋₊).card:ℝ) := by
  have ht := (Real.isLittleO_log_id_atTop.bound (by norm_num : (0:ℝ) < 1/16))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ht,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop 16)] with X h hX
  rw [Real.norm_eq_abs, Real.norm_eq_abs, id_eq, abs_of_nonneg (Nat.cast_nonneg X : (0:ℝ) ≤ X)] at h
  have hx : 1 < (X:ℝ)/2 := by linarith
  have hlog := Real.log_pos hx
  have hl := Real.log_le_log (by positivity : 0 < (X:ℝ)/2) (by linarith : (X:ℝ)/2 ≤ X)
  have hu := Real.log_le_log (by positivity : 0 < (X:ℝ)/2+2) (by linarith : (X:ℝ)/2+2 ≤ X)
  rw [Nat.primesLE_card_eq_primeCounting]
  refine le_trans ?_ (Chebyshev.pi_ge' hx)
  have hlow : (X:ℝ)/8 ≤ ((X:ℝ)/2-1)*Real.log 2 - Real.log (X/2+2) := by
    nlinarith [le_abs_self (Real.log X),Real.log_two_gt_d9]
  rw [← div_div]
  exact div_le_div₀ (by linarith) hlow hlog hl

def exponentR (R : ℕ) := 1000*(R+1)
def levelR (R : ℕ) : ℕ := 2^(2^(4*(R+1)):ℕ)
def sizeR (R : ℕ) := levelR R ^ exponentR R

lemma level_ge (R : ℕ) : 2 ≤ levelR R := Nat.le_self_pow (by positivity) _

lemma level_tendsto : Tendsto levelR atTop atTop := by
  apply tendsto_atTop_mono (f := id) _ tendsto_id
  intro R
  have h := Nat.lt_two_pow_self (n := 4*(R+1))
  have h' := Nat.lt_two_pow_self (n := 2^(4*(R+1)))
  change R ≤ 2^(2^(4*(R+1)):ℕ)
  omega

lemma size_tendsto : Tendsto sizeR atTop atTop :=
  tendsto_atTop_mono (fun R => Nat.le_self_pow (show exponentR R ≠ 0 by
    unfold exponentR; omega) (levelR R)) level_tendsto

lemma divs_uniform {R m : ℕ} (hR : 4 ≤ R) (h : m ≤ sizeR R) :
    (divs (sizeR R) m).card ≤ levelR R ^ 350 := by
  let j := 3*(R+1)
  let V := levelR R
  have hj : 1 ≤ j := by unfold j; omega
  have hv := level_ge R
  have hj' : j ≤ 2^(R+1) := by
    unfold j
    clear h hv hj
    induction R, hR using Nat.le_induction with
    | base => decide
    | succ n h ih => rw [pow_succ _ (n+1)]; omega
  have hpow : (j^j)^(2^j) ≤ V^j := by
    rw [← pow_mul, mul_comm j, pow_mul]
    apply Nat.pow_le_pow_left
    calc
      j^(2^j) ≤ (2^j)^(2^j) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = 2^(j*2^j) := (pow_mul ..).symm
      _ ≤ 2^(2^(R+1)*2^j) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hj')
      _ = V := by rw [← pow_add, show R+1+j = 4*(R+1) by unfold j; omega]; rfl
  have hL : carmichael m ≤ sizeR R := by
    by_cases hm : m = 0
    · simp [hm]
    exact (Nat.le_of_dvd (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hm))
      (carmichael_dvd_totient m)).trans ((Nat.totient_le m).trans h)
  refine le_trans (card_filter_le _ _) ?_
  apply le_of_pow_le_pow_left₀ (show j ≠ 0 by omega) (Nat.zero_le _)
  refine (FactorCounting.card_divisors_pow_le' hj _).trans ((Nat.mul_le_mul hpow hL).trans ?_)
  change V^j * V^exponentR R ≤ (V^350)^j
  rw [← pow_add, ← pow_mul]
  exact Nat.pow_le_pow_right (lt_of_lt_of_le (by decide) hv) (by unfold j exponentR; omega)

lemma log_sizes (R : ℕ) :
    Real.log (levelR R) = (2:ℝ)^(4*(R+1)) * Real.log 2 ∧
    Real.log (sizeR R) = exponentR R * Real.log (levelR R) := by
  simp only [sizeR,levelR, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, and_self]

lemma log_size_low (R : ℕ) :
    (2:ℝ)^(4*(R+1)) ≤ Real.log (sizeR R) := by
  rw [(log_sizes R).2,(log_sizes R).1, mul_left_comm]
  apply le_mul_of_one_le_right (by positivity)
  have h : (2:ℝ) ≤ exponentR R := by exact_mod_cast (show 2 ≤ exponentR R by unfold exponentR; omega)
  nlinarith [Real.log_two_gt_d9]

lemma exponent_le_W (R : ℕ) : (exponentR R:ℝ) ≤ W (sizeR R) := by
  have h := log_size_low R
  have ht := Real.log_le_log (by positivity : (0:ℝ) < 2^(4*(R+1)))
    (show (2:ℝ)^(4*(R+1)) ≤ 1+Real.log (sizeR R) by linarith)
  rw [Real.log_pow] at ht
  unfold exponentR W
  push_cast at *
  have he : 1000 ≤ Real.exp 14 := by
    have h2 := Real.log_two_lt_d9
    have hh : Real.log ((2:ℝ)^10) ≤ 14 := by rw [Real.log_pow]; norm_num; linarith
    exact le_trans (by norm_num : (1000:ℝ) ≤ 2^10) ((Real.log_le_iff_le_exp (by norm_num)).mp hh)
  have h' : (R:ℝ) + 1 ≤ 8 + Real.log (1+Real.log (sizeR R)) := by
    nlinarith [Real.log_two_gt_d9, Nat.cast_nonneg (α:=ℝ) R]
  exact mul_le_mul he h' (by positivity) (by positivity)

lemma log_size_upper :
    ∀ᶠ R : ℕ in atTop, Real.log (sizeR R) ≤ (2:ℝ)^(5*R) := by
  have h := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) 1 (by norm_num : (1:ℝ) < 2))
    |>.bound (by norm_num : (0:ℝ) < 1/32000)
  filter_upwards [h,eventually_ge_atTop 1] with R h hr
  rw [pow_one,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)] at h
  rw [(log_sizes R).2,(log_sizes R).1,show 5*R = R+4*R by omega,pow_add,
    show 4*(R+1) = 4*R+4 by omega,pow_add]
  have ha : (exponentR R:ℝ) * 2^4 ≤ (2:ℝ)^R := by
    unfold exponentR; push_cast
    linarith [show (1:ℝ) ≤ R by exact_mod_cast hr]
  have ha' : (exponentR R:ℝ) * 2^4 * Real.log 2 ≤ (2:ℝ)^R :=
    le_trans (mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9])) ha
  have ht := mul_le_mul_of_nonneg_right ha' (show 0 ≤ (2:ℝ)^(4*R) by positivity)
  linarith only [ht]

lemma log_size_level (R : ℕ) : 64 * (2:ℝ)^(5*R) ≤ levelR R := by
  have h : 6 + 5*R ≤ 2^(4*(R+1)) := by
    induction R with
    | zero => decide
    | succ n ih =>
      rw [show 4*(n+1+1) = 4*(n+1)+4 by omega,pow_add]
      omega
  rw [show (64:ℝ) = 2^6 by norm_num, ← pow_add]
  unfold levelR
  exact_mod_cast Nat.pow_le_pow_right (show 0 < 2 by decide) h

end OMA.A277312
namespace OMA.A277312
open ArithmeticFunction Finset Filter Real OMA.S_oeis_a277312

lemma lam_many {k R : ℕ} (hk : 2 < k) (ho : Odd k) (hs : Squarefree k)
    (hr : R < k.primeFactors.card) : 2^R * carmichael k < k := by
  induction R generalizing k with
  | zero => simpa using lam_lt (show 1 < k by omega)
  | succ R ih =>
    have hn : ¬ k.Prime := by
      intro hp
      rw [hp.primeFactors, card_singleton] at hr
      omega
    obtain ⟨m,q,hm,hq,hq2,rfl⟩ := factor_composite hk ho hn
    have hc := Nat.coprime_of_squarefree_mul hs
    rw [hc.primeFactors_mul,hq.primeFactors] at hr
    have hlim := card_union_le m.primeFactors {q}
    rw [card_singleton] at hlim
    have hm' := ih hm (Nat.odd_mul.mp ho).1 hs.of_mul_left (by omega)
    obtain ⟨h,_,hh,he⟩ := cofactor hm hq hq2 hc
    rw [he, pow_succ, ← mul_assoc, mul_assoc (2^R) 2 h]
    exact Nat.mul_lt_mul_of_lt_of_le ((Nat.mul_le_mul_left _ hh).trans_lt hm')
      (Nat.sub_le ..) hq.pos

end OMA.A277312
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c660daf760d1c8aed5f8ff31efbf604df996df5e/proofs/Erdos980.erdos_980.variants.erdos_two.R1.H2.lean#L2130-L2841
namespace Erdos980Mertens

open Finset Filter ArithmeticFunction
open scoped BigOperators Classical Topology

section ChebyshevDyadic

private lemma dyadic_prime_block_le (k : ℕ) :
    ∑ p ∈ (Nat.primesBelow (2 ^ (k + 1))).filter (fun p => 2 ^ k ≤ p),
      Real.log (p : ℝ) / (p : ℝ) ≤ 3 := by
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hle : ∑ p ∈ (Nat.primesBelow (2 ^ (k + 1))).filter (fun p => 2 ^ k ≤ p),
      Real.log (p : ℝ) / (p : ℝ) ≤
      (∑ p ∈ (Nat.primesBelow (2 ^ (k + 1))).filter (fun p => 2 ^ k ≤ p),
        Real.log (p : ℝ)) / (2 : ℝ) ^ k := by
    rw [sum_div]
    refine sum_le_sum fun p hp => ?_
    have h2kp : (2 : ℝ) ^ k ≤ (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2
    have hprime : p.Prime := Nat.prime_of_mem_primesBelow (mem_filter.mp hp).1
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hprime.one_lt.le)
    exact div_le_div_of_nonneg_left hlog_nn h2k_pos h2kp
  have hsub : (Nat.primesBelow (2 ^ (k + 1))).filter (fun p => 2 ^ k ≤ p) ⊆
      (Ioc 0 (2 ^ (k + 1))).filter Nat.Prime := by
    intro p hp
    have hm := Nat.mem_primesBelow.mp (mem_filter.mp hp).1
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hm.2.pos, hm.1.le⟩, hm.2⟩
  have hth : ∑ p ∈ (Nat.primesBelow (2 ^ (k + 1))).filter (fun p => 2 ^ k ≤ p),
      Real.log (p : ℝ) ≤ Chebyshev.theta ((2 ^ (k + 1) : ℕ) : ℝ) := by
    rw [Chebyshev.theta, Nat.floor_natCast]
    exact sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
      Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_lt.le)
  have hbd := Chebyshev.theta_le_log4_mul_x (show (0 : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) by positivity)
  have hlog4 : Real.log 4 ≤ 3 / 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    linarith [Real.log_two_lt_d9]
  calc ∑ p ∈ (Nat.primesBelow (2 ^ (k + 1))).filter (fun p => 2 ^ k ≤ p),
        Real.log (p : ℝ) / (p : ℝ)
      ≤ Chebyshev.theta ((2 ^ (k + 1) : ℕ) : ℝ) / (2 : ℝ) ^ k :=
        hle.trans (div_le_div_of_nonneg_right hth h2k_pos.le)
    _ ≤ (Real.log 4 * ((2 ^ (k + 1) : ℕ) : ℝ)) / (2 : ℝ) ^ k :=
        div_le_div_of_nonneg_right hbd h2k_pos.le
    _ = 2 * Real.log 4 := by
        push_cast; rw [pow_succ]; field_simp [h2k_pos.ne']
    _ ≤ 3 := by linarith

lemma sum_prime_log_div_rpow_le {σ : ℝ} (hσ1 : 1 < σ) (hσ2 : σ ≤ 2) (F : Finset ℕ)
    (hF : ∀ p ∈ F, p.Prime) :
    ∑ p ∈ F, Real.log (p : ℝ) / (p : ℝ) ^ σ ≤ 12 / (σ - 1) := by
  let M : ℕ := F.sup id + 1
  let K : ℕ := Nat.log 2 M + 1
  have hM_lt : M < 2 ^ K := Nat.lt_pow_succ_log_self (by decide) M
  have hF_sub : F ⊆
      (range K).biUnion (fun k => (Nat.primesBelow (2 ^ (k + 1))).filter (fun p => 2 ^ k ≤ p)) := by
    intro q hqF
    have hqpr : q.Prime := hF q hqF
    have hq_le : q < M := Nat.lt_succ_of_le (le_sup (f := id) hqF)
    have hq_lt : q < 2 ^ K := hq_le.trans hM_lt
    have hlog_lt : Nat.log 2 q < K := Nat.log_lt_of_lt_pow hqpr.ne_zero hq_lt
    refine mem_biUnion.mpr ⟨Nat.log 2 q, mem_range.mpr hlog_lt, mem_filter.mpr
      ⟨Nat.mem_primesBelow.mpr ⟨Nat.lt_pow_succ_log_self (by decide) q, hqpr⟩,
       Nat.pow_log_le_self 2 hqpr.ne_zero⟩⟩
  have hdisj : Set.PairwiseDisjoint (range K : Set ℕ)
      (fun k => (Nat.primesBelow (2 ^ (k + 1))).filter (fun p => 2 ^ k ≤ p)) := by
    intro k1 _ k2 _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := Nat.mem_primesBelow.mp (mem_filter.mp hp1).1
    have h1' := (mem_filter.mp hp1).2
    have h2 := Nat.mem_primesBelow.mp (mem_filter.mp hp2).1
    have h2' := (mem_filter.mp hp2).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : 2 ^ (k1 + 1) ≤ 2 ^ k2 := Nat.pow_le_pow_right (by decide) hlt
      omega
    · have : 2 ^ (k2 + 1) ≤ 2 ^ k1 := Nat.pow_le_pow_right (by decide) hgt
      omega
  have hblock (k : ℕ) :
      ∑ p ∈ (Nat.primesBelow (2 ^ (k + 1))).filter (fun p => 2 ^ k ≤ p),
        Real.log (p : ℝ) / (p : ℝ) ^ σ ≤ 3 * ((2 : ℝ) ^ (1 - σ)) ^ k := by
    have hsplit : ∀ p ∈ (Nat.primesBelow (2 ^ (k + 1))).filter (fun p => 2 ^ k ≤ p),
        Real.log (p : ℝ) / (p : ℝ) ^ σ ≤
          (Real.log (p : ℝ) / (p : ℝ)) * ((2 : ℝ) ^ (1 - σ)) ^ k := by
      intro p hp
      have hpr := Nat.prime_of_mem_primesBelow (mem_filter.mp hp).1
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hpr.pos
      have h2k_le : (2 : ℝ) ^ k ≤ (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2
      have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)
      have hrpow : (p : ℝ) ^ (1 - σ) ≤ ((2 : ℝ) ^ (1 - σ)) ^ k := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm,
          Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_nonpos (by positivity) h2k_le (by linarith)
      have heq : Real.log (p : ℝ) / (p : ℝ) ^ σ = (Real.log (p : ℝ) / (p : ℝ)) * (p : ℝ) ^ (1 - σ) := by
        rw [Real.rpow_sub hp_pos, Real.rpow_one]
        field_simp [hp_pos.ne', (Real.rpow_pos_of_pos hp_pos σ).ne']
      rw [heq]
      exact mul_le_mul_of_nonneg_left hrpow (div_nonneg hlog_nn hp_pos.le)
    calc ∑ p ∈ (Nat.primesBelow (2 ^ (k + 1))).filter (fun p => 2 ^ k ≤ p),
          Real.log (p : ℝ) / (p : ℝ) ^ σ
        ≤ ∑ p ∈ (Nat.primesBelow (2 ^ (k + 1))).filter (fun p => 2 ^ k ≤ p),
            (Real.log (p : ℝ) / (p : ℝ)) * ((2 : ℝ) ^ (1 - σ)) ^ k := sum_le_sum hsplit
      _ = (∑ p ∈ (Nat.primesBelow (2 ^ (k + 1))).filter (fun p => 2 ^ k ≤ p),
            Real.log (p : ℝ) / (p : ℝ)) * ((2 : ℝ) ^ (1 - σ)) ^ k := (sum_mul ..).symm
      _ ≤ 3 * ((2 : ℝ) ^ (1 - σ)) ^ k :=
          mul_le_mul_of_nonneg_right (dyadic_prime_block_le k) (by positivity)
  have hr_lt1 : (2 : ℝ) ^ (1 - σ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hr_nn : 0 ≤ (2 : ℝ) ^ (1 - σ) := by positivity
  have hgeom : ∑ k ∈ range K, ((2 : ℝ) ^ (1 - σ)) ^ k ≤ 1 / (1 - (2 : ℝ) ^ (1 - σ)) := by
    rw [geom_sum_eq hr_lt1.ne]
    have hden_pos : 0 < 1 - (2 : ℝ) ^ (1 - σ) := by linarith
    rw [show (((2 : ℝ) ^ (1 - σ)) ^ K - 1) / ((2 : ℝ) ^ (1 - σ) - 1) =
        (1 - ((2 : ℝ) ^ (1 - σ)) ^ K) / (1 - (2 : ℝ) ^ (1 - σ)) by
      field_simp [hden_pos.ne', (show (2 : ℝ) ^ (1 - σ) - 1 ≠ 0 by linarith)]; ring]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_nn K]) hden_pos.le
  have hden_lb : (σ - 1) / 4 ≤ 1 - (2 : ℝ) ^ (1 - σ) := by
    have heq : (2 : ℝ) ^ (1 - σ) = Real.exp (-((σ - 1) * Real.log 2)) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    rw [heq]
    set t := (σ - 1) * Real.log 2
    have ht_pos : 0 < t := mul_pos (by linarith) (Real.log_pos (by norm_num))
    have ht_le1 : t ≤ 1 := by
      dsimp [t]; nlinarith [Real.log_two_lt_d9]
    have hexp_le : Real.exp (-t) ≤ 1 - t / 2 := by
      have h1 : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
      rw [Real.exp_neg]
      have hexp_pos : 0 < Real.exp t := Real.exp_pos t
      rw [inv_le_comm₀ hexp_pos (by linarith)]
      have h2 : (1 - t / 2) * (1 + t) = 1 + t / 2 - t ^ 2 / 2 := by ring
      have h3 : 1 ≤ (1 - t / 2) * (1 + t) := by nlinarith
      have h4 : (1 - t / 2)⁻¹ ≤ 1 + t := (inv_le_iff_one_le_mul₀' (by linarith)).mpr h3
      exact h4.trans h1
    have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have ht_ge : (σ - 1) / 2 ≤ t := by dsimp [t]; nlinarith
    linarith
  calc ∑ p ∈ F, Real.log (p : ℝ) / (p : ℝ) ^ σ
      ≤ ∑ p ∈ (range K).biUnion (fun k =>
            (Nat.primesBelow (2 ^ (k + 1))).filter (fun p => 2 ^ k ≤ p)),
            Real.log (p : ℝ) / (p : ℝ) ^ σ :=
        sum_le_sum_of_subset_of_nonneg hF_sub fun p hp _ => by
          obtain ⟨_, _, hpf⟩ := mem_biUnion.mp hp
          have hpr := Nat.prime_of_mem_primesBelow (mem_filter.mp hpf).1
          exact div_nonneg (Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)) (by positivity)
    _ = ∑ k ∈ range K, ∑ p ∈ (Nat.primesBelow (2 ^ (k + 1))).filter (fun p => 2 ^ k ≤ p),
          Real.log (p : ℝ) / (p : ℝ) ^ σ := sum_biUnion hdisj
    _ ≤ ∑ k ∈ range K, 3 * ((2 : ℝ) ^ (1 - σ)) ^ k := sum_le_sum fun k _ => hblock k
    _ = 3 * ∑ k ∈ range K, ((2 : ℝ) ^ (1 - σ)) ^ k := (mul_sum ..).symm
    _ ≤ 3 * (1 / (1 - (2 : ℝ) ^ (1 - σ))) := mul_le_mul_of_nonneg_left hgeom (by norm_num)
    _ ≤ 3 * (1 / ((σ - 1) / 4)) := by gcongr
    _ = 12 / (σ - 1) := by field_simp [(show σ - 1 ≠ 0 by linarith)]; ring

end ChebyshevDyadic

section MertensAP

lemma riemannZeta_norm_ge {σ : ℝ} (hσ : 1 < σ) :
    1 / (σ - 1) ≤ ‖riemannZeta (σ : ℂ)‖ := by
  have hre : 1 < (σ : ℂ).re := by simpa using hσ
  rw [← LSeries_one_eq_riemannZeta hre]
  have hsum : Summable (fun n : ℕ => ((n : ℝ) ^ (-σ))) := by
    have h := Real.summable_nat_rpow_inv.mpr hσ
    refine h.congr fun n => ?_
    rw [Real.rpow_neg (Nat.cast_nonneg n)]
  let f : ℕ → ℝ := fun n => if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ)
  have hL_eq : LSeries (1 : ℕ → ℂ) (σ : ℂ) = ((∑' n : ℕ, f n : ℝ) : ℂ) := by
    rw [LSeries, Complex.ofReal_tsum]
    congr 1; ext n
    by_cases hn : n = 0
    · simp [f, hn]
    · simp only [LSeries.term_of_ne_zero hn, Pi.one_apply, f, hn, ↓reduceIte, one_div]
      rw [Real.rpow_neg (Nat.cast_nonneg n), Complex.ofReal_inv, Complex.ofReal_cpow (Nat.cast_nonneg n),
        Complex.ofReal_natCast]
  have hnn : 0 ≤ ∑' n : ℕ, f n :=
    tsum_nonneg fun n => by dsimp [f]; split_ifs <;> positivity
  rw [hL_eq, Complex.norm_real, Real.norm_of_nonneg hnn]
  change 1 / (σ - 1) ≤ ∑' n : ℕ, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ)
  have hsum_ite : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ)) :=
    Summable.of_nonneg_of_le
      (fun n => by split_ifs <;> first | exact le_rfl | exact Real.rpow_nonneg (Nat.cast_nonneg n) _)
      (fun n => by split_ifs <;> first | exact le_rfl | exact Real.rpow_nonneg (Nat.cast_nonneg n) _)
      hsum
  -- Compare finite partial sums with integral `∫_1^(M+1) t^(-σ) dt`
  have hfin : ∀ M : ℕ, 1 ≤ M →
      (1 - ((M + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) ≤
        ∑' n : ℕ, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ) := by
    intro M hM
    have hpart : (1 - ((M + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) ≤
        ∑ n ∈ Icc 1 M, (n : ℝ) ^ (-σ) := by
      have hstep : ∀ n ∈ Icc 1 M,
          ((n : ℝ) ^ (1 - σ) - ((n + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) ≤ (n : ℝ) ^ (-σ) := by
        intro n hn
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
        have hpos : (0 : ℝ) < n := by linarith
        have hderiv : ∀ t ∈ Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ),
            HasDerivAt (fun x : ℝ => x ^ (1 - σ) / (1 - σ)) (t ^ (-σ)) t := by
          intro t ht
          have htpos : 0 < t := lt_of_lt_of_le hpos ht.1
          have h1 := (Real.hasDerivAt_rpow_const (Or.inl htpos.ne') (p := 1 - σ)).div_const (1 - σ)
          have hne : (1 : ℝ) - σ ≠ 0 := by linarith
          have hval : (1 - σ) * t ^ (1 - σ - 1) / (1 - σ) = t ^ (-σ) := by
            rw [show 1 - σ - 1 = -σ by ring]; field_simp [hne]
          exact hval ▸ h1
        have hmvt := exists_hasDerivAt_eq_slope (fun x : ℝ => x ^ (1 - σ) / (1 - σ))
          (fun x : ℝ => x ^ (-σ)) (show (n : ℝ) < ((n + 1 : ℕ) : ℝ) by push_cast; linarith)
          (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
          (fun t ht => hderiv t (Set.Ioo_subset_Icc_self ht))
        obtain ⟨c, hc, hceq⟩ := hmvt
        have hdiff : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
        rw [hdiff, div_one] at hceq
        have hce : ((n : ℝ) ^ (1 - σ) - ((n + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) = c ^ (-σ) := by
          rw [hceq]
          have hne : σ - 1 ≠ 0 := by linarith
          have hne' : 1 - σ ≠ 0 := by linarith
          field_simp [hne, hne']; ring
        rw [hce]
        exact Real.rpow_le_rpow_of_nonpos hpos hc.1.le (by linarith)
      have htel : ∑ n ∈ Icc 1 M, ((n : ℝ) ^ (1 - σ) - ((n + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) =
          (1 - ((M + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) := by
        rw [← sum_div]
        congr 1
        clear hstep
        induction M, hM using Nat.le_induction with
        | base => simp; norm_num
        | succ k hk ih =>
          rw [show Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) by
            ext m; simp only [mem_Icc, mem_insert]; omega]
          rw [sum_insert (by simp), ih]; ring
      rw [← htel]
      exact sum_le_sum hstep
    calc (1 - ((M + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1)
        ≤ ∑ n ∈ Icc 1 M, (n : ℝ) ^ (-σ) := hpart
      _ = ∑ n ∈ Icc 1 M, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ) := by
          refine sum_congr rfl fun n hn => ?_
          have hn0 : n ≠ 0 := by rw [mem_Icc] at hn; omega
          simp [hn0]
      _ ≤ ∑' n : ℕ, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ) :=
          hsum_ite.sum_le_tsum (Icc 1 M) fun n _ => by
            split_ifs <;> first | exact le_rfl | exact Real.rpow_nonneg (Nat.cast_nonneg n) _
  have htend : Tendsto (fun M : ℕ => (1 - ((M + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1)) atTop
      (𝓝 (1 / (σ - 1))) := by
    have hpow : Tendsto (fun M : ℕ => ((M + 1 : ℕ) : ℝ) ^ (1 - σ)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (show 0 < σ - 1 by linarith)).comp
        (by
          have : Tendsto (fun M : ℕ => ((M + 1 : ℕ) : ℝ)) atTop atTop :=
            tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
          exact this) |> fun h => by
            convert h using 1; ext M; congr 1; ring
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub hpow
    rw [sub_zero] at h1
    exact h1.div_const (σ - 1)
  exact le_of_tendsto htend (eventually_atTop.mpr ⟨1, hfin⟩)

theorem principal_lb {l : ℕ} (hl : l.Prime) [NeZero l] :
    ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
      Real.log (1 / (σ - 1)) - Real.log 2 ≤ Real.log ‖LSeries (fun n : ℕ => (1 : DirichletCharacter ℂ l) n) (σ : ℂ)‖ := by
    intro σ hσ1 _hσ2
    have hre : 1 < (σ : ℂ).re := by simpa using hσ1
    have hchg := DirichletCharacter.LSeries_changeLevel (one_dvd l) (1 : DirichletCharacter ℂ 1) hre
    have h1eq : DirichletCharacter.changeLevel (one_dvd l) (1 : DirichletCharacter ℂ 1) =
        (1 : DirichletCharacter ℂ l) := map_one _
    rw [h1eq, hl.primeFactors, prod_singleton] at hchg
    have hL1 : LSeries (fun n : ℕ => (1 : DirichletCharacter ℂ 1) n) (σ : ℂ) = riemannZeta (σ : ℂ) := by
      rw [← LSeries_one_eq_riemannZeta hre]
      congr 1; ext n
      simp [MulChar.one_apply (isUnit_of_subsingleton _)]
    have h1l : (1 : DirichletCharacter ℂ 1) (l : ZMod 1) = 1 :=
      MulChar.one_apply (isUnit_of_subsingleton _)
    rw [hL1, h1l, one_mul] at hchg
    have hfac_lb : (1 / 2 : ℝ) ≤ ‖(1 : ℂ) - (l : ℂ) ^ (-(σ : ℂ))‖ := by
      have hl2 : (2 : ℝ) ≤ l := by exact_mod_cast hl.two_le
      have hnorm : ‖(l : ℂ) ^ (-(σ : ℂ))‖ ≤ 1 / 2 := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg,
          ← Complex.ofReal_cpow (Nat.cast_nonneg l), Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
        rw [Real.rpow_neg (Nat.cast_nonneg l)]
        calc ((l : ℝ) ^ σ)⁻¹ ≤ ((2 : ℝ) ^ σ)⁻¹ := by gcongr
          _ ≤ ((2 : ℝ) ^ (1 : ℝ))⁻¹ := by gcongr; norm_num
          _ = 1 / 2 := by norm_num
      have htri := norm_sub_norm_le (1 : ℂ) ((l : ℂ) ^ (-(σ : ℂ)))
      rw [norm_one] at htri
      linarith
    have hzeta := riemannZeta_norm_ge hσ1
    have hprod_lb : (1 / (σ - 1)) / 2 ≤ ‖LSeries (fun n : ℕ => (1 : DirichletCharacter ℂ l) n) (σ : ℂ)‖ := by
      rw [hchg, norm_mul]
      have h := mul_le_mul hzeta hfac_lb (by norm_num) (norm_nonneg _)
      linarith
    have hpos : 0 < (1 / (σ - 1)) / 2 := by
      have : 0 < σ - 1 := by linarith
      positivity
    calc Real.log (1 / (σ - 1)) - Real.log 2
        = Real.log ((1 / (σ - 1)) / 2) := (Real.log_div (by positivity) (by norm_num)).symm
      _ ≤ Real.log ‖LSeries (fun n : ℕ => (1 : DirichletCharacter ℂ l) n) (σ : ℂ)‖ := Real.log_le_log hpos hprod_lb

set_option maxHeartbeats 800000 in
theorem mertens_of_estimate {l : ℕ} (hl : l.Prime) [NeZero l]
    (C_char U : ℝ) (hU : 3 ≤ U)
    (hest : ∀ σ : ℝ, 1 < σ → σ ≤ 2 → σ = 1 + 1 / Real.log U →
      Real.log (1 / (σ - 1)) - C_char ≤
        ∑ χ : DirichletCharacter ℂ l, Real.log ‖LSeries (fun n : ℕ => χ n) (σ : ℂ)‖) :
      (1 / ((l - 1 : ℕ) : ℝ)) * Real.log (Real.log U) - (C_char / ((l - 1 : ℕ) : ℝ) + 14) ≤
        ∑ p ∈ (Nat.primesBelow (⌊U⌋₊ + 1)).filter (fun p => p % l = 1), (1 : ℝ) / (p : ℝ) := by
  have hl_tot : l.totient = l - 1 := Nat.totient_prime hl
  have hd_pos : (0 : ℝ) < ((l - 1 : ℕ) : ℝ) := by
    have := hl.two_le; exact_mod_cast (by omega : 0 < l - 1)
  -- Step 3: Relate `∑_χ log ‖LSeries χ σ‖` to `∑_{p ≡ 1 (mod l)} 1 / p^σ`
  have hprime_tsum_lb : ∀ σ : ℝ, 1 < σ → σ ≤ 2 → σ = 1 + 1 / Real.log U →
      (1 / ((l - 1 : ℕ) : ℝ)) * Real.log (1 / (σ - 1)) - (C_char / ((l - 1 : ℕ) : ℝ) + 2) ≤
        ∑' p : ℕ, if p.Prime ∧ p % l = 1 then (p : ℝ) ^ (-σ) else 0 := by
    intro σ hσ1 hσ2 hσe
    have hre : 1 < (σ : ℂ).re := by simpa using hσ1
    -- For each `χ`, `Real.log ‖LSeries χ σ‖ = (LSeries (fun n => χ n * Λ n / log n) σ).re`
    have hlog_eq (χ : DirichletCharacter ℂ l) :
        Real.log ‖LSeries (fun n : ℕ => χ n) (σ : ℂ)‖ =
          (LSeries (fun n : ℕ => χ n * (Λ n : ℂ) / (Real.log n : ℂ)) (σ : ℂ)).re := by
      rw [← DirichletCharacter.LSeries_eq_exp_LSeries χ hre, Complex.norm_exp, Real.log_exp]
    have hsumm_term (χ : DirichletCharacter ℂ l) :
        Summable (fun n : ℕ => LSeries.term (fun n : ℕ => χ n * (Λ n : ℂ) / (Real.log n : ℂ)) (σ : ℂ) n) := by
      have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) := by
        have h := Real.summable_nat_rpow_inv.mpr hσ1
        exact h.congr fun n => by rw [Real.rpow_neg (Nat.cast_nonneg n)]
      refine Summable.of_norm_bounded (g := fun n : ℕ => (n : ℝ) ^ (-σ)) h1 fun n => ?_
      by_cases hn : n = 0
      · simp [hn]; exact Real.rpow_nonneg le_rfl _
      · by_cases hn1 : n = 1
        · simp [hn1]
        · simp only [LSeries.term_of_ne_zero hn, norm_div, norm_mul, Complex.norm_real,
            Real.norm_eq_abs]
          have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
          have hΛ_le : |Λ n| ≤ Real.log (n : ℝ) := by
            rw [abs_of_nonneg vonMangoldt_nonneg]; exact vonMangoldt_le_log
          have hdiv_le : ‖χ n‖ * |Λ n| / |Real.log (n : ℝ)| ≤ 1 := by
            rw [abs_of_pos hlog_pos, div_le_one hlog_pos]
            calc ‖χ n‖ * |Λ n| ≤ 1 * Real.log (n : ℝ) :=
                  mul_le_mul (χ.norm_le_one _) hΛ_le (abs_nonneg _) zero_le_one
              _ = Real.log (n : ℝ) := one_mul _
          have hden : ‖(n : ℂ) ^ (σ : ℂ)‖ = (n : ℝ) ^ σ := by
            rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow (Nat.cast_nonneg n),
              Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          rw [hden, Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]
          calc ‖χ n‖ * |Λ n| / |Real.log (n : ℝ)| * ((n : ℝ) ^ σ)⁻¹
              ≤ 1 * ((n : ℝ) ^ σ)⁻¹ := mul_le_mul_of_nonneg_right hdiv_le (by positivity)
            _ = ((n : ℝ) ^ σ)⁻¹ := one_mul _
    -- Sum over `χ`
    have hsum_orth :
        ∑ χ : DirichletCharacter ℂ l, Real.log ‖LSeries (fun n : ℕ => χ n) (σ : ℂ)‖ =
          ((l - 1 : ℕ) : ℝ) * ∑' n : ℕ,
            if n % l = 1 then (Λ n / Real.log (n : ℝ)) * (n : ℝ) ^ (-σ) else 0 := by
      simp_rw [hlog_eq, LSeries]
      rw [← Complex.re_sum, ← Summable.tsum_finsetSum (fun χ _ => hsumm_term χ)]
      have hinner (n : ℕ) :
          ∑ χ : DirichletCharacter ℂ l,
            LSeries.term (fun m : ℕ => χ m * (Λ m : ℂ) / (Real.log m : ℂ)) (σ : ℂ) n =
          ((((l - 1 : ℕ) : ℝ) * (if n % l = 1 then (Λ n / Real.log (n : ℝ)) * (n : ℝ) ^ (-σ) else 0) : ℝ) : ℂ) := by
        by_cases hn : n = 0
        · simp [hn]
        · simp only [LSeries.term_of_ne_zero hn]
          have hpull : ∑ χ : DirichletCharacter ℂ l,
              (χ n * (Λ n : ℂ) / (Real.log n : ℂ)) / (n : ℂ) ^ (σ : ℂ) =
              (∑ χ : DirichletCharacter ℂ l, χ n) *
                (((Λ n : ℂ) / (Real.log n : ℂ)) / (n : ℂ) ^ (σ : ℂ)) := by
            rw [sum_mul]; refine sum_congr rfl fun χ _ => by ring
          rw [hpull, DirichletCharacter.sum_characters_eq ℂ (n : ZMod l), hl_tot]
          have hmod_iff : (n : ZMod l) = 1 ↔ n % l = 1 := by
            rw [show (1 : ZMod l) = ((1 : ℕ) : ZMod l) by simp, ZMod.natCast_eq_natCast_iff',
              Nat.mod_eq_of_lt hl.one_lt]
          by_cases hm : n % l = 1
          · rw [if_pos (hmod_iff.mpr hm), if_pos hm]
            rw [← Complex.ofReal_natCast (n := n), ← Complex.ofReal_cpow (Nat.cast_nonneg n),
              Real.rpow_neg (Nat.cast_nonneg n)]
            push_cast
            ring
          · rw [if_neg (mt hmod_iff.mp hm), if_neg hm]; simp
      simp_rw [hinner]
      rw [← Complex.ofReal_tsum, Complex.ofReal_re, tsum_mul_left]
    -- Split `n` into primes and prime powers `p^k` (`k ≥ 2`)
    have hsplit_pp :
        (∑' n : ℕ, if n % l = 1 then (Λ n / Real.log (n : ℝ)) * (n : ℝ) ^ (-σ) else 0) ≤
          (∑' p : ℕ, if p.Prime ∧ p % l = 1 then (p : ℝ) ^ (-σ) else 0) + 2 := by
      have hf_summ : Summable (fun n : ℕ =>
          if n % l = 1 then (Λ n / Real.log (n : ℝ)) * (n : ℝ) ^ (-σ) else 0) := by
        have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) := by
          have h := Real.summable_nat_rpow_inv.mpr hσ1
          exact h.congr fun n => by rw [Real.rpow_neg (Nat.cast_nonneg n)]
        refine Summable.of_nonneg_of_le (fun n => by
          split_ifs
          · by_cases hn : n ≤ 1
            · interval_cases n <;> simp
            · exact mul_nonneg (div_nonneg vonMangoldt_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))) (by positivity)
          · exact le_rfl) (fun n => ?_) h1
        split_ifs
        · by_cases hn : n ≤ 1
          · interval_cases n
            · simp; positivity
            · simp
          · have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
            calc (Λ n / Real.log (n : ℝ)) * (n : ℝ) ^ (-σ)
                ≤ 1 * (n : ℝ) ^ (-σ) := mul_le_mul_of_nonneg_right
                    ((div_le_one hlog_pos).mpr vonMangoldt_le_log) (by positivity)
              _ = (n : ℝ) ^ (-σ) := one_mul _
        · positivity
      have hp_summ : Summable (fun p : ℕ =>
          if p.Prime ∧ p % l = 1 then (p : ℝ) ^ (-σ) else 0) := by
        have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) := by
          have h := Real.summable_nat_rpow_inv.mpr hσ1
          exact h.congr fun n => by rw [Real.rpow_neg (Nat.cast_nonneg n)]
        exact Summable.of_nonneg_of_le
          (fun p => by split_ifs <;> first | exact le_rfl | exact Real.rpow_nonneg (Nat.cast_nonneg p) _)
          (fun p => by split_ifs <;> first | exact le_rfl | exact Real.rpow_nonneg (Nat.cast_nonneg p) _) h1
      -- Bound every finite sum over `n ∈ range N` by prime part + non-prime-power tail `≤ 2`
      apply hf_summ.tsum_le_of_sum_range_le
      intro N
      let S1 := (range N).filter Nat.Prime
      let S2 := (range N).filter (fun n => ¬ n.Prime)
      have hpart : (∑ n ∈ range N, if n % l = 1 then (Λ n / Real.log (n : ℝ)) * (n : ℝ) ^ (-σ) else 0) =
          (∑ n ∈ S1, if n % l = 1 then (Λ n / Real.log (n : ℝ)) * (n : ℝ) ^ (-σ) else 0) +
          (∑ n ∈ S2, if n % l = 1 then (Λ n / Real.log (n : ℝ)) * (n : ℝ) ^ (-σ) else 0) :=
        (sum_filter_add_sum_filter_not (range N) Nat.Prime _).symm
      rw [hpart]
      apply add_le_add
      · -- Prime terms `n ∈ S1`
        have h1 : ∑ n ∈ S1, (if n % l = 1 then (Λ n / Real.log (n : ℝ)) * (n : ℝ) ^ (-σ) else 0) =
            ∑ p ∈ S1, if p.Prime ∧ p % l = 1 then (p : ℝ) ^ (-σ) else 0 := by
          refine sum_congr rfl fun n hn => ?_
          have hnpr : n.Prime := (mem_filter.mp hn).2
          have hlog_ne : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hnpr.one_lt)).ne'
          by_cases hm : n % l = 1
          · rw [if_pos hm, if_pos ⟨hnpr, hm⟩, vonMangoldt_apply_prime hnpr, div_self hlog_ne, one_mul]
          · rw [if_neg hm, if_neg (by tauto)]
        rw [h1]
        exact hp_summ.sum_le_tsum S1 fun p _ => by split_ifs <;> positivity
      · -- Non-prime prime powers `p^k` (`k ≥ 2`)
        have hpp_le : ∀ n ∈ S2,
            (if n % l = 1 then (Λ n / Real.log (n : ℝ)) * (n : ℝ) ^ (-σ) else 0) ≤
              if IsPrimePow n ∧ ¬ n.Prime then (n : ℝ) ^ (-(1 : ℝ)) else 0 := by
          intro n hn
          have hnp : ¬ n.Prime := (mem_filter.mp hn).2
          by_cases hpp : IsPrimePow n
          · simp only [hpp, hnp, not_false_eq_true, and_self, ↓reduceIte]
            split_ifs
            · have hn2 : 2 ≤ n := hpp.two_le
              have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
              calc (Λ n / Real.log (n : ℝ)) * (n : ℝ) ^ (-σ)
                  ≤ 1 * (n : ℝ) ^ (-σ) := mul_le_mul_of_nonneg_right
                      ((div_le_one hlog_pos).mpr vonMangoldt_le_log) (by positivity)
                _ = (n : ℝ) ^ (-σ) := one_mul _
                _ ≤ (n : ℝ) ^ (-(1 : ℝ)) :=
                    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith)
            · positivity
          · simp only [hpp, false_and, ↓reduceIte]
            split_ifs
            · rw [vonMangoldt_eq_zero_iff.mpr hpp]; simp
            · exact le_rfl
        have hS2_le : ∑ n ∈ S2, (if IsPrimePow n ∧ ¬ n.Prime then (n : ℝ) ^ (-(1 : ℝ)) else 0) ≤ 2 := by
          -- Every non-prime prime power `n < N` is `p ^ (k + 2)` with `p < N`, `k < N`
          have hsub : S2.filter (fun n => IsPrimePow n ∧ ¬ n.Prime) ⊆
              ((Nat.primesBelow N) ×ˢ (range N)).image (fun pk : ℕ × ℕ => pk.1 ^ (pk.2 + 2)) := by
            intro n hn
            obtain ⟨hnS2, hpp, hnp⟩ := mem_filter.mp hn
            have hnN : n < N := mem_range.mp (mem_filter.mp hnS2).1
            rw [isPrimePow_nat_iff] at hpp
            obtain ⟨p, k, hp, hk, rfl⟩ := hpp
            have hk2 : 2 ≤ k := by
              by_contra! hlt
              have hk1 : k = 1 := by omega
              subst hk1; exact hnp (by simpa using hp)
            refine mem_image.mpr ⟨(p, k - 2), mem_product.mpr ⟨Nat.mem_primesBelow.mpr ⟨?_, hp⟩,
              mem_range.mpr ?_⟩, by congr 1; omega⟩
            · exact lt_of_le_of_lt (Nat.le_self_pow (by omega) p) hnN
            · have h2k : k < 2 ^ k := Nat.lt_two_pow_self
              have hpk : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
              omega
          rw [← sum_filter]
          calc ∑ n ∈ S2.filter (fun n => IsPrimePow n ∧ ¬ n.Prime), (n : ℝ) ^ (-(1 : ℝ))
              ≤ ∑ n ∈ ((Nat.primesBelow N) ×ˢ (range N)).image (fun pk : ℕ × ℕ => pk.1 ^ (pk.2 + 2)),
                  (n : ℝ) ^ (-(1 : ℝ)) :=
                sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
            _ ≤ ∑ pk ∈ (Nat.primesBelow N) ×ˢ (range N),
                  (((pk.1 ^ (pk.2 + 2) : ℕ) : ℝ) ^ (-(1 : ℝ))) :=
                sum_image_le_of_nonneg (f := fun n : ℕ => (n : ℝ) ^ (-(1 : ℝ))) fun _ _ => by positivity
            _ = ∑ p ∈ Nat.primesBelow N, ∑ k ∈ range N, ((p : ℝ)⁻¹ ^ (k + 2)) := by
                rw [sum_product]
                refine sum_congr rfl fun p _ => sum_congr rfl fun k _ => ?_
                rw [Real.rpow_neg_one, Nat.cast_pow, inv_pow]
            _ ≤ ∑ p ∈ Nat.primesBelow N, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
                refine sum_le_sum fun p hp => ?_
                have hpr := Nat.prime_of_mem_primesBelow hp
                have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
                have hp_inv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
                have hshift : ∑ k ∈ range N, ((p : ℝ)⁻¹) ^ (k + 2) =
                    ((p : ℝ)⁻¹) ^ 2 * ∑ k ∈ range N, ((p : ℝ)⁻¹) ^ k := by
                  rw [mul_sum]; refine sum_congr rfl fun k _ => by rw [pow_add]; ring
                rw [hshift, geom_sum_eq hp_inv_lt.ne]
                have h1 : (1 - ((p : ℝ)⁻¹) ^ N) / (1 - (p : ℝ)⁻¹) ≤ 1 / (1 - (p : ℝ)⁻¹) :=
                  div_le_div_of_nonneg_right (by linarith [pow_nonneg (inv_nonneg.mpr (by linarith : (0 : ℝ) ≤ p)) N])
                    (by linarith)
                have h2 : (((p : ℝ)⁻¹) ^ N - 1) / ((p : ℝ)⁻¹ - 1) =
                    (1 - ((p : ℝ)⁻¹) ^ N) / (1 - (p : ℝ)⁻¹) := by
                  rw [← neg_div_neg_eq]; congr 1 <;> ring
                rw [h2]
                calc ((p : ℝ)⁻¹) ^ 2 * ((1 - ((p : ℝ)⁻¹) ^ N) / (1 - (p : ℝ)⁻¹))
                    ≤ ((p : ℝ)⁻¹) ^ 2 * (1 / (1 - (p : ℝ)⁻¹)) :=
                      mul_le_mul_of_nonneg_left h1 (by positivity)
                  _ = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
                      field_simp [(show (p : ℝ) ≠ 0 by linarith), (show (p : ℝ) - 1 ≠ 0 by linarith)]
            _ ≤ ∑ m ∈ Icc 2 (N + 2), (1 : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) := by
                apply sum_le_sum_of_subset_of_nonneg
                · intro p hp
                  obtain ⟨hpN, hpr⟩ := Nat.mem_primesBelow.mp hp
                  exact mem_Icc.mpr ⟨hpr.two_le, by omega⟩
                · intro m hm _
                  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast (mem_Icc.mp hm).1
                  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
                  positivity
            _ ≤ 2 := by
                have htel : ∀ M : ℕ, 2 ≤ M →
                    ∑ m ∈ Icc 2 M, (1 : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) = 1 - 1 / (M : ℝ) := by
                  intro M hM
                  induction M, hM using Nat.le_induction with
                  | base => norm_num
                  | succ k hk ih =>
                    rw [show Icc 2 (k + 1) = insert (k + 1) (Icc 2 k) by
                      ext m; simp only [mem_Icc, mem_insert]; omega]
                    rw [sum_insert (by simp), ih]
                    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
                    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
                    push_cast; field_simp [hk0, hk1]; ring
                rw [htel (N + 2) (by omega)]
                have : (0 : ℝ) ≤ 1 / ((N + 2 : ℕ) : ℝ) := by positivity
                linarith
        exact (sum_le_sum hpp_le).trans hS2_le
    have h1 := hest σ hσ1 hσ2 hσe
    rw [hsum_orth] at h1
    have h2 : (Real.log (1 / (σ - 1)) - C_char) / ((l - 1 : ℕ) : ℝ) ≤
        ∑' n : ℕ, if n % l = 1 then (Λ n / Real.log (n : ℝ)) * (n : ℝ) ^ (-σ) else 0 :=
      (div_le_iff₀' hd_pos).mpr h1
    have h3 : (Real.log (1 / (σ - 1)) - C_char) / ((l - 1 : ℕ) : ℝ) =
        (1 / ((l - 1 : ℕ) : ℝ)) * Real.log (1 / (σ - 1)) - C_char / ((l - 1 : ℕ) : ℝ) := by ring
    linarith [h2, h3, hsplit_pp]
  have hlogU_gt1 : 1 < Real.log U := by
    have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (he.trans_le hU)
  let σ : ℝ := 1 + 1 / Real.log U
  have hσ1 : 1 < σ := by dsimp [σ]; linarith [show (0 : ℝ) < 1 / Real.log U by positivity]
  have hσ2 : σ ≤ 2 := by
    dsimp [σ]
    have : 1 / Real.log U ≤ 1 := (div_le_one (by linarith)).mpr hlogU_gt1.le
    linarith
  have hσ_sub : 1 / (σ - 1) = Real.log U := by
    dsimp [σ]; field_simp [(by linarith : Real.log U ≠ 0)]; ring
  have hlb := hprime_tsum_lb σ hσ1 hσ2 rfl
  rw [hσ_sub] at hlb
  -- Every finite sum of `1_{p prime, p ≡ 1 (l)} p^{-σ}` is bounded by `∑_{p ≤ U, p ≡ 1(l)} 1/p + 12`
  have hp_summ : Summable (fun p : ℕ =>
      if p.Prime ∧ p % l = 1 then (p : ℝ) ^ (-σ) else 0) := by
    have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) := by
      have h := Real.summable_nat_rpow_inv.mpr hσ1
      exact h.congr fun n => by rw [Real.rpow_neg (Nat.cast_nonneg n)]
    exact Summable.of_nonneg_of_le
      (fun p => by split_ifs <;> first | exact le_rfl | exact Real.rpow_nonneg (Nat.cast_nonneg p) _)
      (fun p => by split_ifs <;> first | exact le_rfl | exact Real.rpow_nonneg (Nat.cast_nonneg p) _) h1
  have htsum_ub : (∑' p : ℕ, if p.Prime ∧ p % l = 1 then (p : ℝ) ^ (-σ) else 0) ≤
      (∑ p ∈ (Nat.primesBelow (⌊U⌋₊ + 1)).filter (fun p => p % l = 1), (1 : ℝ) / (p : ℝ)) + 12 := by
    apply hp_summ.tsum_le_of_sum_range_le
    intro N
    let F := (range N).filter (fun p => p.Prime ∧ p % l = 1)
    have hrew : ∑ p ∈ range N, (if p.Prime ∧ p % l = 1 then (p : ℝ) ^ (-σ) else 0) =
        ∑ p ∈ F, (p : ℝ) ^ (-σ) := (sum_filter _ _).symm
    rw [hrew]
    let F_lo := F.filter (fun p => p ≤ ⌊U⌋₊)
    let F_hi := F.filter (fun p => ¬ p ≤ ⌊U⌋₊)
    rw [← sum_filter_add_sum_filter_not F (fun p => p ≤ ⌊U⌋₊)]
    apply add_le_add
    · -- `p ≤ U`: `p^(-σ) ≤ 1 / p`
      have hle_lo : ∑ p ∈ F_lo, (p : ℝ) ^ (-σ) ≤ ∑ p ∈ F_lo, (1 : ℝ) / (p : ℝ) := by
        refine sum_le_sum fun p hp => ?_
        have hpr : p.Prime := (mem_filter.mp (mem_filter.mp hp).1).2.1
        rw [one_div, ← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hpr.one_lt.le) (by linarith)
      have hsub : F_lo ⊆ (Nat.primesBelow (⌊U⌋₊ + 1)).filter (fun p => p % l = 1) := by
        intro p hp
        obtain ⟨hpF, hple⟩ := mem_filter.mp hp
        obtain ⟨_, hpr, hmod⟩ := mem_filter.mp hpF
        exact mem_filter.mpr ⟨Nat.mem_primesBelow.mpr ⟨Nat.lt_succ_of_le hple, hpr⟩, hmod⟩
      exact hle_lo.trans (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
    · -- `p > U`: `p^(-σ) ≤ (log p / p^σ) / log U`, summed `≤ 12`
      have hhi_pr : ∀ p ∈ F_hi, p.Prime := fun p hp =>
        (mem_filter.mp (mem_filter.mp hp).1).2.1
      have hhi_le : ∀ p ∈ F_hi,
          (p : ℝ) ^ (-σ) ≤ (Real.log (p : ℝ) / (p : ℝ) ^ σ) / Real.log U := by
        intro p hp
        have hgt : U < (p : ℝ) := by
          have h1 : ⌊U⌋₊ < p := by have := (mem_filter.mp hp).2; omega
          exact (Nat.lt_floor_add_one U).trans_le (by exact_mod_cast h1)
        have hlog_ge : Real.log U ≤ Real.log (p : ℝ) := Real.log_le_log (by linarith) hgt.le
        rw [Real.rpow_neg (Nat.cast_nonneg _), ← one_div]
        rw [le_div_iff₀ (by linarith), div_mul_eq_mul_div, one_mul]
        exact div_le_div_of_nonneg_right hlog_ge (by positivity)
      calc ∑ p ∈ F_hi, (p : ℝ) ^ (-σ)
          ≤ ∑ p ∈ F_hi, (Real.log (p : ℝ) / (p : ℝ) ^ σ) / Real.log U := sum_le_sum hhi_le
        _ = (∑ p ∈ F_hi, Real.log (p : ℝ) / (p : ℝ) ^ σ) / Real.log U := (sum_div ..).symm
        _ ≤ (12 / (σ - 1)) / Real.log U :=
            div_le_div_of_nonneg_right (sum_prime_log_div_rpow_le hσ1 hσ2 F_hi hhi_pr) (by linarith)
        _ = 12 := by
            have : σ - 1 = 1 / Real.log U := by dsimp [σ]; ring
            rw [this]; field_simp [(by linarith : Real.log U ≠ 0)]
  linarith

set_option maxHeartbeats 800000 in

theorem mertens_ap_lower {l : ℕ} (hl : l.Prime) :
    ∃ C : ℝ, ∀ U : ℝ, 3 ≤ U →
      (1 / ((l - 1 : ℕ) : ℝ)) * Real.log (Real.log U) - C ≤
        ∑ p ∈ (Nat.primesBelow (⌊U⌋₊ + 1)).filter (fun p => p % l = 1), (1 : ℝ) / (p : ℝ) := by
  have : NeZero l := ⟨hl.ne_zero⟩
  have hl_tot : l.totient = l - 1 := Nat.totient_prime hl
  have hd_pos : (0 : ℝ) < ((l - 1 : ℕ) : ℝ) := by
    have := hl.two_le; exact_mod_cast (by omega : 0 < l - 1)
  -- Step 1: Uniform lower bound on `Real.log ‖LSeries χ σ‖` for `1 < σ ≤ 2` and `χ ≠ 1`
  have hchar_lb : ∀ χ : DirichletCharacter ℂ l, χ ≠ 1 →
      ∃ c : ℝ, ∀ σ : ℝ, 1 < σ → σ ≤ 2 → c ≤ Real.log ‖LSeries (fun n : ℕ => χ n) (σ : ℂ)‖ := by
    intro χ hχ
    have hcont : Continuous (fun σ : ℝ => ‖DirichletCharacter.LFunction χ (σ : ℂ)‖) :=
      (DirichletCharacter.differentiable_LFunction hχ).continuous.comp Complex.continuous_ofReal
        |>.norm
    have hcomp : IsCompact (Set.Icc (1 : ℝ) 2) := isCompact_Icc
    have hne : (Set.Icc (1 : ℝ) 2).Nonempty := ⟨1, by norm_num⟩
    obtain ⟨σ₀, hσ₀_mem, hσ₀_min⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
    have hpos : 0 < ‖DirichletCharacter.LFunction χ (σ₀ : ℂ)‖ := by
      rw [norm_pos_iff]
      exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ) (by simpa using hσ₀_mem.1)
    refine ⟨Real.log ‖DirichletCharacter.LFunction χ (σ₀ : ℂ)‖, fun σ hσ1 hσ2 => ?_⟩
    rw [← DirichletCharacter.LFunction_eq_LSeries χ (by simpa using hσ1)]
    exact Real.log_le_log hpos (hσ₀_min ⟨hσ1.le, hσ2⟩)
  have htriv_lb := principal_lb hl
  -- Aggregate lower bound over all characters mod `l`
  choose cχ hcχ using fun χ : {χ : DirichletCharacter ℂ l // χ ≠ 1} => hchar_lb χ.1 χ.2
  let C_char : ℝ := Real.log 2 + ∑ χ : {χ : DirichletCharacter ℂ l // χ ≠ 1}, |cχ χ|
  have hsum_log_lb : ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
      Real.log (1 / (σ - 1)) - C_char ≤
        ∑ χ : DirichletCharacter ℂ l, Real.log ‖LSeries (fun n : ℕ => χ n) (σ : ℂ)‖ := by
    intro σ hσ1 hσ2
    rw [← add_sum_erase _ _ (mem_univ (1 : DirichletCharacter ℂ l))]
    have htriv := htriv_lb σ hσ1 hσ2
    have hrest : -(∑ χ : {χ : DirichletCharacter ℂ l // χ ≠ 1}, |cχ χ|) ≤
        ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ l), Real.log ‖LSeries (fun n : ℕ => χ n) (σ : ℂ)‖ := by
      rw [← sum_neg_distrib]
      have hbij : ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ l), Real.log ‖LSeries (fun n : ℕ => χ n) (σ : ℂ)‖ =
          ∑ χ : {χ : DirichletCharacter ℂ l // χ ≠ 1}, Real.log ‖LSeries (fun n : ℕ => χ.1 n) (σ : ℂ)‖ := by
        symm
        refine Finset.sum_bij (fun χ _ => χ.1) (fun χ _ => mem_erase.mpr ⟨χ.2, mem_univ _⟩)
          (fun a _ b _ h => Subtype.ext h)
          (fun χ hχ => ⟨⟨χ, (mem_erase.mp hχ).1⟩, mem_univ _, rfl⟩) (fun _ _ => rfl)
      rw [hbij]
      exact sum_le_sum fun χ _ => (neg_abs_le (cχ χ)).trans (hcχ χ σ hσ1 hσ2)
    dsimp [C_char]
    linarith
  -- Step 4: Set `σ = 1 + 1 / log U` and bound tail `p > U` via `sum_prime_log_div_rpow_le`
  refine ⟨C_char / ((l - 1 : ℕ) : ℝ) + 14, fun U hU => ?_⟩
  exact mertens_of_estimate hl C_char U hU (fun σ h h' _ => hsum_log_lb σ h h')

end MertensAP
end Erdos980Mertens
namespace OMA.A277312
open OMA.TotientPrimePairs Finset Filter Real ArithmeticFunction

lemma subset_weight {A : Finset ℕ} {Z : ℕ} (h : ∀ n ∈ A, Squarefree n ∧
    n.primeFactors ⊆ Nat.primesLE Z) (f : ℕ → ℝ) (hf : ∀ p, 0 ≤ f p) :
    ∑ n ∈ A, ∏ p ∈ n.primeFactors, f p ≤ ∏ p ∈ Nat.primesLE Z, (1 + f p) := by
  have hi : Set.InjOn Nat.primeFactors ↑A := by
    intro m hm n hn e
    rw [← Nat.prod_primeFactors_of_squarefree (h m hm).1,
        ← Nat.prod_primeFactors_of_squarefree (h n hn).1,e]
  have hs : A.image Nat.primeFactors ⊆ (Nat.primesLE Z).powerset := by
    intro s hs
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hs
    exact mem_powerset.mpr (h m hm).2
  rw [prod_one_add, ← sum_image hi (f := fun s => ∏ p ∈ s, f p)]
  exact sum_le_sum_of_subset_of_nonneg hs fun s _ _ => prod_nonneg fun p _ => hf p

lemma shifted_prod {n : ℕ} (hs : Squarefree n) (a : ℕ → ℝ) :
    (∏ p ∈ n.primeFactors, Real.exp (a p) / (p:ℝ)) =
      Real.exp (∑ p ∈ n.primeFactors, a p) / (n:ℝ) := by
  rw [prod_div_distrib,← Real.exp_sum, ← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hs]

lemma weight_prod {Z : ℕ} (hZ : 2 ≤ Z) (f : ℕ → ℝ) (hf : ∀ p, 0 ≤ f p) :
    ∏ p ∈ Nat.primesLE Z, (1 + f p) ≤ Real.exp
      (∑ p ∈ Nat.primesLE Z, (f p - (p:ℝ)⁻¹)) * (Real.exp 4 * (1 + Real.log Z)) := by
  calc
    _ ≤ ∏ p ∈ Nat.primesLE Z, Real.exp (f p) :=
      prod_le_prod (fun p _ => add_nonneg zero_le_one (hf p))
        fun p _ => by simpa [add_comm] using Real.add_one_le_exp (f p)
    _ = Real.exp (∑ p ∈ Nat.primesLE Z, (f p-(p:ℝ)⁻¹)) *
          ∏ p ∈ Nat.primesLE Z, Real.exp ((p:ℝ)⁻¹) := by
      rw [← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add,sum_sub_distrib,sub_add_cancel]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      refine le_trans ?_ (primeEulerProduct_le hZ)
      apply prod_le_prod (fun _ _ => (Real.exp_pos _).le)
      intro p hp
      have hp' := (primeEulerFactor_bounds (Nat.mem_primesLE.mp hp).2).1
      unfold primeEulerFactor at hp'
      rw [← inv_inv (Real.exp _), ← Real.exp_neg]
      exact inv_anti₀ hp' (by linarith [Real.add_one_le_exp (-(p:ℝ)⁻¹)])

def smoothSet (X Z : ℕ) : Finset ℕ :=
  (Icc 1 X).filter fun n => Squarefree n ∧ n.primeFactors ⊆ Nat.primesLE Z

lemma smooth_step {X Z : ℕ} (hX : 1 ≤ X) {t : ℝ} (ht : t ≤ 1) :
    ((smoothSet X Z).card : ℝ) ≤ (X:ℝ) / Real.exp (t * Real.log X) *
      ∏ p ∈ Nat.primesLE Z, (1 + Real.exp (t * Real.log p) / p) := by
  let f (p : ℕ) := Real.exp (t * Real.log p) / p
  have hX0 : (0:ℝ) < X := by exact_mod_cast hX
  have hs := subset_weight (A := smoothSet X Z) (Z := Z) (fun n h => (mem_filter.mp h).2)
    f (fun p => by unfold f; positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs
    (by positivity : 0 ≤ (X:ℝ) / Real.exp (t * Real.log X)))
  rw [mul_sum]
  conv_lhs => rw [← mul_one (((smoothSet X Z).card):ℝ), ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun n hn => ?_
  obtain ⟨hmem,hsq,_⟩ := mem_filter.mp hn
  obtain ⟨hn1,hnX⟩ := mem_Icc.mp hmem
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn1
  have he : ∑ p ∈ n.primeFactors, Real.log p = Real.log n := by
    rw [← Real.log_prod (s := n.primeFactors) (f := fun p => (p:ℝ)) (fun p hp => (show (p:ℝ) ≠ 0 by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)),← Nat.cast_prod,
      Nat.prod_primeFactors_of_squarefree hsq]
  have hl := Real.log_le_log hn0 (by exact_mod_cast hnX : (n:ℝ) ≤ X)
  dsimp [f]
  rw [shifted_prod hsq (fun p => t * Real.log p),← mul_sum,he,div_mul_div_comm,
    one_le_div (by positivity)]
  calc
    _ = Real.exp (t*Real.log X + Real.log n) := by rw [Real.exp_add,Real.exp_log hn0]
    _ ≤ Real.exp (Real.log X + t*Real.log n) := Real.exp_le_exp.mpr (by nlinarith)
    _ = _ := by rw [Real.exp_add,Real.exp_log hX0]

lemma smooth_estimate {c : ℝ} (hc : 0 < c) {X Z : ℕ} (hX : 1 ≤ X) (hZ : 2 ≤ Z) {t : ℝ}
    (ht : t ≤ 1) (htZ : t * Real.log Z = c) :
    ((smoothSet X Z).card:ℝ) ≤ (X:ℝ) / Real.exp (t * Real.log X) *
      (Real.exp ((2*c)*Real.exp c) * (Real.exp 4 * (1+Real.log Z))) := by
  have hl := Real.log_pos (by exact_mod_cast hZ : (1:ℝ) < Z)
  have ht0 : 0 < t := pos_of_mul_pos_left (by linarith : 0 < t * Real.log Z) hl.le
  refine (smooth_step hX ht).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine (weight_prod hZ (fun p => Real.exp (t * Real.log p)/p) (fun _ => by positivity)).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ ∑ p ∈ Nat.primesLE Z, (t * Real.exp c) * (Real.log p / p) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hpZ,hpr⟩ := Nat.mem_primesLE.mp hp
      have hp0 : (0:ℝ) < p := by exact_mod_cast hpr.pos
      let u := t * Real.log p
      have hu : 0 ≤ u := mul_nonneg ht0.le (Real.log_nonneg (by exact_mod_cast hpr.one_lt.le))
      have hu' : u ≤ c := (mul_le_mul_of_nonneg_left
        (Real.log_le_log hp0 (by exact_mod_cast hpZ : (p:ℝ) ≤ Z)) ht0.le).trans_eq htZ
      have hx := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-u)) (Real.exp_pos u).le
      rw [Real.exp_neg,mul_inv_cancel₀ (Real.exp_pos _).ne'] at hx
      have hy := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu') hu
      change Real.exp u / p - (p:ℝ)⁻¹ ≤ _
      field_simp
      unfold u at *
      nlinarith only [hx, hy]
    _ ≤ (t * Real.exp c) * (2 * Real.log Z) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_log_prime_div_le Z) (by positivity)
    _ = _ := by linear_combination 2 * Real.exp c * htZ

lemma log_size_top : Tendsto (fun R => Real.log (sizeR R)) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp size_tendsto)

lemma loglog_range (R : ℕ) :
    (5:ℝ)/2 * (R+1) ≤ Real.log (Real.log (sizeR R)) := by
  have hh := Real.log_le_log (by positivity) (log_size_low R)
  rw [Real.log_pow] at hh
  push_cast at hh
  nlinarith [Real.log_two_gt_d9,Nat.cast_nonneg (α:=ℝ) R]

lemma loglog_upper :
    ∀ᶠ R : ℕ in atTop, Real.log (Real.log (sizeR R)) ≤ 5*R := by
  filter_upwards [log_size_upper] with R hu
  have hl := Real.log_le_log (lt_of_lt_of_le (by positivity) (log_size_low R)) hu
  rw [Real.log_pow] at hl
  push_cast at hl
  nlinarith [Real.log_two_lt_d9,Nat.cast_nonneg (α:=ℝ) R]

lemma smooth_numeric {x D L M : ℝ} (hx : 0 ≤ x) (hl : 0 < L) (hd : L^4 ≤ D)
    (hm : M ≤ L^2) (hn : 0 ≤ M) : x/D*M ≤ x/L^2 := by
  calc
    _ ≤ x/L^4 * L^2 := mul_le_mul
      (div_le_div_of_nonneg_left hx (by positivity) hd) hm hn (by positivity)
    _ = _ := by field_simp

end OMA.A277312
namespace OMA.A277312
open OMA.TotientPrimePairs Finset Filter Real ArithmeticFunction

def cnt (l n : ℕ) := (n.primeFactors.filter fun p => p % l = 1).card

def few (X V R l : ℕ) := (Icc 3 (X/V^1000)).filter fun m =>
  Squarefree m ∧ l * cnt l m < R

noncomputable def fewMass (X V R l : ℕ) : ℝ :=
  ∑ m ∈ few X V R l, (m:ℝ)⁻¹

noncomputable def wt (l p : ℕ) := Real.exp (if p % l = 1 then -1 else 0) / p

lemma few_bound {X V R l : ℕ} (hl : l.Prime) :
    fewMass X V R l ≤ Real.exp (R/(l:ℝ)) * ∏ p ∈ Nat.primesLE X, (1 + wt l p) := by
  have hl0 : (0:ℝ) < l := by exact_mod_cast hl.pos
  have hm : ∀ m ∈ few X V R l, Squarefree m ∧ m.primeFactors ⊆ Nat.primesLE X := by
    intro m hm
    have hu := (mem_Icc.mp (mem_filter.mp hm).1).2.trans (Nat.div_le_self ..)
    exact ⟨(mem_filter.mp hm).2.1,fun p hp =>
      Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primeFactors hp).trans hu,Nat.prime_of_mem_primeFactors hp⟩⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (subset_weight hm (wt l) (fun p => by unfold wt; positivity)) (Real.exp_pos _).le)
  rw [mul_sum]
  refine sum_le_sum fun m h => ?_
  have hc := (mem_filter.mp h).2.2
  have hr : (cnt l m:ℝ) ≤ R/(l:ℝ) := by
    rw [le_div_iff₀ hl0,mul_comm]
    exact_mod_cast hc.le
  unfold wt
  rw [shifted_prod (hm m h).1 (fun p => if p%l = 1 then -1 else 0),
    ← sum_filter,sum_const,nsmul_eq_mul,mul_neg_one,← mul_div_assoc,← Real.exp_add]
  rw [← one_div (m:ℝ)]
  exact div_le_div_of_nonneg_right (Real.one_le_exp_iff.mpr (sub_nonneg.mpr hr)) (by positivity)

lemma wt_diff (l X : ℕ) :
    (∑ p ∈ Nat.primesLE X, (wt l p - (p:ℝ)⁻¹)) ≤
    -(1/2:ℝ) * ∑ p ∈ (Nat.primesLE X).filter (fun p => p%l=1), (1:ℝ)/p := by
  rw [sum_filter,mul_sum]
  apply sum_le_sum
  intro p hp
  have hp0 : (0:ℝ) < p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.pos
  unfold wt
  split
  · have h : Real.exp (-1) ≤ 1/2 := by
      rw [Real.exp_neg,← one_div (Real.exp 1)]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.exp_one_gt_d9])
    field_simp
    linarith
  · simp

lemma mertens_nat {l : ℕ} (hl : l.Prime) :
    ∃ C : ℝ, ∀ X : ℕ, 3 ≤ X → Real.log (Real.log X) / l - C ≤
      ∑ p ∈ (Nat.primesLE X).filter (fun p => p%l=1), (1:ℝ)/p := by
  obtain ⟨C,hC⟩ := Erdos980Mertens.mertens_ap_lower hl
  refine ⟨C,fun X hx => ?_⟩
  have h := hC X (by exact_mod_cast hx)
  rw [Nat.floor_natCast] at h
  refine le_trans ?_ h
  have hl1 := hl.one_lt
  have hlg : 0 ≤ Real.log (Real.log X) := by
    apply Real.log_nonneg
    rw [Real.le_log_iff_exp_le (by positivity)]
    linarith [Real.exp_one_lt_d9,show (3:ℝ) ≤ X by exact_mod_cast hx]
  rw [div_mul_eq_mul_div,one_mul]
  gcongr
  · exact_mod_cast (show 0 < l-1 by omega)
  · exact Nat.sub_le l 1

lemma few_exp {l : ℕ} (hl : l.Prime) :
    ∃ D : ℝ, ∀ᶠ R : ℕ in atTop, ∀ V : ℕ,
      fewMass (sizeR R) V R l ≤
        Real.exp (D - (R:ℝ)/(4*l)) * Real.log (sizeR R) := by
  obtain ⟨C,hC⟩ := mertens_nat hl
  refine ⟨C/2+5, ?_⟩
  filter_upwards [size_tendsto.eventually (eventually_ge_atTop 3),
    log_size_top.eventually (eventually_ge_atTop 1)] with R hx hlog V
  let X := sizeR R
  have ht := le_trans (few_bound (X := X) (V := V) (R := R) hl)
    (mul_le_mul_of_nonneg_left (weight_prod (show 2 ≤ X by omega) (wt l)
      (fun p => by unfold wt; positivity)) (Real.exp_pos _).le)
  refine ht.trans ?_
  rw [← mul_assoc, ← Real.exp_add]
  have h1 : (R:ℝ) / l + (∑ p ∈ Nat.primesLE X, (wt l p - (p:ℝ)⁻¹)) ≤
      C/2 - R/(4*l:ℝ) := by
    have h2 := hC X hx
    have h3 := wt_diff l X
    have h4 : (5:ℝ)/2 * (R+1) / l ≤ Real.log (Real.log X) / l :=
      div_le_div_of_nonneg_right (loglog_range R) (by positivity)
    have hl' : (0:ℝ) < l := by exact_mod_cast hl.pos
    have h5 : (R:ℝ)/l - 1/2 * ((5:ℝ)/2 * (R+1) / l) ≤ - (R/(4*l:ℝ)) := by
      field_simp; linarith
    linarith only [h2,h3,h4,h5]
  have h2 : Real.exp 4 * (1 + Real.log X) ≤ Real.exp 5 * Real.log X := by
    rw [show (5:ℝ) = 4+1 by norm_num,Real.exp_add,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    change 1 ≤ Real.log X at hlog
    nlinarith [Real.exp_one_gt_d9]
  refine (mul_le_mul (Real.exp_le_exp.mpr h1) h2
    (mul_nonneg (Real.exp_pos _).le (by change 1 ≤ Real.log X at hlog; linarith))
    (Real.exp_pos _).le).trans ?_
  rw [← mul_assoc, ← Real.exp_add, sub_add_eq_add_sub]

lemma W_linear :
    ∀ᶠ R : ℕ in atTop, W (sizeR R) ≤ (14 * Real.exp 14) * R := by
  filter_upwards [loglog_upper, log_size_top.eventually (eventually_ge_atTop 1),
    eventually_ge_atTop 1] with R h h1 hR
  have hl := Real.log_le_log (by positivity : 0 < 1 + Real.log (sizeR R))
    (show 1 + Real.log (sizeR R) ≤ 2*Real.log (sizeR R) by linarith)
  rw [Real.log_mul (by norm_num) (by linarith)] at hl
  unfold W
  rw [mul_comm 14 (Real.exp 14),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  linarith [Real.log_two_lt_d9,show (1:ℝ) ≤ R by exact_mod_cast hR]

lemma W_exp_pow (k : ℕ) {l : ℕ} (hl : l.Prime) (D C : ℝ) (hc : 0 < C) :
    ∀ᶠ R : ℕ in atTop, C * W (sizeR R) ^ k * Real.exp (D - (R:ℝ)/(4*l)) ≤ 1 := by
  let r := Real.exp (1/(4*l:ℝ))
  have h0 : (0:ℝ) < l := by exact_mod_cast hl.pos
  have hr : 1 < r := Real.one_lt_exp_iff.mpr (by positivity)
  have h := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) k hr).const_mul_left
    (C * (14 * Real.exp 14)^k * Real.exp D)
  filter_upwards [W_linear,h.bound (by norm_num : (0:ℝ) < 1),
    size_tendsto.eventually (eventually_ge_atTop 1)] with R hw hR hx
  rw [Real.norm_eq_abs,Real.norm_eq_abs,one_mul,abs_of_pos (pow_pos (lt_trans zero_lt_one hr) _)] at hR
  have ha := (le_abs_self _).trans hR
  rw [Real.exp_sub,← mul_div_assoc,div_le_one (Real.exp_pos _)]
  have he : Real.exp (R/(4*l:ℝ)) = r^R := by
    unfold r; rw [← Real.exp_nat_mul,mul_one_div]
  rw [he]
  have := W_pos hx
  calc
    _ ≤ C * (14 * Real.exp 14 * R)^k * Real.exp D := by gcongr
    _ = C * (14 * Real.exp 14)^k * Real.exp D * (R:ℝ)^k := by ring
    _ ≤ _ := ha

end OMA.A277312
namespace OMA.A277312
open ArithmeticFunction Finset Filter Real OMA.S_oeis_a277312

lemma sqfree_lcm {k : ℕ} (hs : Squarefree k) :
    carmichael k = k.primeFactors.lcm carmichael := by
  have hp : (k.primeFactors : Set ℕ).Pairwise (Function.onFun Nat.Coprime id) :=
    fun _ hi _ hj he => (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hi)
      (Nat.prime_of_mem_primeFactors hj)).mpr he
  simpa [Nat.prod_primeFactors_of_squarefree hs] using carmichael_finsetProd hp

end OMA.A277312
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

def Light (s : ℕ → ℕ → Finset ℕ) : Prop :=
  ∀ C : ℝ, 0 < C → ∀ᶠ R : ℕ in atTop, ∀ Y : ℕ, sizeR (R-1) ≤ Y → Y ≤ sizeR R →
    C * (R:ℝ)^2 * Real.log (sizeR R) * (s R Y).card ≤ Y

lemma Light.union {s t : ℕ → ℕ → Finset ℕ} (hs : Light s) (ht : Light t) :
    Light (fun R Y => s R Y ∪ t R Y) := by
  intro C hc
  filter_upwards [hs (2*C) (by positivity),ht (2*C) (by positivity),
    log_size_top.eventually (eventually_ge_atTop 0)] with R h1 h2 hl Y hY hy
  refine le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr
    (card_union_le (s R Y) (t R Y))) (by positivity :
      0 ≤ C * (R:ℝ)^2 * Real.log (sizeR R))) ?_
  rw [Nat.cast_add]
  linarith only [h1 Y hY hy,h2 Y hY hy]

lemma Light.biUnion {S : Finset ℕ} {s : ℕ → ℕ → ℕ → Finset ℕ}
    (hs : ∀ l ∈ S, Light (s l)) :
    Light (fun R Y => S.biUnion (fun l => s l R Y)) := by
  induction S using Finset.induction_on with
  | empty =>
    intro C _
    exact Eventually.of_forall (fun R Y _ _ => by simp)
  | @insert a S ha ih =>
    simp only [mem_insert,forall_eq_or_imp] at hs
    simp only [Finset.biUnion_insert]
    exact hs.1.union (ih hs.2)

lemma Light.image {s : ℕ → ℕ → Finset ℕ} (hs : Light s) (f : ℕ → ℕ) :
    Light (fun R Y => (s R Y).image f) := by
  intro C hc
  filter_upwards [hs C hc, log_size_top.eventually (eventually_ge_atTop 0)] with R h hl Y hY hy
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr card_image_le)
    (by positivity : 0 ≤ C*(R:ℝ)^2 * Real.log (sizeR R))).trans (h Y hY hy)

lemma find_scale (p : ℕ) : ∃ R, 2*p ≤ sizeR R :=
  (size_tendsto.eventually (eventually_ge_atTop (2*p))).exists

noncomputable def scale (p : ℕ) := Nat.find (find_scale p)

lemma scale_le (p : ℕ) : 2*p ≤ sizeR (scale p) := Nat.find_spec (find_scale p)

lemma scale_lt {p R : ℕ} (hp : scale p = R) (hR : 1 ≤ R) : sizeR (R-1) < 2*p :=
  lt_of_not_ge (Nat.find_min (find_scale p) (show R-1 < scale p by omega))

def Regular (P : ℕ → ℕ → Prop) : Prop :=
  ∃ s, Light s ∧ ∀ᶠ R : ℕ in atTop, ∀ p, Nat.Prime p → scale p = R →
    ∀ Y, 2*p ≤ Y → Y ≤ sizeR R → p ∉ s R Y → P R p

open scoped Classical in
noncomputable def omitted (P : ℕ → ℕ → Prop) (R : ℕ) :=
  (Nat.primesLE (sizeR R)).filter fun p => scale p = R ∧ ¬ P R p

lemma rank_mass {s : Finset ℕ} {X : ℕ} {A : ℝ} (_hA : 0 < A)
    (h : ∀ p ∈ s, 0 < p ∧ p ≤ X ∧ A * ((s.filter (· ≤ p)).card:ℝ) ≤ 2*p) :
    A * mass s ≤ 2 * (1 + Real.log X) := by
  let f (p : ℕ) := (s.filter (· ≤ p)).card
  have hi : StrictMonoOn f ↑s := by
    intro a ha b hb hab
    apply card_lt_card
    constructor
    · intro p hp
      obtain ⟨hm,hp⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨hm,hp.trans hab.le⟩
    · intro h'
      exact hab.not_ge (mem_filter.mp (h' (mem_filter.mpr ⟨hb,le_rfl⟩))).2
  have hf (p : ℕ) (hp : p ∈ s) : 0 < f p :=
    card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,le_rfl⟩⟩
  have hsub : s.image f ⊆ Icc 1 X := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    refine mem_Icc.mpr ⟨hf p hp,?_⟩
    have hs : s ⊆ Icc 1 X := fun q hq => mem_Icc.mpr ⟨(h q hq).1,(h q hq).2.1⟩
    exact (card_filter_le ..).trans ((card_le_card hs).trans (by simp [Nat.card_Icc]))
  have hh : ∑ u ∈ Icc 1 X, (u:ℝ)⁻¹ ≤ 1 + Real.log X := by
    have h' := harmonic_le_one_add_log X
    rw [harmonic_eq_sum_Icc] at h'
    push_cast at h'
    exact h'
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans hh)
      (by norm_num : (0:ℝ) ≤ 2))
  rw [sum_image hi.injOn,mass,mul_sum,mul_sum]
  apply sum_le_sum
  intro p hp
  have hp0 := (h p hp).1
  have hf0 := hf p hp
  field_simp
  rw [mul_comm _ (2:ℝ)]
  exact (h p hp).2.2

lemma Regular.mass_bound {P : ℕ → ℕ → Prop} (hr : Regular P) :
    ∀ᶠ R : ℕ in atTop, mass (omitted P R) ≤ 4 * (1/(R:ℝ)^2) := by
  classical
  obtain ⟨s,hs,ht⟩ := hr
  filter_upwards [hs 1 (by norm_num),ht,eventually_ge_atTop 1,
    log_size_top.eventually (eventually_ge_atTop 1)] with R h h' hR hl
  have hlog : 0 < Real.log (sizeR R) := by linarith
  have hp (p : ℕ) (hp : p ∈ omitted P R) :
      0 < p ∧ p ≤ sizeR R ∧
        (R:ℝ)^2 * Real.log (sizeR R) * (((omitted P R).filter (· ≤ p)).card:ℝ) ≤ 2*p := by
    obtain ⟨hm,he,_⟩ := mem_filter.mp hp
    obtain ⟨hx,hpr⟩ := Nat.mem_primesLE.mp hm
    refine ⟨hpr.pos,hx,?_⟩
    have hsub : (omitted P R).filter (· ≤ p) ⊆ s R (2*p) := by
      intro q hq
      obtain ⟨hm,hqp⟩ := mem_filter.mp hq
      obtain ⟨hm,heq,hbad⟩ := mem_filter.mp hm
      have hn : q ∈ s R (2*p) := Classical.byContradiction fun ho => hbad
        (h' q (Nat.mem_primesLE.mp hm).2 heq (2*p) (by omega) (he ▸ scale_le p) ho)
      exact hn
    have hb := h (2*p) (scale_lt he hR).le (he ▸ scale_le p)
    rw [one_mul,Nat.cast_mul,Nat.cast_ofNat] at hb
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hsub))
      (by positivity)).trans hb
  have hb := rank_mass (by positivity) hp
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hlog
  nlinarith only [hb,hl]

end OMA.A277312
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

lemma level_prev {R : ℕ} (hR : 1 ≤ R) :
    levelR R = levelR (R-1)^16 := by
  unfold levelR
  rw [← pow_mul,show 4*(R+1) = 4*(R-1+1)+4 by omega,pow_add]
  rfl

lemma block_lower {R : ℕ} (hR : 1 ≤ R) : 2 * levelR R ≤ sizeR (R-1) := by
  have h := level_ge R
  refine (Nat.mul_le_mul_right _ h).trans ?_
  rw [← sq,level_prev hR,← pow_mul,sizeR]
  exact Nat.pow_le_pow_right (by have := level_ge (R-1); omega) (by unfold exponentR; omega)

lemma block_log {R Y : ℕ} (hr : 1 ≤ R) (hY : sizeR (R-1) ≤ Y) :
    (R:ℝ) * Real.log ((levelR R ^ 1000:ℕ):ℝ) ≤ 16 * Real.log Y := by
  have hv := level_ge R
  have hx : 0 < sizeR (R-1) := by have := block_lower hr; omega
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.log_le_log
    (by positivity) (by exact_mod_cast hY : (sizeR (R-1):ℝ) ≤ Y)) (by norm_num : (0:ℝ) ≤ 16))
  rw [(log_sizes _).2,level_prev hr,Nat.cast_pow,Nat.cast_pow,Real.log_pow,Real.log_pow]
  unfold exponentR
  rw [Nat.sub_add_cancel hr]
  push_cast
  exact le_of_eq (by ring)

lemma scale_poly {C : ℝ} (hc : 0 < C) : ∀ᶠ R : ℕ in atTop,
    C*(R:ℝ)^2 ≤ Real.log (sizeR R) := by
  filter_upwards [size_tendsto.eventually (W_eventual 2 hc)] with R h
  have he : (R:ℝ) ≤ W (sizeR R) := le_trans (by exact_mod_cast
    (show R ≤ exponentR R by unfold exponentR; omega)) (exponent_le_W R)
  exact le_trans (by gcongr) h

lemma light_simple (s : ℕ → ℕ → Finset ℕ)
    (h : ∀ᶠ R : ℕ in atTop, ∀ Y, sizeR (R-1) ≤ Y → Y ≤ sizeR R →
      ((s R Y).card:ℝ) ≤ (Y:ℝ) / Real.log (sizeR R)^2) : Light s := by
  intro C hc
  filter_upwards [h,scale_poly hc,log_size_top.eventually (eventually_ge_atTop 1)] with
    R hh hr hl Y hY hy
  have ht : 0 < Real.log (sizeR R) := by linarith
  have h' := (le_div_iff₀ (by positivity)).mp (hh Y hY hy)
  rw [mul_comm] at h'
  refine le_trans ?_ h'
  rw [sq (Real.log _)]
  gcongr

set_option maxRecDepth 4096 in
lemma smooth_light : Light fun R Y => smoothSet Y (levelR R ^ 1000) := by
  apply light_simple
  let C := Real.exp (2*500 * Real.exp 500) * Real.exp 4
  filter_upwards [loglog_upper, log_size_top.eventually (eventually_ge_atTop (2*C)),
    log_size_top.eventually (eventually_ge_atTop 1),eventually_ge_atTop 1] with R hu hc h1 hr Y hY hy
  let Z := levelR R ^ 1000
  let X := sizeR R
  have hv := level_ge R
  have hz : 2 ≤ Z := hv.trans (Nat.le_self_pow (by decide) _)
  have hx : 1 ≤ Y := by have := block_lower hr; omega
  have he := block_log hr hY
  have h500 : 500 ≤ Real.log Z := by
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 2) (by exact_mod_cast hv : (2:ℝ) ≤ levelR R)
    unfold Z; rw [Nat.cast_pow,Real.log_pow]; norm_num; linarith [Real.log_two_gt_d9]
  let t := 500 / Real.log Z
  have ht : t ≤ 1 := (div_le_one (by linarith : 0 < Real.log Z)).mpr h500
  have htZ : t * Real.log Z = 500 := div_mul_cancel₀ _ (by linarith)
  have hx0 : 0 < Real.log X := by change 0 < Real.log (sizeR R); linarith
  have htX : Real.log X ^ 4 ≤ Real.exp (t * Real.log Y) := by
    apply (Real.log_le_iff_le_exp (by positivity)).mp
    rw [Real.log_pow]
    norm_num
    change Real.log (Real.log X) ≤ _ at hu
    change (R:ℝ) * Real.log Z ≤ _ at he
    have ht0 := pos_of_mul_pos_left (by linarith : 0 < t*Real.log Z) (by linarith)
    have he' := mul_le_mul_of_nonneg_left he ht0.le
    rw [mul_left_comm,htZ] at he'
    linarith [Nat.cast_nonneg (α:=ℝ) R]
  have hxZ : Real.log Z ≤ Real.log X := by
    apply Real.log_le_log (by positivity)
    exact_mod_cast (show Z ≤ X from Nat.pow_le_pow_right (by omega : 0 < levelR R)
      (by unfold exponentR; omega : 1000 ≤ exponentR R))
  have hm : C * (1 + Real.log Z) ≤ (Real.log X)^2 := by
    change 2*C ≤ Real.log X at hc
    have : 0 ≤ C := by unfold C; positivity
    nlinarith
  refine (smooth_estimate (by norm_num : (0:ℝ) < 500) hx hz ht htZ).trans ?_
  rw [← mul_assoc (Real.exp _) (Real.exp 4)]
  exact smooth_numeric (Nat.cast_nonneg Y) hx0 htX hm
    (mul_nonneg (by positivity) (by linarith))

lemma W_mono {x y : ℕ} (hx : 1 ≤ x) (hy : x ≤ y) : W x ≤ W y := by
  have hl : 0 ≤ Real.log x := Real.log_nonneg (by exact_mod_cast hx)
  unfold W
  gcongr

lemma divs_mono {X Y m : ℕ} (hy : Y ≤ X) : divs Y m ⊆ divs X m := by
  intro g hg
  obtain ⟨hd,hh⟩ := mem_filter.mp hg
  exact mem_filter.mpr ⟨hd,hh.trans hy⟩

lemma fewMass_mono {X Y V R l : ℕ} (hy : Y ≤ X) :
    fewMass Y V R l ≤ fewMass X V R l := by
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
  exact filter_subset_filter _ (Icc_subset_Icc le_rfl (Nat.div_le_div_right hy))

end OMA.A277312
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

def Saving (e : ℕ → ℝ) : Prop :=
  (∀ R, 0 ≤ e R) ∧ ∀ C : ℝ, 0 < C → ∀ᶠ R : ℕ in atTop, C * W (sizeR R)^7 * e R ≤ 1

lemma rowUnion_light {F : ℕ → ℕ → ℕ → ℕ → Finset ℕ}
    (hF : ∀ {X V m g : ℕ}, 2 < m → g ∈ divs X m → (F X V m g).card ≤ (row X V m g).card)
    {A : ℕ → ℕ → Finset ℕ} {e : ℕ → ℝ}
    (ha : ∀ R Y, A R Y ⊆ Icc 3 (Y / levelR R ^ 1000)) (he : Saving e)
    (hmass : ∀ᶠ R : ℕ in atTop, ∀ Y ≤ sizeR R,
      ∑ m ∈ A R Y, (m:ℝ)⁻¹ ≤ e R * Real.log (sizeR R)) :
    Light fun R Y => rowUnion F Y (levelR R) (A R Y) := by
  intro C hc
  filter_upwards [hmass,he.2 (8*C) (by positivity),eventually_ge_atTop 4,
    log_size_upper,scale_poly (C := 2*C) (by positivity)] with R hd hw hR htop he' Y hY hy
  let V := levelR R
  let X := sizeR R
  let B := exponentR R
  have hV := level_ge R
  have hv : (1:ℝ) < V := by exact_mod_cast hV
  have hv' := Real.log_pos hv
  have hY2 : 2 ≤ Y := by have := block_lower (show 1 ≤ R by omega); omega
  have hX : 2 ≤ X := hY2.trans hy
  have hx : 0 < Real.log X := Real.log_pos (by exact_mod_cast hX)
  have hwp := W_pos (show 1 ≤ X by omega)
  have hlog : Real.log X = B * Real.log V := (log_sizes R).2
  have hτ : ∀ m ≤ Y, (divs Y m).card ≤ V^350 := fun _ h =>
    (card_le_card (divs_mono hy)).trans (divs_uniform hR (h.trans hy))
  have hbound := rowUnion_count hF hY2 hV hτ (ha R Y)
  have he0 := he.1 R
  have ht : 8*C*(R:ℝ)^2 * (B:ℝ)^2 * W X ^ 3 * e R ≤ 1 := by
    calc
      _ ≤ 8*C*W X ^ 2 * W X ^ 2 * W X ^ 3 * e R := by
        have ha : (B:ℝ) ≤ W X := exponent_le_W R
        have hr : (R:ℝ) ≤ W X := le_trans (by exact_mod_cast
          (show R ≤ B by unfold B exponentR; omega)) ha
        gcongr
      _ = 8*C*W X ^ 7*e R := by ring
      _ ≤ _ := hw
  have hm : C * (R:ℝ)^2 * Real.log X *
      (4 * Y * W Y ^ 3 * (∑ m ∈ A R Y, (m:ℝ)⁻¹) / (Real.log V)^2)
      ≤ (Y:ℝ)/2 := by
    calc
      _ ≤ C * (R:ℝ)^2 * Real.log X *
          (4 * Y * W X ^ 3 * (e R * Real.log X) / (Real.log V)^2) := by
        have hwp' := W_pos (show 1 ≤ Y by omega)
        have hw' : W Y ≤ W X := W_mono (by omega) hy
        have hm : (∑ m ∈ A R Y, (m:ℝ)⁻¹) ≤ e R * Real.log X := hd Y hy
        have hh : 0 ≤ ∑ m ∈ A R Y, (m:ℝ)⁻¹ := sum_nonneg fun _ _ => by positivity
        gcongr
      _ = (Y:ℝ)/2 * (8*C*(R:ℝ)^2 * (B:ℝ)^2 * W X ^ 3 * e R) := by
        rw [hlog]; field_simp; ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) ht
  have herr : C * (R:ℝ)^2 * Real.log X * ((Y:ℝ)/(V:ℝ)^10) ≤ (Y:ℝ)/2 := by
    have h1 : Real.log X ≤ V := by
      linarith [log_size_level R,show (0:ℝ) ≤ 2^(5*R) by positivity]
    have hl' : 2*C*(R:ℝ)^2 * Real.log X ≤ (V:ℝ)^10 := by
      refine le_trans ?_ (pow_le_pow_right₀ hv.le (by decide : 2 ≤ 10))
      rw [sq (V:ℝ)]
      exact mul_le_mul (he'.trans h1) h1 hx.le (by positivity)
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [mul_le_mul_of_nonneg_left hl' (Nat.cast_nonneg (α:=ℝ) Y)]
  refine (mul_le_mul_of_nonneg_left hbound
    (by positivity : 0 ≤ C * (R:ℝ)^2 * Real.log X)).trans ?_
  rw [mul_add]
  linarith only [hm,herr]

lemma cover_light {A : ℕ → ℕ → Finset ℕ} {e : ℕ → ℝ}
    (ha : ∀ R Y, A R Y ⊆ Icc 3 (Y / levelR R ^ 1000)) (he : Saving e)
    (hmass : ∀ᶠ R : ℕ in atTop, ∀ Y ≤ sizeR R,
      ∑ m ∈ A R Y, (m:ℝ)⁻¹ ≤ e R * Real.log (sizeR R)) :
    Light fun R Y => anyCover Y (levelR R) (A R Y) := by
  exact rowUnion_light (F:=row) (fun _ _ => le_rfl) ha he hmass

def localExc (l R Y : ℕ) := anyCover Y (levelR R) (few Y (levelR R) R l)

lemma localExc_light {l : ℕ} (hl : l.Prime) : Light (localExc l) := by
  obtain ⟨D,hD⟩ := few_exp hl
  apply cover_light (A := fun R Y => few Y (levelR R) R l)
    (e := fun R => Real.exp (D-(R:ℝ)/(4*l))) (fun _ _ => filter_subset _ _)
  · exact ⟨fun _ => (Real.exp_pos _).le,W_exp_pow 7 hl D⟩
  · filter_upwards [hD] with R h Y hy
    exact (fewMass_mono hy).trans (h (levelR R))

lemma scale_prime {p R : ℕ} (he : scale p = R) (hr : 1 ≤ R) : levelR R < p := by
  have := scale_lt he hr
  have := block_lower hr
  omega

lemma many_regular (S : Finset ℕ) (hS : ∀ l ∈ S, Nat.Prime l) :
    Regular fun R p => ∀ k < p^2, k - carmichael k = p → ∀ l ∈ S, R ≤ l * cnt l k := by
  have hs := (smooth_light.image (fun k => k - carmichael k)).union
    (Light.biUnion (S := S) (s := localExc) fun l hl => localExc_light (hS l hl))
  refine ⟨_,hs,?_⟩
  filter_upwards [eventually_ge_atTop 1] with R hr p hpr he Y h2p hy hout k hk hkp l hl
  simp only [mem_union,not_or,mem_biUnion,not_exists,not_and] at hout
  let V := levelR R
  have hV := level_ge R
  have hvp := scale_prime he hr
  obtain ⟨hpk,ho,hsq,hn⟩ := witness_shape hpr (by omega) hk hkp
  have hkl := two_lam_lt (by omega) ho hsq hn
  have hx : k ≤ Y := by omega
  have hq : ∃ q ∈ k.primeFactors, V^1000 < q := by
    by_contra! h
    apply hout.1
    apply mem_image.mpr
    exact ⟨k,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hx⟩,hsq,
      fun q hq => Nat.mem_primesLE.mpr ⟨h q hq,Nat.prime_of_mem_primeFactors hq⟩⟩,hkp⟩
  by_contra! hc
  apply hout.2 l hl
  refine anyCover_mem hV hpr hvp hpk hx hsq hkp hn hq ?_
  intro m hm hs' hd hmul
  have hcnt : cnt l m ≤ cnt l k :=
    card_le_card (filter_subset_filter _ (Nat.primeFactors_mono hd hsq.ne_zero))
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hm,(Nat.le_div_iff_mul_le
    (pow_pos (show 0 < V by unfold V; omega) 1000)).mpr hmul⟩,hs',
      lt_of_le_of_lt (Nat.mul_le_mul_left _ hcnt) hc⟩

end OMA.A277312
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

lemma Regular.imp {P Q : ℕ → ℕ → Prop} (hp : Regular P)
    (h : ∀ᶠ R : ℕ in atTop, ∀ p, Nat.Prime p → scale p = R → P R p → Q R p) :
    Regular Q := by
  obtain ⟨s,hs,ht⟩ := hp
  refine ⟨s,hs,?_⟩
  filter_upwards [ht,h] with R h' hR p hp he Y hY hy hnot
  exact hR p hp he (h' p hp he Y hY hy hnot)

lemma log_error {c : ℝ} (hc : 0 < c) (D : ℝ) :
    ∀ᶠ R : ℕ in atTop, 10 * Real.log R + D ≤ c * R := by
  have h := Real.isLittleO_log_id_atTop.bound (by positivity : 0 < c/20)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (2*D/c))] with R hh hl
  rw [Real.norm_eq_abs,Real.norm_eq_abs,id_eq,abs_of_nonneg (Nat.cast_nonneg R : (0:ℝ) ≤ R)] at hh
  rw [div_le_iff₀ hc] at hl
  linarith [le_abs_self (Real.log R)]

open OMA.TotientPrimePairs in
lemma prime_mass_upper {X : ℕ} (hx : 2 ≤ X) :
    (∑ p ∈ Nat.primesLE X, 1 / (p:ℝ)) ≤ Real.log (1+Real.log X) + 6 := by
  refine le_trans ?_ (sum_singlePrimeWeight_le hx)
  apply sum_le_sum
  intro p hp
  have h : 0 < p-1 := by have := (Nat.mem_primesLE.mp hp).2.one_lt; omega
  rw [one_div,singlePrimeWeight]
  exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.sub_le p 1)

lemma size_mono : Monotone sizeR := by
  intro a b h
  have hl : levelR a ≤ levelR b := by unfold levelR; gcongr <;> norm_num
  have ha : 1 ≤ levelR a := by have := level_ge a; omega
  unfold sizeR exponentR
  gcongr <;> omega

end OMA.A277312
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma witness_if_finite
    (hf : {n : ℕ | 1 ≤ n ∧ a n = prime n ^ 2}.Finite) :
    ∃ M, ∀ p > M, Nat.Prime p → ∃ k < p^2, k - carmichael k = p := by
  obtain ⟨N,hN⟩ := (hf.image prime).bddAbove
  refine ⟨N+2,fun p hp hpr => ?_⟩
  by_contra! h
  have hu : p ≤ N := hN (index_of_clean hpr (by omega) h)
  omega

lemma witness_factor_lt {p k q : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hk : k < p^2) (he : k - carmichael k = p) (hq : q ∈ k.primeFactors) : q < p := by
  obtain ⟨hpk,ho,hs,hn⟩ := witness_shape hp (by omega) hk he
  have hw := two_lam_lt (by omega) ho hs hn
  have hq' := Nat.prime_of_mem_primeFactors hq
  obtain ⟨m,h⟩ := Nat.dvd_of_mem_primeFactors hq
  have hm : 2 ≤ m := by
    by_contra! hm
    rcases (show m = 0 ∨ m = 1 by omega) with hm|hm
    · simp [hm] at h; omega
    · rw [h,hm,mul_one] at hn
      contradiction
  have h2 := Nat.mul_le_mul_left q hm
  omega

end OMA.A277312
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma mass_mono {s t : Finset ℕ} (hs : s ⊆ t) : mass s ≤ mass t :=
  sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => by positivity

lemma mass_nonneg (s : Finset ℕ) : 0 ≤ mass s :=
  sum_nonneg fun _ _ => by positivity

lemma mem_omitted (P : ℕ → ℕ → Prop) {p R : ℕ} (hp : p.Prime) (he : scale p = R)
    (h : ¬ P R p) : p ∈ omitted P R := by
  classical
  have hl := scale_le p
  rw [he] at hl
  exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by omega,hp⟩,he,h⟩

end OMA.A277312
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma log_nat_nonneg (n : ℕ) : 0 ≤ Real.log n := by
  by_cases hn : n = 0
  · simp [hn]
  exact Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hn)

lemma log_nat_step (n : ℕ) : Real.log n ≤ Real.log (n+1 : ℕ) := by
  by_cases hn : n = 0
  · simp [hn]
  exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ n)

end OMA.A277312
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

lemma mass_union_le (S T : Finset ℕ) : mass (S ∪ T) ≤ mass S + mass T := by
  have he : mass (S ∪ T) + mass (S ∩ T) = mass S + mass T := sum_union_inter
  linarith [mass_nonneg (S ∩ T)]

lemma mass_biUnion_le (S : Finset ℕ) (F : ℕ → Finset ℕ) :
    mass (S.biUnion F) ≤ ∑ i ∈ S, mass (F i) := by
  induction S using Finset.induction_on with
  | empty => simp [mass]
  | @insert i s hi ih =>
    rw [biUnion_insert,sum_insert hi]
    exact (mass_union_le ..).trans (add_le_add_right ih _)

end OMA.A277312
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

lemma inv_interval (Y : ℕ) : (∑ i ∈ Icc 1 Y, (i:ℝ)⁻¹) ≤ 1 + Real.log Y := by
  have h := harmonic_le_one_add_log Y
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  exact h

end OMA.A277312
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

lemma lam_le_self {m : ℕ} (hm : 0 < m) : carmichael m ≤ m :=
  (Nat.le_of_dvd (Nat.totient_pos.mpr hm) (carmichael_dvd_totient m)).trans (Nat.totient_le m)

end OMA.A277312
namespace OMA.A277312
open OMA.TotientPrimePairs Finset Real ArithmeticFunction

structure Cyclic (m : ℕ) : Prop where
  sq : Squarefree m
  cop : m.Coprime (carmichael m)

lemma lam_parent {m r : ℕ} (hs : Squarefree m) (hr : r ∈ (carmichael m).primeFactors) :
    ∃ q ∈ m.primeFactors, r < q ∧ r ∣ carmichael q := by
  have hp := Nat.prime_of_mem_primeFactors hr
  have hd := Nat.dvd_of_mem_primeFactors hr
  rw [sqfree_lcm hs] at hd
  obtain ⟨q,hq,hdiv⟩ := (hp.prime.dvd_finsetProd_iff carmichael).mp
    (hd.trans (Finset.lcm_dvd_prod ..))
  have hpr := Nat.prime_of_mem_primeFactors hq
  exact ⟨q,hq,(Nat.le_of_dvd (lam_pos hpr.pos) hdiv).trans_lt (lam_lt hpr.one_lt),hdiv⟩

lemma Cyclic.larger {m n r : ℕ} (hm : Cyclic m) (hn : Cyclic n)
    (hr : r ∈ m.primeFactors) (hr' : r ∈ (carmichael n).primeFactors) :
    ∃ q ∈ n.primeFactors \ m.primeFactors, r < q := by
  obtain ⟨q,hq,hlt,hdiv⟩ := lam_parent hn.sq hr'
  refine ⟨q,Finset.mem_sdiff.mpr ⟨hq,?_⟩,hlt⟩
  intro h
  have hd : r ∣ carmichael m := by rw [sqfree_lcm hm.sq]; exact hdiv.trans (dvd_lcm h)
  exact (Nat.prime_of_mem_primeFactors hr).not_dvd_one
    (hm.cop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hr) hd)

lemma Cyclic.unique {m n : ℕ} (hm : Cyclic m) (hn : Cyclic n)
    (h : m.primeFactors ⊆ n.primeFactors ∪ (carmichael n).primeFactors)
    (h' : n.primeFactors ⊆ m.primeFactors ∪ (carmichael m).primeFactors) : m = n := by
  suffices he : m.primeFactors = n.primeFactors by
    rw [← Nat.prod_primeFactors_of_squarefree hm.sq,
        ← Nat.prod_primeFactors_of_squarefree hn.sq,he]
  let E := (m.primeFactors \ n.primeFactors) ∪ (n.primeFactors \ m.primeFactors)
  by_contra hh
  have he : E.Nonempty := by
    by_contra he
    apply hh
    exact Subset.antisymm (fun p hp => by
      by_contra ha; exact he ⟨p,mem_union_left _ (Finset.mem_sdiff.mpr ⟨hp,ha⟩)⟩)
      (fun p hp => by
        by_contra ha; exact he ⟨p,mem_union_right _ (Finset.mem_sdiff.mpr ⟨hp,ha⟩)⟩)
  obtain ⟨r,hr,hmax⟩ := exists_max_image E id he
  rcases mem_union.mp hr with hr|hr
  · obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp hr
    obtain ⟨q,hq,hlt⟩ := hm.larger hn ha ((mem_union.mp (h ha)).resolve_left hb)
    exact hlt.not_ge (hmax q (mem_union_right _ hq))
  · obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp hr
    obtain ⟨q,hq,hlt⟩ := hn.larger hm ha ((mem_union.mp (h' ha)).resolve_left hb)
    exact hlt.not_ge (hmax q (mem_union_left _ hq))

end OMA.A277312
namespace OMA.A277312
open Finset Filter ArithmeticFunction

lemma character_period {l : ℕ} [NeZero l] {χ : DirichletCharacter ℂ l} (hχ : χ ≠ 1)
    (a : ℕ) : ∑ i ∈ range l, χ (↑(a+i) : ZMod l) = 0 := by
  refine Eq.trans ?_ (MulChar.sum_eq_zero_of_ne_one hχ)
  refine sum_bij' (fun i _ => (↑(a+i) : ZMod l))
    (fun x _ => (x - (a:ZMod l)).val) (fun _ _ => mem_univ _)
    (fun x _ => mem_range.mpr (ZMod.val_lt _)) ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    rw [Nat.cast_add,add_sub_cancel_left,ZMod.val_natCast_of_lt (mem_range.mp hi)]
  · intro x hx
    rw [Nat.cast_add,ZMod.natCast_zmod_val,add_sub_cancel]

lemma character_sum {l : ℕ} [NeZero l] {χ : DirichletCharacter ℂ l} (hχ : χ ≠ 1)
    (a n : ℕ) : ‖∑ i ∈ range n, χ (↑(a+i) : ZMod l)‖ ≤ (l:ℝ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hl : n < l
    · refine (norm_sum_le ..).trans ((sum_le_sum fun i hi => χ.norm_le_one _).trans ?_)
      simpa using (show (n:ℝ) ≤ l by exact_mod_cast hl.le)
    have h0 : 0 < l := NeZero.pos l
    have h1 := ih (n-l) (by omega)
    conv_lhs => rw [show n = l+(n-l) by omega, sum_range_add]
    rw [character_period hχ,zero_add]
    simpa only [Nat.cast_add,ZMod.natCast_self,zero_add] using h1

lemma abel_norm {g : ℕ → ℂ} {M : ℝ} (h : ∀ n, ‖∑ i ∈ range n, g i‖ ≤ M)
    (f : ℕ → ℝ) (hf : Antitone f) (hn : ∀ n, 0 ≤ f n) (n : ℕ) :
    ‖∑ i ∈ range n, (f i : ℂ) * g i‖ ≤ f 0 * M := by
  have hu (k : ℕ) : ‖(∑ i ∈ range k, (f i : ℂ) * g i) -
      (f k : ℂ) * ∑ i ∈ range k, g i‖ ≤ (f 0 - f k) * M := by
    induction k with
    | zero => simp
    | succ k ih =>
      let G := ∑ i ∈ range (k+1), g i
      have hx := norm_add_le
        ((∑ i ∈ range k, (f i:ℂ) * g i) - (f k:ℂ) * ∑ i ∈ range k, g i)
        ((↑(f k - f (k+1)):ℂ) * G)
      have hd := sub_nonneg.mpr (hf (Nat.le_succ k))
      have he : ‖(↑(f k - f (k+1)):ℂ) * G‖ ≤ (f k - f (k+1))*M := by
        rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hd]
        exact mul_le_mul_of_nonneg_left (h _) hd
      refine le_trans (le_of_eq ?_) (hx.trans ((add_le_add ih he).trans (le_of_eq (by ring))))
      congr 1
      unfold G
      rw [sum_range_succ,sum_range_succ,Complex.ofReal_sub]
      ring
  have hs : ‖(f n:ℂ) * ∑ i ∈ range n, g i‖ ≤ f n * M := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hn _)]
    exact mul_le_mul_of_nonneg_left (h _) (hn _)
  have hb := (norm_add_le ..).trans (add_le_add (hu n) hs)
  rw [sub_add_cancel] at hb
  exact hb.trans (le_of_eq (by ring))

end OMA.A277312
namespace OMA.A277312
open Finset Filter ArithmeticFunction

lemma kernel_diff {s t : ℝ} (hs : 1 < s) (ht : s ≤ t) :
    AntitoneOn (fun x : ℝ => x^(-s) - x^(-t)) (Set.Ici 3) := by
  have hd (x : ℝ) (hx : x ∈ Set.Ici (3:ℝ)) :
      HasDerivAt (fun x : ℝ => x^(-s) - x^(-t))
        ((-s)*x^(-s-1) - (-t)*x^(-t-1)) x := by
    have hx' : x ≠ 0 := by have : 3 ≤ x := hx; linarith
    exact (Real.hasDerivAt_rpow_const (Or.inl hx')).sub
      (Real.hasDerivAt_rpow_const (Or.inl hx'))
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 3)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt)
  intro x hx
  have hx3 : 3 ≤ x := interior_subset hx
  have hx0 : 0 < x := by linarith
  have hl : 1 ≤ Real.log x :=
    (Real.le_log_iff_exp_le hx0).mpr (by linarith [Real.exp_one_lt_d9])
  have hh : t ≤ s * x^(t-s) := by
    rw [Real.rpow_def_of_pos hx0]
    have h1 := Real.add_one_le_exp (Real.log x * (t-s))
    have h2 : t-s+1 ≤ Real.exp (Real.log x * (t-s)) := by nlinarith
    nlinarith
  have h3 := mul_le_mul_of_nonneg_right hh (Real.rpow_pos_of_pos hx0 (-t-1)).le
  rw [mul_assoc,← Real.rpow_add hx0,show t-s+(-t-1) = -s-1 by ring] at h3
  linarith

lemma kernel_bound {s t x : ℝ} (hs : 1 < s) (ht : s ≤ t) (hx : 1 ≤ x) :
    x^(-s) - x^(-t) ≤ t-s := by
  have hx0 : 0 < x := by linarith
  have h : x^(-s) - x^(-t) = x^(-s)*(1 - x^(s-t)) := by
    rw [mul_sub,mul_one,← Real.rpow_add hx0,show -s+(s-t) = -t by ring]
  have h' : 1 - x^(s-t) ≤ (t-s)*x := by
    rw [Real.rpow_def_of_pos hx0]
    nlinarith [Real.add_one_le_exp (Real.log x * (s-t)),Real.log_le_sub_one_of_pos hx0]
  rw [h,Real.rpow_neg hx0.le,inv_mul_le_iff₀ (by positivity)]
  have hx' : x ≤ x^s := by simpa using Real.rpow_le_rpow_of_exponent_le hx hs.le
  exact h'.trans ((mul_comm ..).le.trans (mul_le_mul_of_nonneg_right hx' (by linarith)))

lemma character_tail {l : ℕ} [NeZero l] {χ : DirichletCharacter ℂ l} (hχ : χ ≠ 1)
    (a : ℕ) {f : ℕ → ℝ} (hf : Antitone f) (hn : ∀ i, 0 ≤ f i)
    (hs : Summable fun i : ℕ => (f i : ℂ) * χ (↑(i+a) : ZMod l)) :
    ‖∑' i : ℕ, (f i : ℂ) * χ (↑(i+a) : ZMod l)‖ ≤ f 0 * (l:ℝ) := by
  have h (n : ℕ) : ‖∑ i ∈ range n, χ (↑(i+a) : ZMod l)‖ ≤ (l:ℝ) := by
    simpa only [Nat.add_comm a] using character_sum hχ a n
  exact le_of_tendsto hs.hasSum.tendsto_sum_nat.norm
    (Eventually.of_forall (abel_norm h f hf hn))

end OMA.A277312
namespace OMA.A277312
open Finset Filter ArithmeticFunction

noncomputable def value {l : ℕ} (χ : DirichletCharacter ℂ l) (s : ℝ) :=
  LSeries (fun n : ℕ => χ n) (s:ℂ)

noncomputable def termR {l : ℕ} (χ : DirichletCharacter ℂ l) (s : ℝ) (n : ℕ) :=
  (((n:ℝ)^(-s) : ℝ):ℂ) * χ n

lemma termR_eq {l : ℕ} (χ : DirichletCharacter ℂ l) {s : ℝ} (hs : 1 < s) :
    termR χ s = LSeries.term (fun n : ℕ => χ n) (s:ℂ) := by
  funext n
  by_cases hn : n = 0
  · simp [hn,termR,Real.zero_rpow (by linarith : -s ≠ 0)]
  rw [termR,LSeries.term_of_ne_zero hn,Real.rpow_neg (Nat.cast_nonneg n),
    Complex.ofReal_inv,Complex.ofReal_cpow (Nat.cast_nonneg n),Complex.ofReal_natCast,
    mul_comm,div_eq_mul_inv]

lemma termR_sum {l : ℕ} (χ : DirichletCharacter ℂ l) {s : ℝ} (hs : 1 < s) :
    HasSum (termR χ s) (value χ s) := by
  rw [termR_eq χ hs]
  exact (χ.LSeriesSummable_of_one_lt_re (s:=(s:ℂ)) (by simpa using hs)).hasSum

lemma value_bound {l : ℕ} [NeZero l] {χ : DirichletCharacter ℂ l} (hχ : χ ≠ 1)
    {s : ℝ} (hs : 1 < s) : ‖value χ s‖ ≤ (l:ℝ) := by
  let f := fun i : ℕ => ((i+1:ℕ):ℝ)^(-s)
  have hf : Antitone f := by
    intro i j hij
    exact Real.rpow_le_rpow_of_nonpos (by positivity)
      (by exact_mod_cast Nat.succ_le_succ hij) (by linarith)
  have h := termR_sum χ hs
  have ht := h.summable.comp_injective Nat.succ_injective
  have hb := character_tail hχ 1 hf (fun _ => Real.rpow_nonneg (by positivity) _) ht
  have h0 : termR χ s 0 = 0 := by simp [termR,Real.zero_rpow (by linarith : -s ≠ 0)]
  rw [← h.tsum_eq,h.summable.tsum_eq_zero_add,h0,zero_add]
  simpa only [f,zero_add,Nat.cast_one,Real.one_rpow,one_mul,termR] using hb

lemma value_diff {l : ℕ} [NeZero l] {χ : DirichletCharacter ℂ l} (hχ : χ ≠ 1)
    {s t : ℝ} (hs : 1 < s) (ht : s ≤ t) :
    ‖value χ s - value χ t‖ ≤ 2*l*(t-s) := by
  have ht' := hs.trans_le ht
  let f (i : ℕ) := ((i+3:ℕ):ℝ)^(-s) - ((i+3:ℕ):ℝ)^(-t)
  let d (i : ℕ) := termR χ s i - termR χ t i
  have hf : Antitone f := by
    intro i j hij
    exact kernel_diff hs ht (by simp) (by simp) (by exact_mod_cast Nat.add_le_add_right hij 3)
  have hn (i : ℕ) : 0 ≤ f i := sub_nonneg.mpr
    (Real.rpow_le_rpow_of_exponent_le (by push_cast; linarith) (neg_le_neg ht))
  have he (i : ℕ) : d (i+3) = (f i:ℂ)*χ (↑(i+3:ℕ) : ZMod l) := by
    unfold d termR f
    rw [Complex.ofReal_sub,sub_mul]
  have h : HasSum d (value χ s - value χ t) := (termR_sum χ hs).sub (termR_sum χ ht')
  have htail : Summable (fun i : ℕ => d (i+3)) :=
    h.summable.comp_injective (fun _ _ h => Nat.add_right_cancel h)
  simp_rw [he] at htail
  have hb := character_tail hχ 3 hf hn htail
  have h0 : d 0 = 0 := by
    simp [d,termR,Real.zero_rpow (by linarith : -s ≠ 0),Real.zero_rpow (by linarith : -t ≠ 0)]
  have h1 : d 1 = 0 := by simp [d,termR]
  have h2 : ‖d 2‖ ≤ t-s := by
    unfold d termR
    rw [← sub_mul,← Complex.ofReal_sub,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg ht)))]
    exact (mul_le_of_le_one_right (sub_nonneg.mpr
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg ht)))
      (χ.norm_le_one _)).trans (kernel_bound hs ht (by norm_num))
  have h3 : f 0 ≤ t-s := kernel_bound hs ht (by norm_num)
  rw [← h.tsum_eq,← h.summable.sum_add_tsum_nat_add 3]
  simp only [sum_range_succ,sum_range_zero,h0,h1,zero_add,he]
  refine (norm_add_le ..).trans ((add_le_add h2 hb).trans ?_)
  have hl : (1:ℝ) ≤ l := by exact_mod_cast (NeZero.pos l)
  nlinarith

end OMA.A277312
namespace OMA.A277312
open Finset Filter ArithmeticFunction DirichletCharacter

noncomputable def cross {l k : ℕ} (χ : DirichletCharacter ℂ l) (ψ : DirichletCharacter ℂ k) :
    DirichletCharacter ℂ (l*k) :=
  χ.changeLevel (l.dvd_mul_right k) * ψ.changeLevel (k.dvd_mul_left l)

lemma cross_apply {l k : ℕ} (χ : DirichletCharacter ℂ l) (ψ : DirichletCharacter ℂ k)
    (n : ℕ) : cross χ ψ n = χ n * ψ n := by
  by_cases hu : n.Coprime (l*k)
  · have h1 := changeLevel_eq_cast_of_dvd χ (l.dvd_mul_right k) (ZMod.unitOfCoprime n hu)
    have h2 := changeLevel_eq_cast_of_dvd ψ (k.dvd_mul_left l) (ZMod.unitOfCoprime n hu)
    simp only [ZMod.coe_unitOfCoprime, dvd_mul_right, dvd_mul_left,ZMod.cast_natCast] at h1 h2
    rw [cross,MulChar.mul_apply,h1,h2]
  · rw [MulChar.map_nonunit (cross χ ψ) (mt (ZMod.isUnit_iff_coprime _ _).mp hu)]
    by_cases h : n.Coprime l
    · have h' : ¬n.Coprime k := fun hh => hu (h.mul_right hh)
      rw [MulChar.map_nonunit ψ (mt (ZMod.isUnit_iff_coprime _ _).mp h'),mul_zero]
    rw [MulChar.map_nonunit χ (mt (ZMod.isUnit_iff_coprime _ _).mp h),zero_mul]

lemma cross_positive {l k : ℕ} (χ : DirichletCharacter ℂ l) (ψ : DirichletCharacter ℂ k)
    (n : ℕ) :
    0 ≤ 1 + (χ n).re + (ψ n).re + ((cross χ ψ n).re + (cross χ (ψ⁻¹) n).re) / 2 := by
  have h1 : 0 ≤ 1 + (χ n).re := by
    linarith [neg_le_abs (χ n).re,Complex.abs_re_le_norm (χ n),χ.norm_le_one n]
  have h2 : 0 ≤ 1 + (ψ n).re := by
    linarith [neg_le_abs (ψ n).re,Complex.abs_re_le_norm (ψ n),ψ.norm_le_one n]
  have he : (ψ⁻¹) n = star (ψ n) := by rw [← MulChar.star_eq_inv]; rfl
  rw [cross_apply,cross_apply,he,Complex.star_def,Complex.mul_re,Complex.mul_re,
    Complex.conj_re,Complex.conj_im]
  nlinarith [mul_nonneg h1 h2]

end OMA.A277312
namespace OMA.A277312
open OMA.TotientPrimePairs Finset Filter ArithmeticFunction

lemma value_pos {l : ℕ} (χ : DirichletCharacter ℂ l) {s : ℝ} (hs : 1 < s) :
    0 < ‖value χ s‖ :=
  norm_pos_iff.mpr (χ.LSeries_ne_zero_of_one_lt_re (s:=(s:ℂ)) (by simpa using hs))

lemma value_trivial {l : ℕ} (χ : DirichletCharacter ℂ l) {s : ℝ} (hs : 1 < s) :
    ‖value χ s‖ ≤ 1 + 1/(s-1) := by
  have hh := Real.summable_nat_rpow.mpr (show -s < -1 by linarith)
  refine ((termR_sum χ hs).norm_le_of_bounded hh.hasSum ?_).trans ?_
  · intro i
    rw [termR,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    exact mul_le_of_le_one_right (by positivity) (χ.norm_le_one _)
  · simpa using tsum_nat_rpow_le (by linarith : -s < -1)

noncomputable def logcoeff (s : ℝ) (n : ℕ) :=
  Λ n / Real.log (n:ℝ) * (n:ℝ)^(-s)

lemma logcoeff_nn (s : ℝ) (n : ℕ) : 0 ≤ logcoeff s n :=
  mul_nonneg (div_nonneg vonMangoldt_nonneg (log_nat_nonneg n)) (by positivity)

lemma log_value {l : ℕ} (χ : DirichletCharacter ℂ l) {s : ℝ} (hs : 1 < s) :
    HasSum (fun n : ℕ => (χ n).re * logcoeff s n) (Real.log ‖value χ s‖) := by
  have hre : 1 < (s:ℂ).re := by simpa using hs
  let f := fun n : ℕ => χ n * (Λ n:ℂ) / (Real.log n:ℂ)
  have hsum : LSeriesSummable f (s:ℂ) := by
    apply LSeriesSummable_of_bounded_of_one_lt_re (m:=1) _ hre
    intro n hn
    by_cases hn1 : n = 1
    · simp [f,hn1]
    have hl := Real.log_pos (by exact_mod_cast (show 1 < n by omega) : (1:ℝ) < n)
    rw [show f n = _ from rfl,norm_div,norm_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_of_nonneg vonMangoldt_nonneg,Real.norm_of_nonneg hl.le,div_le_one hl]
    exact (mul_le_of_le_one_left vonMangoldt_nonneg (χ.norm_le_one _)).trans vonMangoldt_le_log
  rw [value,← DirichletCharacter.LSeries_eq_exp_LSeries χ hre,Complex.norm_exp,Real.log_exp]
  refine (Complex.hasSum_re hsum.hasSum).congr_fun ?_
  intro n
  by_cases hn : n = 0
  · simp [hn,logcoeff]
  rw [LSeries.term_of_ne_zero hn]
  have h : f n / (n:ℂ)^(s:ℂ) = χ n * (logcoeff s n:ℂ) := by
    unfold f logcoeff
    rw [Real.rpow_neg (Nat.cast_nonneg n),← Complex.ofReal_natCast (n:=n),
      ← Complex.ofReal_cpow (Nat.cast_nonneg n)]
    push_cast
    ring
  rw [h,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

lemma log_positive_pair {l k : ℕ} (χ : DirichletCharacter ℂ l) (ψ : DirichletCharacter ℂ k)
    {s : ℝ} (hs : 1 < s) :
    0 ≤ Real.log ‖value (1 : DirichletCharacter ℂ 1) s‖ + Real.log ‖value χ s‖ +
      Real.log ‖value ψ s‖ +
      (Real.log ‖value (cross χ ψ) s‖ + Real.log ‖value (cross χ (ψ⁻¹)) s‖)/2 := by
  have h := (((log_value (1 : DirichletCharacter ℂ 1) hs).add (log_value χ hs)).add
    (log_value ψ hs)).add (((log_value (cross χ ψ) hs).add
      (log_value (cross χ (ψ⁻¹)) hs)).div_const 2)
  apply HasSum.nonneg _ h
  intro n
  rw [MulChar.one_apply (isUnit_of_subsingleton _),Complex.one_re]
  linarith only [mul_nonneg (cross_positive χ ψ n) (logcoeff_nn s n)]

end OMA.A277312
namespace OMA.A277312
open Finset Filter ArithmeticFunction

noncomputable def testPoint (Q : ℝ) := 1 + 1/Q^16

lemma test_gt {Q : ℝ} (hq : 2 ≤ Q) : 1 < testPoint Q := by
  have : 0 < Q := by linarith
  unfold testPoint
  exact lt_add_of_pos_right _ (by positivity)

end OMA.A277312
namespace OMA.A277312
open OMA.TotientPrimePairs Finset Filter Real ArithmeticFunction

lemma coprime_witness {p k : ℕ} (hp : Nat.Prime p) (hp2 : 2 < p)
    (hk : k < p^2) (he : k - carmichael k = p) : k.Coprime (carmichael k) := by
  obtain ⟨hlt,ho,hs,hn⟩ := witness_shape hp (by omega) hk he
  apply Nat.coprime_of_dvd
  intro q hq hqk hd
  have hqp := witness_factor_lt hp hp2 hk he (Nat.mem_primeFactors.mpr ⟨hq,hqk,hs.ne_zero⟩)
  have hq' : q ∣ p := he ▸ Nat.dvd_sub hqk hd
  exact hqp.ne ((Nat.prime_dvd_prime_iff_eq hq hp).mp hq')

end OMA.A277312
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

def gapPrime (k : ℕ) := k - carmichael k

end OMA.A277312
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

lemma advance {W : Finset ℕ} {n T r : ℕ} {F : ℕ → Finset ℕ} (hs : InRange W n T r F)
    (hu : Setup n T) {w : ℕ → ℕ} (hw : Protected w W T) (hr : n ≤ r) (ht : r+1 ≤ T) :
    ∃ G, InRange W n T (r+1) G ∧
      (∑ i ∈ range (T^2), mass (F i)) + (range (T^2)).card * gain W (r+1) ≤
        ∑ i ∈ range (T^2), mass (G i) := by
  have hn := hu.large
  have hok := hu.ok (r+1) (by omega)
  obtain ⟨hf,ha⟩ := hs.prepare hu hw hr ht
  let I := range (T^2)
  let B := fun i => choicesAt w (sliceAt W (r+1)) (F i)
  obtain ⟨D,hD⟩ := thin_family (by omega : 2 ≤ T) (Nat.succ_pos r) ht
    (B:=B) (a:=fun i => share (r+1) (F i)) (fun i hi => ⟨share_nonneg _ _,ha i hi⟩)
    (fun i _ p hp => hw.big p (mem_filter.mp (mem_filter.mp hp).1).1)
  have hd (i : ℕ) (hi : i ∈ I) (j : ℕ) (hj : j ∈ I) : Disjoint (F i) (D j) := by
    apply disjoint_left.mpr
    intro p hp hpd
    have := (hs.1 i hi).2.2 p hp
    have := (mem_filter.mp (mem_filter.mp (hD.sub j hj hpd)).1).2
    omega
  refine ⟨fun i => F i ∪ D i,⟨fun i hi => hw.extend (by omega) (hs.1 i hi) (hD.sub i hi),?_⟩,?_⟩
  · intro i hi j hj hne
    have hpair := pair_control hw hok hf hD hi hj hne (ha i hi) (ha j hj)
      (hs.cap hu hi hj hne)
    have hsub : (F i ∪ D i) ∩ (F j ∪ D j) ⊆ (F i ∩ F j) ∪ (D i ∩ D j) := by
      intro p hp
      obtain ⟨ha,hb⟩ := mem_inter.mp hp
      rcases mem_union.mp ha with h1|h1 <;> rcases mem_union.mp hb with h2|h2
      · exact mem_union_left _ (mem_inter.mpr ⟨h1,h2⟩)
      · exact (disjoint_left.mp (hd i hi j hj) h1 h2).elim
      · exact (disjoint_left.mp (hd j hj i hi) h2 h1).elim
      · exact mem_union_right _ (mem_inter.mpr ⟨h1,h2⟩)
    exact (mass_mono hsub).trans ((mass_union_le ..).trans
      ((add_le_add (hs.2 i hi j hj hne) hpair).trans (charge_step (by omega) n)))
  · refine (add_le_add le_rfl (thinned_weight hok (by omega) hw hf
      (fun i hi => (hs.1 i hi).2.1) hD)).trans ?_
    rw [← sum_add_distrib]
    exact le_of_eq (sum_congr rfl fun i hi => (sum_union (hd i hi i hi)).symm)

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

noncomputable def logShare (l : ℕ) := Real.log l / ((l-1:ℕ):ℝ)

lemma logShare_sum {Q : ℕ} (hQ : 0 < Q) :
    Real.log Q - 1 ≤ ∑ l ∈ Nat.primesLE Q, logShare l := by
  have h1 := Stirling.le_log_factorial_stirling hQ.ne'
  have h2 : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.pi_gt_three])
  have h3 := log_nat_nonneg Q
  rw [OMA.TotientPrimePairs.factorial_factorization_log] at h1
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hQ : 0 < (Q:ℝ))
  rw [mul_sum]
  refine le_trans (b:=∑ l ∈ Nat.primesLE Q,
    (Q.factorial.factorization l : ℝ) * Real.log l) (by linarith) ?_
  apply sum_le_sum
  intro l hl
  have hp := (Nat.mem_primesLE.mp hl).2
  have hl0 : 0 < l-1 := by have := hp.two_le; omega
  have hm : (Q.factorial.factorization l : ℝ) * (↑(l-1:ℕ):ℝ) ≤ Q := by
    exact_mod_cast (Nat.le_div_iff_mul_le hl0).mp (Nat.factorization_factorial_le_div_pred hp Q)
  unfold logShare
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hm (log_nat_nonneg l)]

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma sound_level : ∀ᶠ R : ℕ in atTop, (R:ℝ)^16 ≤ Real.log (sizeR R) := by
  filter_upwards [eventually_ge_atTop 2,log_error (c:=1) one_pos 1,
    log_size_top.eventually (eventually_gt_atTop 0)] with R hr he hx
  refine (Real.log_le_log_iff (by positivity) hx).mp ?_
  rw [Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [he,loglog_range R,Nat.cast_nonneg (α:=ℝ) R]

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

open OMA.TotientPrimePairs Nat
open scoped ArithmeticFunction.omega

lemma one_product {E V : ℕ} (hE : 0 < E) :
    Real.log V / ratio E ≤ ∏ p ∈ goodPrimes E V, (primeEulerFactor p)⁻¹ := by
  have hsmall : ∏ p ∈ (Nat.primesLE V).filter (fun p => p ∣ E), (primeEulerFactor p)⁻¹
      ≤ ratio E := by
    apply prod_le_prod_of_subset_of_one_le
    · intro p hp
      obtain ⟨h,hd⟩ := mem_filter.mp hp
      exact Nat.mem_primeFactors.mpr ⟨(Nat.mem_primesLE.mp h).2,hd,hE.ne'⟩
    · intro p hp; exact (inv_pos.mpr (primeEulerFactor_bounds (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2).1).le
    · intro p hp _
      obtain ⟨h1,h2⟩ := primeEulerFactor_bounds (prime_of_mem_primeFactors hp)
      exact one_le_inv₀ h1 |>.mpr h2
  have hlog : Real.log V / ratio E ≤ ∏ p ∈ goodPrimes E V, (primeEulerFactor p)⁻¹ := by
    have ha := primeEulerProduct_ge V
    rw [div_le_iff₀ (ratio_pos E), mul_comm]
    apply ha.trans
    rw [← prod_filter_mul_prod_filter_not _ (fun p => p ∣ E)]
    exact mul_le_mul_of_nonneg_right hsmall (prod_nonneg fun _ hp =>
      (inv_pos.mpr (primeEulerFactor_bounds (good_mem hp).1).1).le)
  exact hlog

-- The interval sieve and its remainder estimate are adapted from
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c660daf760d1c8aed5f8ff31efbf604df996df5e/proofs/oeis-a301587.R1.H2.lean#L1669-L1767
lemma sieve_one {g V N : ℕ} (hV : 2 ≤ V) (hg : 0 < g) :
    (((range N).filter (fun n => (modulus g V).Coprime
      (linearPair g 0 1 1 n))).card : ℝ) ≤
      2 * N * ratio g / Real.log (V : ℝ) + (V : ℝ)^640 := by
  let F := linearPair g 0 1 1
  let K := fun _ : ℕ => 1
  let E := g
  let P := modulus E V
  let Z := (V : ℝ)^128
  have hP := modulus_sqfree E V
  have hZ : 1 ≤ Z := one_le_pow₀ (by exact_mod_cast (show 1 ≤ V by omega))
  have hmem (p : ℕ) (hp : p.Prime) (hd : p ∣ P) : p ∈ goodPrimes E V :=
    (good_factors E V) ▸ (Nat.mem_primeFactors.mpr ⟨hp,hd,hP.ne_zero⟩)
  have hK (p : ℕ) (hp : p.Prime) (hpdvd : p ∣ P) : 0 < K p ∧ K p < p := by
    have := hp.two_le
    unfold K; omega
  have hroots (p : ℕ) (hp : p.Prime) (hd : p ∣ P) : (residues F p).card = K p := by
    obtain ⟨r,hr,hr'⟩ := linear_root_nat (c:=1) hp (good_mem (hmem p hp hd)).2.2
    have heq : residues F p = {r} := by
      ext t
      simp only [F,residues,mem_filter,mem_range,linearPair,zero_mul,zero_add,mul_one,mem_singleton]
      by_cases ht : t < p
      · simpa only [ht,true_and] using hr' t ht
      · simp [ht,show t ≠ r by omega]
    simp [heq,K]
  let s := intervalSieve F K N P Z hP hZ hK
  have hbound := SelbergSieve.selberg_bound_simple s
  have hprime : P.primeFactors ⊆ Nat.primesLE V := by
    rw [show P.primeFactors = goodPrimes E V from good_factors E V]
    exact filter_subset _ _
  have hnu (p : ℕ) (hp : p ∈ P.primeFactors) : s.nu p = 1/(p:ℝ) := by
    change residueDensity K p = _
    rw [residueDensity_prime (Nat.prime_of_mem_primeFactors hp)]
    norm_num [K]
  have hprod := selberg_product_lower s hV rfl hprime (by
    intro p hp
    rw [hnu p hp]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity))
  have hprod' : Real.log V / ratio E / 2 ≤ s.selbergBoundingSum := by
    refine le_trans (div_le_div_of_nonneg_right (one_product hg) (by norm_num)) ?_
    rw [← good_factors]
    refine le_trans (le_of_eq ?_) hprod
    congr 1
    exact prod_congr rfl fun p hp => by rw [hnu p hp,primeEulerFactor,one_div]
  have hlog : 0 < Real.log (V:ℝ) := Real.log_pos (by exact_mod_cast hV)
  have hr := ratio_pos E
  have hmain : s.totalMass / s.selbergBoundingSum ≤
      2 * N * ratio E / Real.log (V:ℝ) := by
    refine (div_le_div_of_nonneg_left (by change (0:ℝ) ≤ N; positivity)
      (by positivity) hprod').trans ?_
    change (N:ℝ) / _ ≤ _
    field_simp
    exact le_rfl
  have herror :
      (∑ d ∈ P.divisors, if (d:ℝ) ≤ Z then (3:ℝ)^ω d * |s.rem d| else 0) ≤ (V:ℝ)^640 := by
    rw [← Finset.sum_filter]
    let D := P.divisors.filter (fun d : ℕ => (d:ℝ) ≤ Z)
    have hrem (d : ℕ) (hd : d ∈ D) : |s.rem d| ≤ Z := by
      obtain ⟨hdiv,hle⟩ := Finset.mem_filter.mp hd
      have hdP := Nat.dvd_of_mem_divisors hdiv
      have hdsq := hP.squarefree_of_dvd hdP
      let R := residues F d
      have hR : R ⊆ range d := Finset.filter_subset _ _
      have hclasses (n : ℕ) : d ∣ F n ↔ n%d ∈ R := by
        have hdpos : 0 < d := Nat.pos_of_ne_zero hdsq.ne_zero
        change d ∣ F n ↔ n%d ∈ (range d).filter (fun x => d ∣ F x)
        simp only [Finset.mem_filter,Finset.mem_range,Nat.mod_lt _ hdpos,true_and]
        exact linearPair_periodic g 0 1 1 d n (n%d) (by simp [Nat.ModEq])
      have hRcard : R.card = ∏ p ∈ d.primeFactors, K p := by
        rw [residues_card_crt F (linearPair_periodic g 0 1 1) hdsq]
        exact Finset.prod_congr rfl fun p hp =>
          hroots p (Nat.prime_of_mem_primeFactors hp) ((Nat.dvd_of_mem_primeFactors hp).trans hdP)
      exact (intervalSieve_abs_rem_le F K N P Z hP hZ hK hdP R hR hclasses hRcard).trans
        ((by exact_mod_cast (Finset.card_le_card hR).trans_eq (Finset.card_range d) :
          (R.card : ℝ) ≤ d).trans hle)
    calc
      _ ≤ ∑ d ∈ D, (3:ℝ)^ω d * Z := by
        apply Finset.sum_le_sum
        intro d hd
        exact mul_le_mul_of_nonneg_left (hrem d hd) (by positivity)
      _ ≤ Z * (Z * (1+Real.log Z)^3) := by
        rw [← Finset.sum_mul,mul_comm Z]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        dsimp [D]
        rw [Finset.sum_filter]
        exact Aux.sum_pow_cardDistinctFactors_le_self_mul_log_pow (h := 3) Z hZ hP
      _ ≤ Z * (Z * Z^3) := by
        have h1 : 0 ≤ 1+Real.log Z := by linarith [Real.log_nonneg hZ]
        have h2 : 1+Real.log Z ≤ Z := by linarith [Real.log_le_sub_one_of_pos (show 0 < Z by positivity)]
        gcongr
      _ = _ := by dsimp [Z]; ring
  rw [intervalSieve_siftedSum F K N P Z hP hZ hK] at hbound
  exact hbound.trans (add_le_add hmain herror)

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

def bandBase : ℕ := 2^1000

lemma base_ge : 2 ≤ bandBase := Nat.le_self_pow (by decide : 1000 ≠ 0) 2

lemma ratio_ge {d : ℕ} (hd : 0 < d) : 1 ≤ ratio d := by
  have ht := Nat.totient_pos.mpr hd
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr ht : 0 < (d.totient:ℝ))
  rw [one_mul,ratio_totient hd]
  exact Nat.cast_le.mpr (Nat.totient_le _)

lemma band_err (i : ℕ) :
    (i+1:ℝ)*(((2^i:ℕ):ℝ)^640) ≤ ((bandBase^(i+1):ℕ):ℝ) := by
  have h1 : (i+1) * (2^i)^640 ≤ bandBase^(i+1) := by
    refine (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n:=i))).trans ?_
    rw [← pow_succ',bandBase,← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact_mod_cast h1

open OMA.TotientPrimePairs in
set_option maxRecDepth 5000 in
lemma band_card {d i : ℕ} (hd : 0 < d) {S : Finset ℕ}
    (h : ∀ j ∈ S, bandBase^i ≤ j ∧ j < bandBase^(i+1) ∧ (d*j+1).Prime) :
    (i+1:ℝ)*S.card ≤ 10 * ((bandBase^(i+1):ℕ):ℝ) * ratio d := by
  have hrat := ratio_ge hd
  have h0 := ratio_pos d
  by_cases hi : i = 0
  · subst i
    have hc := card_le_card (show S ⊆ range (bandBase^(0+1)) from
      fun j hj => mem_range.mpr (h j hj).2.1)
    rw [card_range] at hc
    push_cast
    have he : (S.card:ℝ) ≤ bandBase := by exact_mod_cast (by simpa using hc : S.card ≤ bandBase)
    linarith only [he,mul_le_mul_of_nonneg_left hrat (Nat.cast_nonneg (α:=ℝ) bandBase),Nat.cast_nonneg (α:=ℝ) bandBase]
  let N := bandBase^(i+1)
  let V := 2^i
  have hv : 2 ≤ V := Nat.le_self_pow hi _
  have hv' : 0 < Real.log V := Real.log_pos (by exact_mod_cast hv)
  have hsub : S ⊆ (range N).filter (fun n => (modulus d V).Coprime (linearPair d 0 1 1 n)) := by
    intro j hj
    obtain ⟨h1,h2,h3⟩ := h j hj
    refine mem_filter.mpr ⟨mem_range.mpr h2,?_⟩
    simp only [linearPair,zero_mul,zero_add,mul_one]
    exact coprime_big h3 (Nat.lt_succ_of_le (((Nat.pow_le_pow_left base_ge i).trans h1).trans
      (Nat.le_mul_of_pos_left j hd)))
  have hc := (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hsub)).trans (sieve_one hv hd)
  have hl : (i+1:ℝ) ≤ 4 * Real.log V := by
    rw [show V = 2^i by rfl,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
    nlinarith [Real.log_two_gt_d9,show (1:ℝ) ≤ i by exact_mod_cast (show 1 ≤ i by omega)]
  have hh := mul_le_mul_of_nonneg_right hl (by positivity :
    0 ≤ 2 * (N:ℝ) * ratio d / Real.log V)
  rw [mul_assoc 4, mul_div_cancel₀ _ hv'.ne'] at hh
  have he : (i+1:ℝ) * (V:ℝ)^640 ≤ N := band_err i
  change _ ≤ 10 * (N:ℝ) * ratio d
  linarith only [he,hh,mul_le_mul_of_nonneg_left hc (show (0:ℝ) ≤ i+1 by positivity),
    mul_le_mul_of_nonneg_left hrat (Nat.cast_nonneg (α:=ℝ) N),Nat.cast_nonneg (α:=ℝ) N]
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

noncomputable def bandIndex (d q : ℕ) := Nat.log bandBase ((q-1)/d) + 1

set_option maxRecDepth 5000 in
lemma band_sum {d i : ℕ} (hd : 0 < d) {S : Finset ℕ}
    (h : ∀ q ∈ S, q.Prime ∧ d ∣ q-1 ∧ bandIndex d q = i+1) :
    mass S ≤ 10 * bandBase / d.totient * ((i+1:ℕ):ℝ)⁻¹ := by
  let j := fun q : ℕ => (q-1)/d
  have hj (q : ℕ) (hq : q ∈ S) : d*j q+1 = q := by
    obtain ⟨hp,hq,_⟩ := h q hq
    unfold j
    rw [Nat.mul_div_cancel' hq,Nat.sub_add_cancel hp.one_lt.le]
  have hb := base_ge
  have hl (q : ℕ) (hq : q ∈ S) :
      bandBase^i ≤ j q ∧ j q < bandBase^(i+1) := by
    have he := hj q hq
    have hp := (h q hq).1.one_lt
    have hx : j q ≠ 0 := by intro h0; rw [h0,mul_zero] at he; omega
    have hi : Nat.log bandBase (j q) = i := Nat.succ.inj (h q hq).2.2
    rw [← hi]
    exact ⟨Nat.pow_log_le_self _ hx,Nat.lt_pow_succ_log_self hb _⟩
  have hi : Set.InjOn j (S : Set ℕ) := by
    intro x hx y hy he
    rw [← hj x hx,← hj y hy,he]
  have hc := band_card (d:=d) (i:=i) hd (S:=S.image j) (by
    intro n hn
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hn
    exact ⟨(hl q hq).1,(hl q hq).2,(hj q hq).symm ▸ (h q hq).1⟩)
  rw [card_image_of_injOn hi,Nat.cast_pow,pow_succ] at hc
  have ht := Nat.totient_pos.mpr hd
  have hf : (0:ℝ) < bandBase := Nat.cast_pos.mpr (by omega)
  have hm : mass S ≤ ∑ _q ∈ S, 1 / (d * (bandBase:ℝ)^i) := by
    refine sum_le_sum fun q hq => one_div_le_one_div_of_le (by positivity) ?_
    exact_mod_cast (Nat.mul_le_mul_left d (hl q hq).1).trans
      ((Nat.le_succ _).trans_eq (hj q hq))
  refine hm.trans ?_
  rw [sum_const,nsmul_eq_mul,Nat.cast_add_one]
  field_simp
  have hh := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℝ) d.totient)
  rw [mul_assoc _ (ratio d),ratio_totient hd] at hh
  linarith only [hh]

def apPrimes (X d : ℕ) := (Nat.primesLE X).filter (fun q => d ∣ q-1)

set_option maxRecDepth 5000 in
lemma ap_bound {X d : ℕ} (hd : 0 < d) :
    mass (apPrimes X d) ≤ 10 * bandBase / d.totient *
      (1 + Real.log ((Nat.log bandBase X+1:ℕ):ℝ)) := by
  let S := apPrimes X d
  let I := Icc 1 (Nat.log bandBase X+1)
  have hm (q : ℕ) (hq : q ∈ S) : bandIndex d q ∈ I := by
    have hx := (Nat.mem_primesLE.mp (mem_filter.mp hq).1).1
    exact mem_Icc.mpr ⟨Nat.succ_pos _,Nat.succ_le_succ (Nat.log_mono_right
      ((Nat.div_le_self ..).trans ((Nat.sub_le ..).trans hx)))⟩
  have hh := sum_fiberwise_of_maps_to (g:=bandIndex d) hm (fun q => 1/(q:ℝ))
  unfold mass
  rw [← hh]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (inv_interval (Nat.log bandBase X+1)) (by positivity))
  rw [mul_sum]
  refine sum_le_sum (s:=I) ?_
  rintro (_|i) hi
  · have := (mem_Icc.mp hi).1; omega
  · apply band_sum hd
    intro q hq
    obtain ⟨h,hq⟩ := mem_filter.mp hq
    obtain ⟨hm,hd⟩ := mem_filter.mp h
    exact ⟨(Nat.mem_primesLE.mp hm).2,hd,hq⟩
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

def ProgressionBound (X D : ℕ) (A : ℝ) (w : ℕ → ℝ) :=
  ∀ d : ℕ, 0 < d → d.Coprime D → ∑ q ∈ apPrimes X d, w q ≤ A / (d.totient:ℝ)

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma count_bands {B X R : ℕ} (hu : Real.log (Real.log X) ≤ 5*R)
    (hx : 1 ≤ Real.log X) (hr : 1 ≤ R) (hb : (2:ℝ) ≤ B) :
    1 + Real.log ((Nat.log B X+1:ℕ):ℝ) ≤ 10*R := by
  have hx0 : X ≠ 0 := by intro he; norm_num [he] at hx
  have hx1 : 0 < Real.log (X) := by linarith
  have hb0 : (0:ℝ) < B := by linarith
  have hn : (B:ℝ)^(Nat.log B (X)) ≤ (X:ℝ) :=
    by exact_mod_cast Nat.pow_log_le_self B hx0
  have hl := Real.log_le_log (by positivity) hn
  rw [Real.log_pow] at hl
  have hc : ((Nat.log B (X)+1:ℕ):ℝ) ≤ 4*Real.log (X) := by
    rw [Nat.cast_add_one]
    nlinarith [Real.log_le_log (by norm_num) hb,Real.log_two_gt_d9,
      Nat.cast_nonneg (α:=ℝ) (Nat.log B (X))]
  have he := Real.log_le_log (by positivity) hc
  rw [Real.log_mul (by norm_num) hx1.ne'] at he
  have hr' : (1:ℝ) ≤ R := by exact_mod_cast hr
  linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)]

set_option maxRecDepth 5000 in
lemma ap_initial :
    ∀ᶠ R : ℕ in atTop, ProgressionBound (sizeR R) 1
      (100 * (bandBase:ℝ) * R) (fun q => 1 / (q:ℝ)) := by
  filter_upwards [loglog_upper,log_size_top.eventually (eventually_ge_atTop 1),
    eventually_ge_atTop 1] with R hu hx hr d hd _
  change 1 ≤ Real.log (sizeR R) at hx
  have hle := count_bands hu hx hr (B:=bandBase) (by exact_mod_cast base_ge)
  refine (ap_bound (X:=sizeR R) hd).trans ?_
  exact (mul_le_mul_of_nonneg_left hle (by positivity :
    (0:ℝ) ≤ 10 * (bandBase:ℝ) / d.totient)).trans_eq (by ring)

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

open OMA.TotientPrimePairs

lemma theta_prime_sum (Q : ℕ) :
    ∑ l ∈ Nat.primesLE Q, Real.log l ≤ 3 * Q := by
  have he : Nat.primesLE Q = (Ioc 0 Q).filter Nat.Prime := by
    ext l
    rw [Nat.mem_primesLE,mem_filter,mem_Ioc]
    exact ⟨fun h => ⟨⟨h.2.pos,h.1⟩,h.2⟩,fun h => ⟨h.1.2,h.2⟩⟩
  have h := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg Q)
  rw [Chebyshev.theta,Nat.floor_natCast,← he] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<4 by norm_num)]) (by positivity))

lemma prime_log_upper {Q : ℕ} (hQ : 0 < Q) :
    (∑ p ∈ Nat.primesLE Q, Real.log p / p) ≤ Real.log Q + 3 := by
  have hf : Real.log (Q.factorial : ℝ) ≤ Q * Real.log Q := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow Q)
  rw [factorial_factorization_log] at hf
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hQ : (0:ℝ) < Q)
  rw [mul_sum]
  refine le_trans (b:=∑ p ∈ Nat.primesLE Q,
    ((Q.factorial.factorization p : ℝ) * Real.log p + Real.log p)) ?_ ?_
  · apply sum_le_sum
    intro p hp
    have hpr := (Nat.mem_primesLE.mp hp).2
    have h0 := hpr.pos
    have h : (Q:ℝ) / p ≤ (Q.factorial.factorization p : ℝ)+1 := by
      rw [div_le_iff₀ (by positivity)]
      have hd := (Nat.div_lt_iff_lt_mul h0).mp (Nat.lt_succ_self (Q / p))
      exact_mod_cast hd.le.trans
        (Nat.mul_le_mul_right p (Nat.succ_le_succ (factorial_factorization_ge_div Q p hpr)))
    rw [← add_one_mul,← mul_div_assoc,← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right h (log_nat_nonneg _)
  · rw [sum_add_distrib]; linarith [theta_prime_sum Q]

lemma share_error {l : ℕ} (hl : l.Prime) :
    logShare l ≤ Real.log l / l + 1 / (l:ℝ) := by
  have h2 : (2:ℝ) ≤ l := by exact_mod_cast hl.two_le
  have h0 : 0 < (l:ℝ) := by linarith
  have h1 : 0 < (l:ℝ)-1 := by linarith
  rw [logShare,Nat.cast_sub hl.one_lt.le,Nat.cast_one,← add_div]
  field_simp
  linarith [Real.log_le_sub_one_of_pos h0]

lemma logShare_upper {Q : ℕ} (hQ : 2 ≤ Q) :
    ∑ l ∈ Nat.primesLE Q, logShare l ≤ Real.log Q + Real.log (1+Real.log Q) + 9 := by
  refine (sum_le_sum (s:=Nat.primesLE Q) fun l hl => share_error (Nat.mem_primesLE.mp hl).2).trans ?_
  rw [sum_add_distrib]
  linarith only [prime_log_upper (show 0 < Q by omega),prime_mass_upper hQ]

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma logShare_nn (l : ℕ) : 0 ≤ logShare l :=
  div_nonneg (log_nat_nonneg l) (by positivity)

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

def smoothPart (M : ℕ) (S : Finset ℕ) :=
  (Icc 1 M).filter fun d => d.primeFactors ⊆ S

lemma smoothPart_spec {d M : ℕ} {S : Finset ℕ} :
    d ∈ smoothPart M S ↔ (1 ≤ d ∧ d ≤ M) ∧ d.primeFactors ⊆ S := by
  simp only [smoothPart,mem_filter,mem_Icc]

lemma smoothPart_one {M : ℕ} (hm : 1 ≤ M) : smoothPart M ∅ = {1} := by
  ext d
  rw [smoothPart_spec,mem_singleton]
  constructor
  · rintro ⟨⟨h,_⟩,hs⟩
    by_contra hn
    obtain ⟨q,hq⟩ := Nat.nonempty_primeFactors.mpr (show 1 < d by omega)
    exact notMem_empty _ (hs hq)
  rintro rfl
  simp [hm]

lemma smoothPart_split {M r : ℕ} {S : Finset ℕ} (hr : r.Prime) (hs : r ∉ S) :
    smoothPart M (insert r S) = smoothPart M S ∪
      (((smoothPart M (insert r S)).filter (fun d => r*d ≤ M)).image (r*·)) ∧
      Disjoint (smoothPart M S)
        (((smoothPart M (insert r S)).filter (fun d => r*d ≤ M)).image (r*·)) := by
  have aux (d : ℕ) (hd : 0 < d) :
      (r*d).primeFactors = insert r d.primeFactors := by
    rw [Nat.primeFactors_mul hr.ne_zero hd.ne',hr.primeFactors,singleton_union]
  constructor
  · ext d
    rw [mem_union]
    constructor
    · intro hd
      obtain ⟨⟨hd0,hdm⟩,h⟩ := smoothPart_spec.mp hd
      by_cases hv : r ∣ d
      · obtain ⟨a,rfl⟩ := hv
        have ha := Nat.pos_of_dvd_of_pos (dvd_mul_left a r) hd0
        rw [aux a ha] at h
        refine Or.inr (mem_image.mpr ⟨a,mem_filter.mpr ⟨smoothPart_spec.mpr ⟨⟨ha,
          (Nat.le_mul_of_pos_left _ hr.pos).trans hdm⟩,?_⟩,hdm⟩,rfl⟩)
        exact fun q hq => h (mem_insert_of_mem hq)
      · refine Or.inl (smoothPart_spec.mpr ⟨⟨hd0,hdm⟩,fun q hq =>
          (mem_insert.mp (h hq)).resolve_left ?_⟩)
        rintro rfl
        exact hv (Nat.dvd_of_mem_primeFactors hq)
    · rintro (h|h)
      · obtain ⟨h,ha⟩ := smoothPart_spec.mp h
        exact smoothPart_spec.mpr ⟨h,ha.trans (subset_insert ..)⟩
      obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      obtain ⟨ha,hm⟩ := mem_filter.mp ha
      obtain ⟨⟨ha0,_⟩,ht⟩ := smoothPart_spec.mp ha
      refine smoothPart_spec.mpr ⟨⟨Nat.mul_pos hr.pos ha0,hm⟩,?_⟩
      rw [aux a ha0]
      exact insert_subset (mem_insert_self ..) ht
  · rw [disjoint_left]
    intro d hd h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    obtain ⟨_,hsub⟩ := smoothPart_spec.mp hd
    rw [aux a (smoothPart_spec.mp (mem_filter.mp ha).1).1.1] at hsub
    exact hs (hsub (mem_insert_self ..))
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

open OMA.TotientPrimePairs
noncomputable def smoothMass (M : ℕ) (S : Finset ℕ) :=
  ∑ d ∈ smoothPart M S, (d:ℝ)⁻¹
noncomputable def smoothMargin (M : ℕ) (S : Finset ℕ) :=
  ∑ d ∈ smoothPart M S, (Real.log M - Real.log d) * (d:ℝ)⁻¹
noncomputable def smoothRatio (S : Finset ℕ) :=
  ∏ p ∈ S, (primeEulerFactor p)⁻¹

lemma smooth_split_sum (f : ℕ → ℝ) (M : ℕ) {r : ℕ} {S : Finset ℕ}
    (hr : r.Prime) (hs : r ∉ S) :
    ∑ d ∈ smoothPart M (insert r S), f d = (∑ d ∈ smoothPart M S, f d) +
      ∑ d ∈ (smoothPart M (insert r S)).filter (fun d => r*d ≤ M), f (r*d) := by
  obtain ⟨he,hd⟩ := smoothPart_split (M:=M) hr hs
  exact (congrArg (fun s => ∑ d ∈ s, f d) he).trans
    ((sum_union hd).trans (congrArg ((∑ d ∈ smoothPart M S, f d) + ·)
      (sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hr.pos h))))

lemma mass_step (M : ℕ) {r : ℕ} {S : Finset ℕ} (hr : r.Prime) (hs : r ∉ S) :
    primeEulerFactor r * smoothMass M (insert r S) ≤ smoothMass M S := by
  have h1 := smooth_split_sum (fun d => (d:ℝ)⁻¹) M hr hs
  simp only [Nat.cast_mul,mul_inv,← mul_sum] at h1
  have h2 : ∑ d ∈ (smoothPart M (insert r S)).filter (fun d => r*d ≤ M), (d:ℝ)⁻¹ ≤
      smoothMass M (insert r S) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
  unfold primeEulerFactor smoothMass at *
  linarith only [h1,mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ (r:ℝ)⁻¹ by positivity)]

lemma margin_step {M r : ℕ} {S : Finset ℕ} (hm : 0 < M) (hr : r.Prime) (hs : r ∉ S) :
    smoothMargin M S - (r:ℝ)⁻¹*Real.log r*smoothMass M (insert r S) ≤
      primeEulerFactor r * smoothMargin M (insert r S) := by
  let f := fun d : ℕ => (Real.log M-Real.log d)*(d:ℝ)⁻¹
  let T := smoothPart M (insert r S)
  have h1 := smooth_split_sum f M hr hs
  have h2 : ∑ d ∈ T, f (r*d) ≤ ∑ d ∈ T.filter (fun d => r*d ≤ M), f (r*d) := by
    rw [← neg_le_neg_iff,← sum_neg_distrib,← sum_neg_distrib]
    refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_
    intro d hd hn
    have hlt : M < r*d := lt_of_not_ge fun h => hn (mem_filter.mpr ⟨hd,h⟩)
    apply neg_nonneg.mpr
    exact mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (Real.log_le_log (by positivity) (Nat.cast_le.mpr hlt.le))) (by positivity)
  have h3 : ∑ d ∈ T, f (r*d) = (r:ℝ)⁻¹*smoothMargin M (insert r S) -
      (r:ℝ)⁻¹*Real.log r*smoothMass M (insert r S) := by
    unfold smoothMargin smoothMass
    rw [mul_sum,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro d hd
    have := (smoothPart_spec.mp hd).1.1
    have := hr.pos
    unfold f
    rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity),mul_inv]
    ring
  unfold primeEulerFactor smoothMargin smoothMass T f at *
  linarith only [h1,h2,h3]
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

open OMA.TotientPrimePairs
lemma smoothRatio_step {r : ℕ} {S : Finset ℕ} (hr : r.Prime) (hs : r ∉ S) :
    primeEulerFactor r * smoothRatio (insert r S) = smoothRatio S ∧
    (r:ℝ)⁻¹*Real.log r*smoothRatio (insert r S) = smoothRatio S * logShare r := by
  have h0 := (primeEulerFactor_bounds hr).1
  have h1 := hr.one_lt
  have he : (r:ℝ) * primeEulerFactor r = ↑(r-1:ℕ) := by
    rw [primeEulerFactor,mul_sub,mul_one,mul_inv_cancel₀ (by positivity),
      Nat.cast_sub h1.le,Nat.cast_one]
  unfold smoothRatio
  rw [prod_insert hs]
  constructor
  · rw [← mul_assoc,mul_inv_cancel₀ h0.ne',one_mul]
  · rw [logShare,← he,div_eq_mul_inv,mul_inv]
    ring

lemma smooth_bounds {M : ℕ} (hm : 0 < M) (S : Finset ℕ) (hp : ∀ r ∈ S, Nat.Prime r) :
    smoothMass M S ≤ smoothRatio S ∧
    smoothRatio S*(Real.log M - ∑ r ∈ S, logShare r) ≤ smoothMargin M S := by
  induction S using Finset.induction_on with
  | empty => simp [smoothMass,smoothRatio,smoothMargin,smoothPart_one hm]
  | @insert r S hs ih =>
    obtain ⟨hu,hl⟩ := ih (fun q hq => hp q (mem_insert_of_mem hq))
    have hr := hp r (mem_insert_self ..)
    obtain ⟨h1,h2⟩ := smoothRatio_step hr hs
    have hr0 := (primeEulerFactor_bounds hr).1
    have h3 : smoothMass M (insert r S) ≤ smoothRatio (insert r S) := by
      apply le_of_mul_le_mul_left _ hr0
      rw [h1]
      exact (mass_step M hr hs).trans hu
    refine ⟨h3,?_⟩
    apply le_of_mul_le_mul_left _ hr0
    refine le_trans ?_ (margin_step hm hr hs)
    rw [← mul_assoc,h1,sum_insert hs]
    have hh := log_nat_nonneg r
    linarith only [hl,h2,mul_le_mul_of_nonneg_left h3
      (show 0 ≤ (r:ℝ)⁻¹*Real.log r by positivity)]

lemma smooth_approx {M n : ℕ} (hm : 0 < M) :
    ratio n * (Real.log M - ∑ r ∈ n.primeFactors, logShare r) ≤
      smoothMass M n.primeFactors * Real.log M := by
  refine (smooth_bounds hm _ (fun _ => Nat.prime_of_mem_primeFactors)).2.trans ?_
  rw [smoothMass,sum_mul]
  apply sum_le_sum
  intro d hd
  rw [mul_comm _ (Real.log M)]
  exact mul_le_mul_of_nonneg_right (sub_le_self _ (log_nat_nonneg _)) (by positivity)
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma support_price {Z n : ℕ} (hz : 2 ≤ Z) (hn : 0 < n) (hnz : Real.log n ≤ Z) :
    ∑ r ∈ n.primeFactors, logShare r ≤ 2*Real.log Z + 10 := by
  rw [← sum_filter_add_sum_filter_not n.primeFactors (· ≤ Z)]
  have h1 : ∑ r ∈ n.primeFactors.filter (· ≤ Z), logShare r ≤ 2*Real.log Z + 9 := by
    have hsub : n.primeFactors.filter (· ≤ Z) ⊆ Nat.primesLE Z :=
      fun r hr => Nat.mem_primesLE.mpr ⟨(mem_filter.mp hr).2,
        Nat.prime_of_mem_primeFactors (mem_filter.mp hr).1⟩
    have h := (sum_le_sum_of_subset_of_nonneg (f:=logShare) hsub
      (fun r _ _ => logShare_nn r)).trans (logShare_upper hz)
    have hh := Real.log_le_sub_one_of_pos
      (add_pos_of_pos_of_nonneg one_pos (log_nat_nonneg Z))
    linarith
  have h2 : ∑ r ∈ n.primeFactors.filter (fun r => ¬r ≤ Z), logShare r ≤ 1 := by
    have hz0 : (0:ℝ) < Z := by positivity
    refine le_trans (b:=(∑ r ∈ n.primeFactors, Real.log r)/(Z:ℝ)) ?_ ?_
    · rw [sum_div]
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
        (filter_subset (fun r => ¬ r ≤ Z) n.primeFactors)
        (fun r _ _ => div_nonneg (log_nat_nonneg _) hz0.le))
      refine sum_le_sum fun r hr => ?_
      have := (mem_filter.mp hr).2
      exact div_le_div_of_nonneg_left (log_nat_nonneg _) hz0
        (Nat.cast_le.mpr (by omega : Z ≤ r-1))
    · rw [div_le_iff₀ hz0,one_mul]
      refine le_trans ?_ hnz
      rw [← Real.log_prod (fun p hp => by
        have := (Nat.prime_of_mem_primeFactors hp).pos
        positivity),← Nat.cast_prod]
      have h := Nat.prod_primeFactors_dvd n
      exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_dvd_of_pos h hn))
        (Nat.cast_le.mpr (Nat.le_of_dvd hn h))
  linarith only [h1,h2]

lemma cost_le_scale {R n : ℕ} (hr : 1 ≤ R) (hn : 0 < n) (h : n ≤ sizeR R)
    (hx : Real.log (sizeR R) ≤ (2:ℝ)^(5*R)) :
    ∑ r ∈ n.primeFactors, logShare r ≤ 20*R := by
  have h1 := (Real.log_le_log (by positivity : (0:ℝ)<n) (Nat.cast_le.mpr h)).trans hx
  have he := support_price (Z:=2^(5*R)) (Nat.le_self_pow (by omega) _) hn (by simpa using h1)
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Nat.cast_mul,Nat.cast_ofNat] at he
  have h2 : (1:ℝ) ≤ R := by exact_mod_cast hr
  nlinarith only [h2,he,Real.log_two_lt_d9]
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

open OMA.TotientPrimePairs

open scoped Classical in
noncomputable def cyclicInputs (X : ℕ) := (Icc 1 X).filter Cyclic

lemma cyclic_mem {X k : ℕ} :
    k ∈ cyclicInputs X ↔ (1 ≤ k ∧ k ≤ X) ∧ Cyclic k := by
  classical
  simp only [cyclicInputs,mem_filter,mem_Icc]

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

def divisiblePart (X r : ℕ) := (Icc 1 X).filter fun a => r ∣ a

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma mass_scaling (S : Finset ℕ) {n : ℕ} (hn : 0 < n) :
    mass (S.image (n*·)) = mass S / n := by
  unfold mass
  rw [sum_image (fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hn he),sum_div]
  refine sum_congr rfl fun a _ => ?_
  rw [Nat.cast_mul,one_div,mul_inv,one_div,div_eq_mul_inv,mul_comm]

lemma mass_sides {X : ℕ} (hx : 0 < X) :
    Real.log X ≤ mass (Icc 1 X) ∧ mass (Icc 1 X) ≤ 1+Real.log X := by
  simp only [mass,one_div]
  exact ⟨(Real.log_le_log (by positivity : (0:ℝ) < X)
    (Nat.cast_le.mpr (Nat.le_succ X))).trans (Aux.log_add_one_le_sum_inv _),inv_interval X⟩

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

def boostMod : ℕ := 400*bandBase
def smoothCap (R : ℕ) := 2^(R^5 : ℕ)
noncomputable def reserve (R : ℕ) : ℝ := 2*((boostMod:ℝ)*R)^2

lemma boostMod_pos : 0 < boostMod := by unfold boostMod; have := base_ge; omega
lemma smoothCap_pos (R : ℕ) : 0 < smoothCap R := by unfold smoothCap; positivity

lemma reserve_upper {R : ℕ} (hr : 2*boostMod^2 ≤ R) :
    reserve R ≤ (R:ℝ)^3 := by
  have hc : 2*(boostMod:ℝ)^2 ≤ R := by exact_mod_cast hr
  unfold reserve
  linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg (R:ℝ))]

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

noncomputable def hitInputs (X : ℕ) :=
  (cyclicInputs X).filter fun k => (gapPrime k).Prime ∧ k < gapPrime k ^ 2

lemma covered_hit {X p k : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hX : p ≤ X/2)
    (hk : k < p^2) (he : k - carmichael k = p) :
    k ∈ hitInputs X := by
  obtain ⟨hpk,ho,hs,hn⟩ := witness_shape hp hp2.ne' hk he
  have ht := two_lam_lt (by omega) ho hs hn
  have hc : Cyclic k := ⟨hs,coprime_witness hp hp2 hk he⟩
  refine mem_filter.mpr ⟨cyclic_mem.mpr ⟨⟨by omega,by omega⟩,hc⟩,?_⟩
  rw [show gapPrime k = p from he]
  exact ⟨hp,hk⟩

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

def holeWindow (Z : ℕ) := Nat.primesLE (256*Z) \ Nat.primesLE Z

lemma holeWindow_spec {q Z : ℕ} :
    q ∈ holeWindow Z ↔ Z < q ∧ q ≤ 256*Z ∧ q.Prime := by
  rw [holeWindow,Finset.mem_sdiff,Nat.mem_primesLE,Nat.mem_primesLE]
  exact ⟨fun h => ⟨lt_of_not_ge (fun hq => h.2 ⟨hq,h.1.2⟩),h.1⟩,fun h =>
    ⟨h.2,fun hn => h.1.not_ge hn.1⟩⟩

lemma primes_eventual_upper :
    ∀ᶠ Z : ℕ in atTop, ((Nat.primesLE Z).card:ℝ) * Real.log Z ≤ 4 * Z := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (Chebyshev.eventually_primeCounting_le (ε:=1) one_pos),eventually_ge_atTop 2] with Z h hz
  have h1 : (1:ℝ) < Z := by exact_mod_cast hz
  rw [Nat.floor_natCast] at h
  rw [Nat.primesLE_card_eq_primeCounting]
  refine ((le_div_iff₀ (Real.log_pos h1)).mp h).trans ?_
  exact mul_le_mul_of_nonneg_right (by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]) (by positivity)

lemma window_upper :
    ∀ᶠ Z : ℕ in atTop, mass (holeWindow Z) ≤ 1/4 ∧
      ((Nat.primesLE Z).card:ℝ)*Real.log Z ≤ 4*Z := by
  have ht : Tendsto (fun Z : ℕ => 256*Z) atTop atTop :=
    tendsto_atTop_mono (f:=id) (fun _ => Nat.le_mul_of_pos_left _ (by decide)) tendsto_id
  filter_upwards [primes_eventual_upper,ht.eventually primes_eventual_upper,
    ht.eventually ((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (Real.tendsto_log_atTop.eventually (eventually_ge_atTop 4096))),
    eventually_ge_atTop 1] with Z h h1 h2 hz
  refine ⟨?_,h⟩
  have hc : ((Nat.primesLE (256*Z)).card:ℝ) ≤ Z/4 := by
    change (4096:ℝ) ≤ Real.log (↑(256*Z:ℕ):ℝ) at h2
    rw [Nat.cast_mul,Nat.cast_ofNat] at h1 h2
    linarith only [h1,mul_le_mul_of_nonneg_left h2
      (Nat.cast_nonneg (α:=ℝ) (Nat.primesLE (256*Z)).card)]
  have hh : ((holeWindow Z).card:ℝ) ≤ Z/4 :=
    (Nat.cast_le.mpr (card_le_card (sdiff_subset ..))).trans hc
  refine le_trans (b:=∑ _ ∈ holeWindow Z, 1/(Z:ℝ)) ?_ ?_
  · exact sum_le_sum fun q hq => one_div_le_one_div_of_le (by positivity)
      (Nat.cast_le.mpr (holeWindow_spec.mp hq).1.le)
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
  linarith
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma window_lower :
    ∀ᶠ Z : ℕ in atTop, (Z:ℝ) ≤ ((holeWindow Z).card:ℝ)*Real.log Z := by
  have ht : Tendsto (fun Z : ℕ => 256*Z) atTop atTop :=
    tendsto_atTop_mono (f:=id) (fun _ => Nat.le_mul_of_pos_left _ (by decide)) tendsto_id
  filter_upwards [ht.eventually prime_lower,window_upper,eventually_ge_atTop 256]
    with Z hp hh hz
  have hz0 : (1:ℝ) < Z := by exact_mod_cast (by omega : 1 < Z)
  have hz' : (256:ℝ) ≤ Z := by exact_mod_cast hz
  have hlog : 0 < Real.log (↑(256*Z:ℕ):ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < 256*Z))
  have hsub : Nat.primesLE ⌊(↑(256*Z:ℕ):ℝ)/2⌋₊ ⊆ Nat.primesLE (256*Z) := by
    intro q hq
    obtain ⟨hq1,hq⟩ := Nat.mem_primesLE.mp hq
    refine Nat.mem_primesLE.mpr ⟨hq1.trans ?_,hq⟩
    exact Nat.floor_le_of_le (by linarith [Nat.cast_nonneg (α:=ℝ) (256*Z)])
  have h1 := (div_le_iff₀ (mul_pos (by norm_num : (0:ℝ) < 8) hlog)).mp
    (hp.trans (Nat.cast_le.mpr (card_le_card hsub)))
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) (by positivity)] at h1
  have h2 : 16*(Z:ℝ) ≤ ((Nat.primesLE (256*Z)).card:ℝ)*Real.log Z := by
    linarith only [h1,mul_le_mul_of_nonneg_left
      (Real.log_le_log (by norm_num : (0:ℝ)<256) hz')
      (Nat.cast_nonneg (α:=ℝ) (Nat.primesLE (256*Z)).card)]
  have hs : Nat.primesLE Z ⊆ Nat.primesLE (256*Z) := by
    intro q hq
    obtain ⟨ha,hb⟩ := Nat.mem_primesLE.mp hq
    exact Nat.mem_primesLE.mpr ⟨by omega,hb⟩
  rw [holeWindow,card_sdiff_of_subset hs,Nat.cast_sub (card_le_card hs)]
  linarith only [hh.2,h2,hz0]
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

def clearOf (X : ℕ) (S : Finset ℕ) := Icc 1 X \ S.biUnion (divisiblePart X)

lemma clearOf_mass {X : ℕ} {S : Finset ℕ} (hx : 0 < X) (hs : ∀ r ∈ S, 0 < r)
    (h : mass S ≤ 1/2) :
    Real.log X / 2 ≤ mass (clearOf X S) := by
  let E := S.biUnion (divisiblePart X)
  have he : mass E ≤ mass (Icc 1 X)*mass S := by
    refine (mass_biUnion_le _ _).trans ?_
    rw [show mass S = ∑ r ∈ S, 1/(r:ℝ) from rfl,mul_sum]
    apply sum_le_sum
    intro r hr
    have hr0 := hs r hr
    rw [← mul_div_assoc,mul_one,← mass_scaling _ hr0]
    apply mass_mono
    intro a ha
    obtain ⟨ha,⟨b,rfl⟩⟩ := mem_filter.mp ha
    obtain ⟨h1,h2⟩ := mem_Icc.mp ha
    exact mem_image.mpr ⟨b,mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos (dvd_mul_left ..) h1,
      (Nat.le_mul_of_pos_left _ hr0).trans h2⟩,rfl⟩
  have hsub : Icc 1 X ⊆ clearOf X S ∪ E := by
    intro a ha
    by_cases h : a ∈ E
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_sdiff.mpr ⟨ha,h⟩)
  linarith only [(mass_mono hsub).trans (mass_union_le _ _),he,(mass_sides hx).1,
    mul_le_mul_of_nonneg_left h (mass_nonneg (Icc 1 X))]

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

noncomputable def holePrice (Z : ℕ) : ℝ := 2*256^2 * (Z:ℝ) * Real.log Z

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

noncomputable def scalePrice (R : ℕ) : ℝ := holePrice (boostMod * R)

lemma boost_top : Tendsto (fun R : ℕ => boostMod*R) atTop atTop :=
  tendsto_atTop_mono (f:=id) (fun _ => Nat.le_mul_of_pos_left _ boostMod_pos) tendsto_id

set_option maxRecDepth 5000 in
lemma price_bounds :
    ∀ᶠ R : ℕ in atTop, 1 ≤ scalePrice R ∧ scalePrice R ≤ reserve R := by
  filter_upwards [boost_top.eventually (eventually_ge_atTop 2),
    boost_top.eventually (log_error (c:=1/256^2) (by norm_num) 0)] with R h he
  let Z := boostMod*R
  have hz : (2:ℝ) ≤ Z := by exact_mod_cast h
  have hl := Real.log_le_log (by norm_num : (0:ℝ) < 2) hz
  have h0 : (0:ℝ) ≤ Z := Nat.cast_nonneg _
  change 10*Real.log Z+0 ≤ (1:ℝ)/256^2 * Z at he
  rw [reserve,← Nat.cast_mul]
  change 1 ≤ 2*256^2 * (Z:ℝ) * Real.log Z ∧
    2*256^2 * (Z:ℝ) * Real.log Z ≤ 2*(Z:ℝ)^2
  constructor
  · have hh : (1:ℝ)/2 ≤ Real.log Z := by linarith [Real.log_two_gt_d9]
    linarith only [mul_le_mul hz hh (by norm_num) h0]
  · linarith only [mul_le_mul_of_nonneg_left he h0,sq_nonneg (Z:ℝ)]

set_option maxRecDepth 5000 in
lemma many_small_progressions :
    ∀ᶠ R : ℕ in atTop, ∀ q ∈ holeWindow (boostMod*R),
      mass (apPrimes (sizeR R) q) ≤ 1/4 := by
  filter_upwards [ap_initial] with R ha q hq
  obtain ⟨hl,_,hp⟩ := holeWindow_spec.mp hq
  refine (ha q hp.pos (Nat.coprime_one_right _)).trans ?_
  rw [Nat.totient_prime hp]
  have h1 : 400*(bandBase:ℝ)*R ≤ ((q-1:ℕ):ℝ) := by
    rw [boostMod] at hl
    exact_mod_cast (show 400*bandBase*R ≤ q-1 by omega)
  have hqp := Nat.sub_pos_of_lt hp.one_lt
  rw [div_le_iff₀ (by positivity)]
  linarith only [h1]

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma bias_gap (C : ℝ) :
    ∀ᶠ R : ℕ in atTop, 4*scalePrice R*C < Real.log (sizeR R) := by
  filter_upwards [price_bounds,sound_level,eventually_ge_atTop 1,
    eventually_ge_atTop (2*boostMod^2),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_gt_atTop (4*C))]
    with R hd hx hr hr' h
  have hr1 : (1:ℝ) ≤ R := by exact_mod_cast hr
  have hd0 : 0 < scalePrice R := lt_of_lt_of_le one_pos hd.1
  have h2 := mul_le_mul_of_nonneg_right (hd.2.trans (reserve_upper hr'))
    (Nat.cast_nonneg (α:=ℝ) R)
  have h3 := (pow_le_pow_right₀ hr1 (by decide : 4 ≤ 16)).trans hx
  linarith only [h2,h3,mul_lt_mul_of_pos_left (show 4*C < (R:ℝ) from h) hd0]

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

noncomputable def blockUnit (R : ℕ) :=
  Real.log (sizeR R) / ((R:ℝ)+1)^2

lemma blockUnit_nonneg (R : ℕ) : 0 ≤ blockUnit R :=
  div_nonneg (log_nat_nonneg _) (by positivity)

lemma blockUnit_grows (R : ℕ) : 4*blockUnit R ≤ blockUnit (R+1) := by
  have h1 : 16*Real.log (sizeR R) ≤ Real.log (sizeR (R+1)) := by
    rw [(log_sizes R).2,(log_sizes (R+1)).2,level_prev (Nat.succ_pos R),
      Nat.succ_sub_one,Nat.cast_pow,Real.log_pow,Nat.cast_ofNat]
    have h : (exponentR R:ℝ) ≤ exponentR (R+1) :=
      Nat.cast_le.mpr (by unfold exponentR; omega)
    linarith only [mul_le_mul_of_nonneg_right h (log_nat_nonneg (levelR R))]
  unfold blockUnit
  rw [Nat.cast_add,Nat.cast_one,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have h2 : 4*((R:ℝ)+1+1)^2 ≤ 16*((R:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α:=ℝ) R]
  linarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg ((R:ℝ)+1)),
    mul_le_mul_of_nonneg_left h2 (log_nat_nonneg (sizeR R))]

lemma blockUnit_sum (R : ℕ) : ∑ r ∈ range (R+1), blockUnit r ≤ 2*blockUnit R := by
  induction R with
  | zero => simp; linarith [blockUnit_nonneg 0]
  | succ R ih =>
    rw [sum_range_succ]
    linarith only [ih,blockUnit_grows R,blockUnit_nonneg R]

lemma share_cap {X : ℕ} (hx : 2 ≤ X) (h : 1 ≤ Real.log X) :
    ∑ p ∈ Nat.primesLE X, logShare p ≤ 11 * Real.log X := by
  have hl := (logShare_upper hx)
  linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<1+Real.log X by linarith)]

lemma logShare_to_mass {p X : ℕ} (hp : p.Prime) (hx : p ≤ X) :
    logShare p ≤ 2*Real.log X * (1/(p:ℝ)) := by
  have h1 := hp.two_le
  have h2 : 0 < p-1 := by omega
  have h3 := Real.log_le_log (by positivity : (0:ℝ)<p) (Nat.cast_le.mpr hx)
  rw [logShare,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity)]
  have h4 : (p:ℝ) ≤ 2*↑(p-1:ℕ) := by exact_mod_cast (show p ≤ 2*(p-1) by omega)
  linarith only [mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg (α:=ℝ) p),
    mul_le_mul_of_nonneg_left h4 (log_nat_nonneg X)]
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

def Fast (R p : ℕ) := ∀ k < p^2, k-carmichael k=p → (R+1)^2*(k-p+1) ≤ k

lemma fast_factor {R : ℕ} (hr : 80 ≤ R) : 2*(R+1)^2 ≤ 2^(R/4) := by
  have h : ∀ n : ℕ, 20 ≤ n → 2*(4*n+4)^2 ≤ 2^n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      rw [pow_succ 2 n]
      nlinarith
  exact le_trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega : R+1 ≤ 4*(R/4)+4) 2))
    (h _ (by omega))

lemma fast_regular : Regular Fast := by
  apply (many_regular {2} (by simp [Nat.prime_two])).imp
  filter_upwards [eventually_ge_atTop 80] with R hr p hp he h k hk hkp
  have hv := level_ge R
  have hvp := scale_prime he (by omega)
  obtain ⟨hpk,ho,hsq,_⟩ := witness_shape hp (by omega) hk hkp
  have h2 := h k hk hkp 2 (by simp)
  have hc : cnt 2 k ≤ k.primeFactors.card := card_filter_le _ _
  have hm := lam_many (R:=R/4) (by omega : 2 < k) ho hsq (by omega)
  have hl := lam_pos (by omega : 0 < k)
  calc
    _ ≤ (R+1)^2*(2*carmichael k) := Nat.mul_le_mul_left _ (by omega)
    _ = 2*(R+1)^2*carmichael k := by ring
    _ ≤ _ := (Nat.mul_le_mul_right _ (fast_factor hr)).trans hm.le

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

noncomputable def shareLoss (r p : ℕ) :=
  logShare p / ((r:ℝ)+1)^2 + if p ∈ omitted Fast r then logShare p else 0

lemma shareLoss_nn (r p : ℕ) : 0 ≤ shareLoss r p := by
  have := logShare_nn p
  unfold shareLoss
  split <;> positivity

noncomputable def lossBound (r : ℕ) :=
  ∑ p ∈ Nat.primesLE (sizeR r), shareLoss r p

lemma lossBound_nn (r : ℕ) : 0 ≤ lossBound r :=
  sum_nonneg (fun _ _ => shareLoss_nn _ _)

lemma lossBound_est :
    ∀ᶠ r : ℕ in atTop, lossBound r ≤ 43 * blockUnit r := by
  classical
  filter_upwards [fast_regular.mass_bound,eventually_ge_atTop 1,
    size_tendsto.eventually (eventually_ge_atTop 2),
    log_size_top.eventually (eventually_ge_atTop 1)] with r hm hr hx hl
  have h : (1:ℝ) ≤ r := by exact_mod_cast hr
  have h1 := share_cap hx hl
  have h2 : ∑ p ∈ omitted Fast r, logShare p ≤
      2*Real.log (sizeR r) * mass (omitted Fast r) := by
    rw [mass,mul_sum]
    apply sum_le_sum
    intro p hp
    obtain ⟨hu,hp⟩ := Nat.mem_primesLE.mp (mem_filter.mp hp).1
    exact logShare_to_mass hp hu
  have h3 : 4*(1/(r:ℝ)^2) ≤ 16/((r:ℝ)+1)^2 := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h4 : ((Nat.primesLE (sizeR r)).filter fun p => p ∈ omitted Fast r) = omitted Fast r :=
    subset_antisymm (fun _ hp => (mem_filter.mp hp).2)
      (fun _ hp => mem_filter.mpr ⟨(mem_filter.mp hp).1,hp⟩)
  unfold lossBound shareLoss blockUnit
  rw [sum_add_distrib,← sum_div,← sum_filter,h4]
  have h5 := h2.trans (mul_le_mul_of_nonneg_left (hm.trans h3)
    (mul_nonneg (by norm_num) (log_nat_nonneg _)))
  rw [← mul_div_assoc] at h5
  rw [← mul_div_assoc]
  exact (add_le_add (div_le_div_of_nonneg_right h1 (sq_nonneg _)) h5).trans
    (le_of_eq (by ring))

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma all_lossBounds :
    ∃ C : ℝ, ∀ R : ℕ, ∑ r ∈ range (R+1), lossBound r ≤ C+86*blockUnit R := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 lossBound_est
  refine ⟨∑ r ∈ range N, lossBound r, fun R => ?_⟩
  have h (r : ℕ) (_hr : r ∈ range (R+1)) :
      lossBound r ≤ (if r ∈ range N then lossBound r else 0) + 43*blockUnit r := by
    split
    · exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (blockUnit_nonneg _))
    rename_i he
    rw [zero_add]
    exact hN r (le_of_not_gt (mt mem_range.mpr he))
  refine (sum_le_sum h).trans ?_
  rw [sum_add_distrib,←sum_filter,←mul_sum]
  exact add_le_add (sum_le_sum_of_subset_of_nonneg (fun _ hr => (mem_filter.mp hr).2)
    (fun r _ _ => lossBound_nn r)) (by linarith only [blockUnit_sum R])

lemma all_shareLoss :
    ∃ C : ℝ, ∀ R : ℕ, ∀ S ⊆ Nat.primesLE (sizeR R / 2),
      ∑ p ∈ S, shareLoss (scale p) p ≤ C+86*blockUnit R := by
  obtain ⟨C,hC⟩ := all_lossBounds
  refine ⟨C,fun R S hS => le_trans ?_ (hC R)⟩
  have h (p : ℕ) (hp : p ∈ S) :
      shareLoss (scale p) p =
        ∑ r ∈ range (R+1), if scale p = r then shareLoss r p else 0 := by
    have hp' := (Nat.mem_primesLE.mp (hS hp)).1
    have hs : scale p ≤ R := Nat.find_min' (find_scale p) (by omega : 2*p ≤ sizeR R)
    exact (sum_ite_eq_of_mem _ _ (fun r => shareLoss r p) (mem_range.mpr (by omega))).symm
  rw [sum_congr rfl h,sum_comm]
  apply sum_le_sum
  intro r _
  rw [←sum_filter]
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => shareLoss_nn _ _)
  intro p hp
  obtain ⟨hs,he⟩ := mem_filter.mp hp
  have ha := scale_le p
  rw [he] at ha
  exact Nat.mem_primesLE.mpr ⟨by omega,(Nat.mem_primesLE.mp (hS hs)).2⟩

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

noncomputable def mangoldtWeight (k : ℕ) :=
  vonMangoldt (gapPrime k) / (k:ℝ)

lemma mangoldtWeight_nn (k : ℕ) : 0 ≤ mangoldtWeight k :=
  div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _)

lemma witness_charge {p k : ℕ} (hp : p.Prime) (hk : k < p^2) (he : gapPrime k=p) :
    logShare p ≤ mangoldtWeight k + shareLoss (scale p) p := by
  have hl := logShare_nn p
  by_cases h : Fast (scale p) p
  · refine le_trans ?_ (add_le_add le_rfl
      (show logShare p / ((scale p:ℝ)+1)^2 ≤ shareLoss (scale p) p from
        le_add_of_nonneg_right (by split <;> positivity)))
    have hp2 := hp.two_le
    have hpk : p ≤ k := he ▸ Nat.sub_le _ _
    have hk0 : 0 < k := by omega
    have hp0 : 0 < p-1 := by omega
    have hh : ((scale p:ℝ)+1)^2 * ↑(k-p+1:ℕ) ≤ k := by exact_mod_cast h k hk he
    have he1 : (↑(k-p+1:ℕ):ℝ) = ↑k - ↑(p-1:ℕ) := by
      rw [Nat.cast_add,Nat.cast_sub hpk,Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_one]
      ring
    rw [he1] at hh
    rw [mangoldtWeight,he,vonMangoldt_apply_prime hp,logShare]
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hh (log_nat_nonneg p)]
  have he' := mem_omitted Fast hp rfl h
  rw [shareLoss,if_pos he']
  exact le_add_of_nonneg_of_le (mangoldtWeight_nn k) (le_add_of_nonneg_left (by positivity))

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma price_quad (b : ℕ) (hb : 0 < b) :
    ∀ᶠ R : ℕ in atTop, 688 * holePrice (b*R) ≤ ((R:ℝ)+1)^2 := by
  have ht : Tendsto (fun R : ℕ => b*R) atTop atTop :=
    tendsto_atTop_mono (f:=id) (fun _ => Nat.le_mul_of_pos_left _ hb) tendsto_id
  filter_upwards [ht.eventually
    (log_error (c:=1/(688*2*256^2*(b:ℝ)^2)) (by positivity) 0)] with R hh
  change 10*Real.log ↑(b*R)+0 ≤ 1/(688*2*256^2*(b:ℝ)^2) * ↑(b*R:ℕ) at hh
  rw [div_mul_eq_mul_div] at hh
  rw [le_div_iff₀ (by positivity)] at hh
  unfold holePrice
  rw [Nat.cast_mul] at hh ⊢
  have hl := log_nat_nonneg (b*R)
  rw [Nat.cast_mul] at hl
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<b by positivity)
  linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) R),
    mul_nonneg hl (mul_nonneg (sq_nonneg (b:ℝ)) (Nat.cast_nonneg (α:=ℝ) R)),
    Nat.cast_nonneg (α:=ℝ) b, mul_nonneg (Nat.cast_nonneg (α:=ℝ) b) (Nat.cast_nonneg (α:=ℝ) R)]

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma Cyclic.insert_min {q k : ℕ} (hc : Cyclic k) (hq : q.Prime)
    (hs : ∀ r ∈ k.primeFactors, q < r) (hd : ¬q ∣ carmichael k) :
    Cyclic (q*k) := by
  have hco : q.Coprime k := hq.coprime_iff_not_dvd.mpr fun h =>
    lt_irrefl q (hs q (Nat.mem_primeFactors.mpr ⟨hq,h,hc.sq.ne_zero⟩))
  have hsmall {r : ℕ} (h : q ≤ r) : ¬r ∣ carmichael q := fun h' =>
    (lam_lt hq.one_lt).not_ge (h.trans (Nat.le_of_dvd (lam_pos hq.pos) h'))
  refine ⟨(Nat.squarefree_mul hco).mpr ⟨hq.prime.squarefree,hc.sq⟩,?_⟩
  rw [carmichael_mul hco]
  apply Nat.Coprime.of_dvd_right (Nat.lcm_dvd_mul ..)
  rw [Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right,Nat.coprime_mul_iff_right]
  refine ⟨⟨hq.coprime_iff_not_dvd.mpr (hsmall le_rfl),hq.coprime_iff_not_dvd.mpr hd⟩,
    Nat.coprime_of_dvd ?_,hc.cop⟩
  exact fun r hr hrk => hsmall (hs r (Nat.mem_primeFactors.mpr ⟨hr,hrk,hc.sq.ne_zero⟩)).le

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma extract_support (S : Finset ℕ) (hp : ∀ q ∈ S, Nat.Prime q) :
    ∃ k : ℕ, Cyclic k ∧ k.primeFactors ⊆ S ∧
      S ⊆ k.primeFactors ∪ (carmichael k).primeFactors := by
  induction S using Finset.induction_on_min with
  | empty => exact ⟨1,⟨squarefree_one,Nat.coprime_one_left _⟩,by simp,empty_subset _⟩
  | insert q S hmin ih =>
    obtain ⟨k,hc,hs,ht⟩ := ih (fun r hr => hp r (mem_insert_of_mem hr))
    have hk := Nat.pos_of_ne_zero hc.sq.ne_zero
    have hq := hp q (mem_insert_self ..)
    by_cases hd : q ∣ carmichael k
    · exact ⟨k,hc,hs.trans (subset_insert ..),insert_subset
        (mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hq,hd,(lam_pos hk).ne'⟩)) ht⟩
    have hck := hc.insert_min hq (fun r hr => hmin r (hs hr)) hd
    refine ⟨q*k,hck,?_⟩
    rw [Nat.primeFactors_mul hq.ne_zero hk.ne',hq.primeFactors,singleton_union]
    refine ⟨insert_subset_insert q hs,insert_subset (mem_union_left _ (mem_insert_self ..)) ?_⟩
    exact ht.trans (union_subset_union (subset_insert ..)
      (Nat.primeFactors_mono (carmichael_dvd (dvd_mul_left ..))
        (lam_pos (Nat.mul_pos hq.pos hk)).ne'))

structure CoreOf (k n : ℕ) : Prop extends Cyclic k where
  dvd : k ∣ n
  cover : n.primeFactors ⊆ k.primeFactors ∪ (carmichael k).primeFactors

lemma core_exists (n : ℕ) : ∃ k : ℕ, CoreOf k n := by
  obtain ⟨k,hc,hs,ht⟩ := extract_support n.primeFactors (fun _ => Nat.prime_of_mem_primeFactors)
  have h : k ∣ n := by
    nth_rw 1 [← Nat.prod_primeFactors_of_squarefree hc.sq]
    exact (prod_dvd_prod_of_subset _ _ id hs).trans (Nat.prod_primeFactors_dvd _)
  exact ⟨k,hc,h,ht⟩

lemma CoreOf.unique {k l n : ℕ} (hn : 0 < n) (hk : CoreOf k n) (hl : CoreOf l n) : k=l :=
  hk.toCyclic.unique hl.toCyclic ((Nat.primeFactors_mono hk.dvd hn.ne').trans hl.cover)
    ((Nat.primeFactors_mono hl.dvd hn.ne').trans hk.cover)

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

def abovePrimes (X B : ℕ) := (Nat.primesLE X).filter fun q => B < q

lemma abovePrimes_spec {X B q : ℕ} :
    q ∈ abovePrimes X B ↔ q ≤ X ∧ q.Prime ∧ B < q := by
  simp only [abovePrimes,mem_filter,Nat.mem_primesLE,and_assoc]

lemma abovePrimes_sum (X : ℕ) {B : ℕ} (hb : 0 < B) :
    ∑ q ∈ abovePrimes X B, 1 / ((q:ℝ) * ↑(q-1:ℕ)) ≤ 1 / (B:ℝ) := by
  let f (q : ℕ) : ℝ := -(1 / ↑(q-1:ℕ))
  have hs : abovePrimes X B ⊆ Ico (B+1) (X+B+1) := by
    intro q hq
    obtain ⟨h,_,h'⟩ := abovePrimes_spec.mp hq
    exact mem_Ico.mpr ⟨h',by omega⟩
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans ?_
  have he (q : ℕ) (hq : q ∈ Ico (B+1) (X+B+1)) :
      1 / ((q:ℝ) * ↑(q-1:ℕ)) = f (q+1) - f q := by
    have h := (mem_Ico.mp hq).1
    have h1 : (1:ℝ) < q := by exact_mod_cast (show 1 < q by omega)
    have h2 : 0 < (q:ℝ)-1 := by linarith
    simp only [f,Nat.add_sub_cancel,Nat.cast_sub (by omega : 1 ≤ q),Nat.cast_one]
    field_simp
    ring
  rw [sum_congr rfl he,sum_Ico_sub f (by omega)]
  simp only [f,Nat.add_sub_cancel,sub_neg_eq_add]
  exact add_le_of_nonpos_left (neg_nonpos.mpr (by positivity))

lemma divisiblePart_mass (X : ℕ) {q : ℕ} (hq : 0 < q) :
    mass (divisiblePart X q) ≤ mass (Icc 1 X) / q := by
  rw [←mass_scaling _ hq]
  apply mass_mono
  intro a ha
  obtain ⟨ha,⟨b,rfl⟩⟩ := mem_filter.mp ha
  obtain ⟨h1,h2⟩ := mem_Icc.mp ha
  exact mem_image.mpr ⟨b,mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos (dvd_mul_left ..) h1,
    (Nat.le_mul_of_pos_left _ hq).trans h2⟩,rfl⟩

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

open OMA.TotientPrimePairs

def joint (k : ℕ) := k*carmichael k
noncomputable def localWeight (k : ℕ) := ratio (joint k) / k
noncomputable def fullSum (X : ℕ) := ∑ k ∈ cyclicInputs X, localWeight k
noncomputable def localCost (k : ℕ) := ∑ r ∈ (joint k).primeFactors, logShare r

def wideStrip (M k : ℕ) := (smoothPart M (joint k).primeFactors).image (k*·)

lemma joint_factors {k : ℕ} (hk : 0 < k) :
    (joint k).primeFactors = k.primeFactors ∪ (carmichael k).primeFactors :=
  Nat.primeFactors_mul hk.ne' (lam_pos hk).ne'

lemma localWeight_nn (k : ℕ) : 0 ≤ localWeight k :=
  div_nonneg (ratio_pos _).le (Nat.cast_nonneg _)

lemma wideStrip_core {M k x : ℕ} (h : Cyclic k) (hx : x ∈ wideStrip M k) :
    x ∈ Icc 1 (k*M) ∧ CoreOf k x := by
  have hk := Nat.pos_of_ne_zero h.sq.ne_zero
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hx
  obtain ⟨⟨hd,hm⟩,hs⟩ := smoothPart_spec.mp hd
  refine ⟨mem_Icc.mpr ⟨Nat.mul_pos hk hd,Nat.mul_le_mul_left _ hm⟩,h,dvd_mul_right ..,?_⟩
  rw [joint_factors hk] at hs
  rw [Nat.primeFactors_mul hk.ne' (Nat.ne_of_gt hd)]
  exact union_subset subset_union_left hs

lemma wideStrip_disjoint (X : ℕ) (f : ℕ → ℕ) :
    (cyclicInputs X : Set ℕ).PairwiseDisjoint (fun k => wideStrip (f k) k) := by
  intro k hk l hl hn
  rw [Function.onFun,disjoint_left]
  intro x hx hy
  obtain ⟨h1,h2⟩ := wideStrip_core (cyclic_mem.mp hk).2 hx
  exact hn (h2.unique (mem_Icc.mp h1).1 (wideStrip_core (cyclic_mem.mp hl).2 hy).2)

lemma wideStrip_mass (M : ℕ) {k : ℕ} (hk : 0 < k) :
    mass (wideStrip M k) = smoothMass M (joint k).primeFactors / k := by
  unfold wideStrip mass smoothMass
  rw [sum_image (fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hk he),sum_div]
  refine sum_congr rfl fun d _ => ?_
  rw [Nat.cast_mul,one_div,mul_inv,div_eq_mul_inv,mul_comm]

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma wideStrip_exact (X : ℕ) :
    (cyclicInputs X).biUnion (fun k => wideStrip (X/k) k) = Icc 1 X := by
  apply subset_antisymm
  · intro x hx
    obtain ⟨k,hk,hs⟩ := mem_biUnion.mp hx
    exact Icc_subset_Icc le_rfl (Nat.mul_div_le X k)
      (wideStrip_core (cyclic_mem.mp hk).2 hs).1
  intro x hx
  obtain ⟨hx0,hxX⟩ := mem_Icc.mp hx
  obtain ⟨k,h⟩ := core_exists x
  have hk := Nat.pos_of_ne_zero h.sq.ne_zero
  have hkX := (Nat.le_of_dvd hx0 h.dvd).trans hxX
  obtain ⟨d,rfl⟩ := h.dvd
  have hd := Nat.pos_of_mul_pos_left hx0
  refine mem_biUnion.mpr ⟨k,cyclic_mem.mpr ⟨⟨hk,hkX⟩,h.toCyclic⟩,
    mem_image.mpr ⟨d,smoothPart_spec.mpr ⟨⟨hd,(Nat.le_div_iff_mul_le hk).mpr
      (by rwa [mul_comm])⟩,?_⟩,rfl⟩⟩
  rw [joint_factors hk]
  exact (Nat.primeFactors_mono (dvd_mul_left d k) (by positivity)).trans h.cover

lemma localCost_le {k R : ℕ} (hr : 1 ≤ R) (hk : 0 < k) (h : k ≤ sizeR R)
    (hx : Real.log (sizeR R) ≤ (2:ℝ)^(5*R)) :
    localCost k ≤ 40*R := by
  rw [localCost,joint_factors hk]
  have h1 := sum_union_inter (f:=logShare) (s₁:=k.primeFactors) (s₂:=(carmichael k).primeFactors)
  have h2 := sum_nonneg (s:=k.primeFactors ∩ (carmichael k).primeFactors)
    (fun p _ => logShare_nn p)
  linarith only [h1,h2,cost_le_scale hr hk h hx,
    cost_le_scale hr (lam_pos hk) ((lam_le_self hk).trans h) hx]

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma wideStrip_budget {X : ℕ} (hx : 0 < X) :
    ∑ k ∈ cyclicInputs X, mass (wideStrip X k) ≤ 1+2*Real.log X := by
  have h : (cyclicInputs X).biUnion (wideStrip X) ⊆ Icc 1 (X^2) := by
    intro x hx
    obtain ⟨k,hk,hs⟩ := mem_biUnion.mp hx
    obtain ⟨⟨_,hkX⟩,hc⟩ := cyclic_mem.mp hk
    rw [sq]
    exact Icc_subset_Icc le_rfl (Nat.mul_le_mul_right _ hkX) (wideStrip_core hc hs).1
  have he : mass ((cyclicInputs X).biUnion (wideStrip X)) =
      ∑ k ∈ cyclicInputs X, mass (wideStrip X k) :=
    sum_biUnion (wideStrip_disjoint X (fun _ => X))
  rw [←he]
  exact (mass_mono h).trans ((mass_sides (pow_pos hx 2)).2.trans_eq (by
    rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat]))

lemma fullSum_upper :
    ∀ᶠ R : ℕ in atTop, fullSum (sizeR R) ≤ 6*Real.log (sizeR R) := by
  filter_upwards [log_size_upper,sound_level,eventually_ge_atTop 100,
    size_tendsto.eventually (eventually_ge_atTop 1)] with R hx hl hr hX
  let X := sizeR R
  have hr' : (100:ℝ) ≤ R := by exact_mod_cast hr
  have h1 : 80*(R:ℝ) ≤ Real.log X := by
    refine le_trans ?_ ((pow_le_pow_right₀ (by linarith : (1:ℝ)≤R) (by decide : 2≤16)).trans hl)
    nlinarith
  have h2 : 0 < Real.log X := by linarith
  have h3 : fullSum X * (Real.log X / 2) ≤ (1+2*Real.log X)*Real.log X := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (wideStrip_budget hX) h2.le)
    rw [fullSum,sum_mul,sum_mul]
    apply sum_le_sum
    intro k hk
    obtain ⟨⟨hk,hkX⟩,_⟩ := cyclic_mem.mp hk
    rw [wideStrip_mass X hk,localWeight,div_mul_eq_mul_div,div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    refine le_trans ?_ (smooth_approx hX)
    apply mul_le_mul_of_nonneg_left _ (ratio_pos _).le
    have h4 := localCost_le (by omega : 1 ≤ R) hk hkX hx
    unfold localCost at h4
    linarith only [h1,h4]
  apply le_of_mul_le_mul_right _ h2
  linarith only [h3,mul_le_mul_of_nonneg_right (by linarith : 1 ≤ Real.log X) h2.le]

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

noncomputable def costFiber (X r : ℕ) := (cyclicInputs X).filter fun k => r ∈ (joint k).primeFactors

lemma costFiber_subset (X r : ℕ) :
    costFiber X r ⊆ divisiblePart X r ∪ (apPrimes X r).biUnion (divisiblePart X) := by
  intro k hk
  obtain ⟨hk,hr⟩ := mem_filter.mp hk
  obtain ⟨h,hc⟩ := cyclic_mem.mp hk
  rw [joint_factors h.1] at hr
  rcases mem_union.mp hr with hr|hr
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr h,Nat.dvd_of_mem_primeFactors hr⟩)
  obtain ⟨s,hs,hrs,hd⟩ := lam_parent hc.sq hr
  have hr2 := (Nat.prime_of_mem_primeFactors hr).two_le
  obtain ⟨hp,hsk,_⟩ := Nat.mem_primeFactors.mp hs
  rw [lam_prime hp (by omega)] at hd
  have hsX := (Nat.le_of_dvd h.1 hsk).trans h.2
  exact mem_union_right _ (mem_biUnion.mpr ⟨s,
    mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hsX,hp⟩,hd⟩,
    mem_filter.mpr ⟨mem_Icc.mpr h,hsk⟩⟩)

lemma costFiber_mass {r X : ℕ} (hr : r.Prime) :
    mass (costFiber X r) ≤ mass (Icc 1 X) * (1 / (r:ℝ) + mass (apPrimes X r)) := by
  refine (mass_mono (costFiber_subset X r)).trans ((mass_union_le _ _).trans ?_)
  rw [mul_add,←mul_div_assoc,mul_one]
  refine add_le_add (divisiblePart_mass X hr.pos) ((mass_biUnion_le _ _).trans ?_)
  rw [show mass (apPrimes X r) = ∑ s ∈ apPrimes X r, 1 / (s:ℝ) from rfl,mul_sum]
  refine sum_le_sum fun s hs => ?_
  rw [←mul_div_assoc,mul_one]
  exact divisiblePart_mass X (Nat.mem_primesLE.mp (mem_filter.mp hs).1).2.pos

lemma costFiber_uniform {r X : ℕ} {A : ℝ} (ha : 0 ≤ A)
    (h : ProgressionBound X 1 A (fun q => 1 / (q:ℝ))) (hr : r.Prime) :
    mass (costFiber X r) ≤ mass (Icc 1 X) * (1 + 2*A) * (1 / (r:ℝ)) := by
  have hu : mass (apPrimes X r) ≤ A / (r.totient:ℝ) := h r hr.pos (Nat.coprime_one_right _)
  rw [Nat.totient_prime hr] at hu
  have hr2 := hr.two_le
  have hr1 : 0 < r-1 := by omega
  have h2 : A / ↑(r-1:ℕ) ≤ 2*A/(r:ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hh : (r:ℝ) ≤ 2 * ↑(r-1:ℕ) := by exact_mod_cast (show r ≤ 2*(r-1) by omega)
    linarith only [mul_le_mul_of_nonneg_left hh ha]
  exact (costFiber_mass hr).trans ((mul_le_mul_of_nonneg_left
    (add_le_add_right (hu.trans h2) _) (mass_nonneg _)).trans_eq (by ring))

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

noncomputable def rawSum (f : ℕ → ℝ) (x : ℕ) :=
  ∑ k ∈ Icc 1 x, f k * k
noncomputable def recSum (f : ℕ → ℝ) (x : ℕ) :=
  ∑ k ∈ Icc 1 x, f k
noncomputable def partialRem (f : ℕ → ℝ) (x : ℕ) :=
  recSum f x - rawSum f x / x

lemma partial_step (f : ℕ → ℝ) {x : ℕ} (hx : 1 ≤ x) :
    partialRem f (x+1) = partialRem f x + rawSum f x / (x*↑(x+1:ℕ)) := by
  unfold partialRem recSum rawSum
  rw [sum_Icc_succ_top (by omega),sum_Icc_succ_top (by omega)]
  push_cast
  field_simp
  ring

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

def FirstOutput (k : ℕ) := ∀ j < k, Cyclic j → gapPrime j ≠ gapPrime k

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

open scoped Topology
open DirichletCharacter
variable {D : ℕ} [NeZero D] {χ : DirichletCharacter ℂ D}

lemma termR_one (χ : DirichletCharacter ℂ D) (i : ℕ) : termR χ 1 i = χ i / i := by
  simp [termR,Real.rpow_neg_one,div_eq_mul_inv,mul_comm]

lemma termR_tends (χ : DirichletCharacter ℂ D) (i : ℕ) :
    Tendsto (fun s : ℝ => termR χ s i) (𝓝[>] 1) (𝓝 (χ i / i)) := by
  rw [←termR_one]
  by_cases hi : i = 0
  · subst i
    rw [termR_one]
    simp only [Nat.cast_zero,div_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hh : 1 < s := hs
    simp [termR,Real.zero_rpow (by linarith : -s ≠ 0)]
  have hh : ContinuousAt (fun s : ℝ => termR χ s i) 1 := by
    unfold termR
    fun_prop (disch := positivity)
  exact hh.continuousWithinAt

lemma value_tends (hχ : χ ≠ 1) : Tendsto (value χ) (𝓝[>] 1) (𝓝 (LFunction χ 1)) := by
  have h : Tendsto (fun s : ℝ => (s:ℂ)) (𝓝[>] 1) (𝓝 1) := by
    simpa using (Complex.continuous_ofReal.continuousWithinAt (x:=(1:ℝ))
      (s:=Set.Ioi (1:ℝ))).tendsto
  refine ((χ.differentiableAt_LFunction 1 (Or.inr hχ)).continuousAt.tendsto.comp h).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact χ.LFunction_eq_LSeries (by simpa using (show 1 < s from hs))
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

open scoped Topology
open DirichletCharacter
variable {D : ℕ} [NeZero D] {χ : DirichletCharacter ℂ D}

lemma termR_tail (hχ : χ ≠ 1) {s : ℝ} (hs : 1 < s) (N : ℕ) :
    ‖value χ s - ∑ i ∈ range (N+1), termR χ s i‖ ≤ (D:ℝ) / (N+1) := by
  let f := fun i : ℕ => ((i+(N+1):ℕ):ℝ)^(-s)
  have hf : Antitone f := by
    intro i j hij
    exact Real.rpow_le_rpow_of_nonpos (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hij (N+1)) (by linarith)
  have h := termR_sum χ hs
  have ht : Summable (fun i : ℕ => termR χ s (i+(N+1))) :=
    h.summable.comp_injective (fun _ _ h => Nat.add_right_cancel h)
  have hb := character_tail hχ (N+1) hf (fun _ => Real.rpow_nonneg (by positivity) _) ht
  rw [←h.tsum_eq,←h.summable.sum_add_tsum_nat_add (N+1),add_sub_cancel_left]
  refine hb.trans ?_
  have he : f 0 ≤ (N+1:ℝ)⁻¹ := by
    simp only [f,zero_add,Nat.cast_add_one]
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by simp) (by linarith)
  exact (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)).trans_eq (by ring)

noncomputable def chiH (χ : DirichletCharacter ℂ D) (N : ℕ) :=
  ∑ i ∈ Icc 1 N, χ i / i

lemma chiH_error (hχ : χ ≠ 1) (N : ℕ) :
    ‖LFunction χ 1 - chiH χ N‖ ≤ (D:ℝ)/(N+1) := by
  have ht : Tendsto (fun s : ℝ => ∑ i ∈ range (N+1), termR χ s i) (𝓝[>] 1)
      (𝓝 (∑ i ∈ range (N+1), χ i / i)) :=
    tendsto_finset_sum _ (fun i _ => termR_tends χ i)
  have he : range (N+1) = insert 0 (Icc 1 N) := by
    ext i
    simp only [mem_range,mem_insert,mem_Icc]
    omega
  rw [he] at ht
  simp only [sum_insert (show 0 ∉ Icc 1 N by simp),Nat.cast_zero,div_zero,zero_add] at ht
  have ht' := ((value_tends hχ).sub ht).norm
  apply le_of_tendsto ht'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hh := termR_tail hχ (show 1 < s from hs) N
  rw [he,sum_insert (show 0 ∉ Icc 1 N by simp)] at hh
  exact hh
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

open scoped Topology
open DirichletCharacter
variable {D : ℕ} [NeZero D] {χ : DirichletCharacter ℂ D}

lemma divisors_flip (N : ℕ) (f : ℕ → ℕ → ℂ) :
    (∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors, f d (n/d)) =
      ∑ d ∈ Icc 1 N, ∑ k ∈ Icc 1 (N/d), f d k := by
  let S := Icc 1 N
  have he (n : ℕ) (hn : n ∈ S) :
      ∑ d ∈ n.divisors, f d (n/d) =
      ∑ d ∈ S, if d ∣ n then f d (n/d) else 0 := by
    rw [←sum_filter]
    refine sum_congr ?_ (fun _ _ => rfl)
    ext d
    obtain ⟨hn0,hnN⟩ := mem_Icc.mp hn
    rw [Nat.mem_divisors,mem_filter,mem_Icc]
    exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hn0,(Nat.le_of_dvd hn0 h.1).trans hnN⟩,h.1⟩,
      fun h => ⟨h.2,by omega⟩⟩
  rw [sum_congr rfl he,sum_comm]
  apply sum_congr rfl
  intro d hd
  obtain ⟨hd0,hdN⟩ := mem_Icc.mp hd
  rw [←sum_filter]
  refine sum_bij' (fun n _ => n/d) (fun k _ => k*d) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro n hn
    obtain ⟨hm,hdiv⟩ := mem_filter.mp hn
    obtain ⟨h1,h2⟩ := mem_Icc.mp hm
    refine mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le hd0).mpr ?_,Nat.div_le_div_right h2⟩
    simpa using Nat.le_of_dvd h1 hdiv
  · intro k hk
    obtain ⟨h1,h2⟩ := mem_Icc.mp hk
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos h1 hd0,(Nat.le_div_iff_mul_le hd0).mp h2⟩,
      dvd_mul_left _ _⟩
  · intro n hn
    exact Nat.div_mul_cancel (mem_filter.mp hn).2
  intro k _
  exact Nat.mul_div_cancel _ hd0
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

open scoped Topology
open DirichletCharacter
variable {D : ℕ} [NeZero D] {χ : DirichletCharacter ℂ D}

noncomputable def chiLam (χ : DirichletCharacter ℂ D) (d : ℕ) :=
  χ d / d * (vonMangoldt d : ℂ)
noncomputable def chiLog (χ : DirichletCharacter ℂ D) (n : ℕ) :=
  (↑(Real.log n / n : ℝ):ℂ) * χ n

lemma chiLam_pair (χ : DirichletCharacter ℂ D) (n d : ℕ) (hd : d ∣ n) :
    chiLam χ d * (χ (↑(n/d:ℕ) : ZMod D) / (↑(n/d:ℕ):ℂ)) =
      χ n / n * (vonMangoldt d : ℂ) := by
  rw [chiLam,mul_right_comm,div_mul_div_comm,←map_mul,←Nat.cast_mul,←Nat.cast_mul,
    Nat.mul_div_cancel' hd]

lemma chiLam_divisors (χ : DirichletCharacter ℂ D) (n : ℕ) :
    chiLog χ n = ∑ d ∈ n.divisors, chiLam χ d *
      (χ (↑(n/d:ℕ) : ZMod D) / (↑(n/d:ℕ):ℂ)) := by
  have h (d : ℕ) (hd : d ∈ n.divisors) := chiLam_pair χ n d (Nat.dvd_of_mem_divisors hd)
  rw [sum_congr rfl h,←mul_sum,←Complex.ofReal_sum,vonMangoldt_sum,chiLog,
    Complex.ofReal_div,Complex.ofReal_natCast]
  ring

lemma chiLam_identity (χ : DirichletCharacter ℂ D) (N : ℕ) :
    ∑ n ∈ Icc 1 N, chiLog χ n =
      ∑ d ∈ Icc 1 N, chiLam χ d * chiH χ (N/d) := by
  simp_rw [chiLam_divisors,chiH,mul_sum]
  exact divisors_flip N (fun d k => chiLam χ d * (χ k / k))
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

open scoped Topology
open DirichletCharacter
variable {D : ℕ} [NeZero D] {χ : DirichletCharacter ℂ D}

lemma chiLam_norm (χ : DirichletCharacter ℂ D) (d : ℕ) :
    ‖chiLam χ d‖ ≤ vonMangoldt d / d := by
  have h : 0 ≤ vonMangoldt d := vonMangoldt_nonneg
  rw [chiLam,norm_mul,norm_div,Complex.norm_natCast,Complex.norm_real,Real.norm_of_nonneg h]
  exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (χ.norm_le_one _)
    (Nat.cast_nonneg _)) h).trans_eq (by ring)

lemma chiLam_shift (hχ : χ ≠ 1) {N d : ℕ} (hn : 0 < N) (hd : 0 < d) :
    ‖chiLam χ d * LFunction χ 1 - chiLam χ d * chiH χ (N/d)‖ ≤
      vonMangoldt d * (D:ℝ) / N := by
  rw [← mul_sub,norm_mul]
  have h : 0 ≤ vonMangoldt d := vonMangoldt_nonneg
  refine (mul_le_mul (chiLam_norm _ _) (chiH_error hχ _) (norm_nonneg _) (by positivity)).trans ?_
  rw [div_mul_div_comm]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (by exact_mod_cast (Nat.lt_mul_div_succ N hd).le)

lemma mangoldt_cheb (N : ℕ) :
    (∑ d ∈ Icc 1 N, vonMangoldt d) ≤ (Real.log 4 + 4) * N := by
  have he : Ioc 0 N = Icc 1 N := by ext; simp only [mem_Icc,mem_Ioc]; omega
  simpa only [Chebyshev.psi,Nat.floor_natCast,he] using
    Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg N)

lemma chiLam_cheb (hχ : χ ≠ 1) {N : ℕ} (hn : 0 < N) :
    ‖(∑ d ∈ Icc 1 N, chiLam χ d) * LFunction χ 1 - ∑ n ∈ Icc 1 N, chiLog χ n‖ ≤
      (Real.log 4 + 4) * D := by
  rw [chiLam_identity,sum_mul,←sum_sub_distrib]
  refine (norm_sum_le ..).trans ((sum_le_sum (fun d hd =>
    chiLam_shift hχ hn (mem_Icc.mp hd).1)).trans ?_)
  rw [←sum_div,←sum_mul]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mangoldt_cheb N)
    (Nat.cast_nonneg (α:=ℝ) D)) (Nat.cast_nonneg N)).trans_eq ?_
  field_simp
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

open scoped Topology
open DirichletCharacter
variable {D : ℕ} [NeZero D] {χ : DirichletCharacter ℂ D}

lemma chiLog_tail (hχ : χ ≠ 1) (N : ℕ) :
    ‖∑ i ∈ Ico 3 (N+1), chiLog χ i‖ ≤ Real.log 3 / 3 * D := by
  let f := fun i : ℕ => Real.log (↑(3+i:ℕ):ℝ) / ↑(3+i:ℕ)
  let g := fun i : ℕ => χ (↑(3+i:ℕ):ZMod D)
  have hs (i : ℕ) : Real.exp 1 ≤ (↑(3+i:ℕ):ℝ) := by
    push_cast
    linarith [Real.exp_one_lt_d9,Nat.cast_nonneg (α:=ℝ) i]
  have hf : Antitone f := by
    intro i j hij
    exact Real.log_div_self_antitoneOn (hs i) (hs j) (by exact_mod_cast Nat.add_le_add_left hij 3)
  have hn (i : ℕ) : 0 ≤ f i :=
    div_nonneg (log_nat_nonneg _) (Nat.cast_nonneg _)
  have h (n : ℕ) : ‖∑ i ∈ range n, g i‖ ≤ (D:ℝ) := character_sum hχ 3 n
  rw [sum_Ico_eq_sum_range]
  simpa only [chiLog,g,f,Nat.add_zero,Nat.cast_ofNat] using abel_norm h f hf hn (N+1-3)

noncomputable def chiBound (χ : DirichletCharacter ℂ D) :=
  ((Real.log 4 + 4) * D + (‖∑ i ∈ Ico 1 3, chiLog χ i‖ + Real.log 3 / 3 * D)) /
    ‖LFunction χ 1‖

lemma chiLam_bound (hχ : χ ≠ 1) {N : ℕ} (hn : 2 ≤ N) :
    ‖∑ n ∈ Icc 1 N, chiLam χ n‖ ≤ chiBound χ := by
  have hl : 0 < ‖LFunction χ 1‖ := norm_pos_iff.mpr (LFunction_apply_one_ne_zero hχ)
  rw [chiBound,le_div_iff₀ hl,←norm_mul]
  refine (norm_le_norm_sub_add _ (∑ i ∈ Icc 1 N, chiLog χ i)).trans
    (add_le_add (chiLam_cheb hχ (by omega)) ?_)
  have he : Icc 1 N = Ico 1 (N+1) := by ext; simp only [mem_Ico,mem_Icc]; omega
  rw [he,←sum_Ico_consecutive _ (by decide : 1≤3) (by omega)]
  exact (norm_add_le ..).trans (add_le_add le_rfl (chiLog_tail hχ N))
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma share_abs {p : ℕ} (hp : p.Prime) :
    |logShare p - Real.log p / p| ≤ 4 * (p:ℝ)^(-(3/2):ℝ) := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h0 : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.pos
  have h1 : 0 < (p:ℝ) - 1 := by linarith
  have he : logShare p - Real.log p / p = Real.log p / ((p-1:ℝ)*p) := by
    rw [logShare,Nat.cast_sub hp.one_lt.le,Nat.cast_one]
    field_simp
    ring
  have hr : (p:ℝ)^(-(3/2):ℝ) = (p:ℝ)^(1/2:ℝ) / (p:ℝ)^2 := by
    rw [show -(3/2:ℝ) = 1/2 - (2:ℕ) by norm_num,Real.rpow_sub h0,Real.rpow_natCast]
  rw [he,abs_of_nonneg (div_nonneg (log_nat_nonneg _) (by positivity)),hr]
  have hl := Real.log_le_rpow_div h0.le (by norm_num : (0:ℝ) < 1/2)
  have hh : 0 < (p:ℝ) ^ (1/2:ℝ) := by positivity
  rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg (p:ℝ)),
    mul_le_mul_of_nonneg_right h (show 0 ≤ (p:ℝ) ^ (1/2:ℝ) * p by positivity)]

noncomputable def primeErr (n : ℕ) :=
  4 * (n:ℝ)^(-(3/2):ℝ) + (if n.Prime then 0 else vonMangoldt n)/(n:ℝ)

lemma primeErr_summable : Summable primeErr := by
  have h : Summable (fun n : ℕ => (n:ℝ)^(-(3/2):ℝ)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have he (n : ℕ) : vonMangoldt.residueClass (0 : ZMod 1) n = vonMangoldt n :=
    Set.indicator_of_mem (show n ∈ {m : ℕ | (m : ZMod 1) = 0} from Subsingleton.elim _ _) _
  have hh := vonMangoldt.summable_residueClass_non_primes_div (0 : ZMod 1)
  simp_rw [he] at hh
  exact (h.mul_left 4).add hh
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

open scoped Topology
open DirichletCharacter
variable {D : ℕ} [NeZero D] {χ : DirichletCharacter ℂ D}

noncomputable def chiPrime (χ : DirichletCharacter ℂ D) (N : ℕ) :=
  ∑ p ∈ Nat.primesLE N, (logShare p : ℂ) * χ p

lemma primeErr_nn (n : ℕ) : 0 ≤ primeErr n := by
  have h : 0 ≤ vonMangoldt n := vonMangoldt_nonneg
  unfold primeErr
  split <;> positivity

lemma chiLam_compare (χ : DirichletCharacter ℂ D) (n : ℕ) :
    ‖(if n.Prime then (logShare n:ℂ) * χ n else 0) - chiLam χ n‖ ≤ primeErr n := by
  by_cases hp : n.Prime
  · have he : (logShare n:ℂ) * χ n - chiLam χ n =
        (↑(logShare n - Real.log n / n:ℝ):ℂ) * χ n := by
      rw [chiLam,vonMangoldt_apply_prime hp,Complex.ofReal_sub,Complex.ofReal_div,
        Complex.ofReal_natCast]
      ring
    rw [if_pos hp,he,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      primeErr,if_pos hp,zero_div,add_zero]
    exact (mul_le_of_le_one_right (abs_nonneg _) (χ.norm_le_one _)).trans (share_abs hp)
  rw [if_neg hp,zero_sub,norm_neg,primeErr,if_neg hp]
  exact (chiLam_norm _ _).trans (le_add_of_nonneg_left (by positivity))

lemma chiPrime_bound (hχ : χ ≠ 1) {N : ℕ} (hn : 2 ≤ N) :
    ‖chiPrime χ N‖ ≤ (∑' n : ℕ, primeErr n) + chiBound χ := by
  have he : Nat.primesLE N = (Icc 1 N).filter Nat.Prime := by
    ext p
    simp only [Nat.mem_primesLE,mem_filter,mem_Icc]
    exact ⟨fun h => ⟨⟨h.2.pos,h.1⟩,h.2⟩,fun h => ⟨h.1.2,h.2⟩⟩
  refine (norm_le_norm_sub_add _ (∑ n ∈ Icc 1 N, chiLam χ n)).trans
    (add_le_add ?_ (chiLam_bound hχ hn))
  rw [chiPrime,he,sum_filter,←sum_sub_distrib]
  exact (norm_sum_le ..).trans ((sum_le_sum (fun n _ => chiLam_compare χ n)).trans
    (primeErr_summable.sum_le_tsum _ (fun n _ => primeErr_nn n)))
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

noncomputable def signLog (p : ℕ) := Real.log p / p
noncomputable def recip12 (p : ℕ) := 1/(p:ℝ)

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma sizeR_two (R : ℕ) : 2 ≤ sizeR R :=
  (level_ge R).trans (Nat.le_self_pow (by unfold exponentR; omega) _)

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

open scoped Topology
open DirichletCharacter
variable {D : ℕ} [NeZero D] {χ : DirichletCharacter ℂ D}

noncomputable def chiPLog (χ : DirichletCharacter ℂ D) (N : ℕ) :=
  ∑ p ∈ Nat.primesLE N, (signLog p : ℂ) * χ p

noncomputable def chiRec (χ : DirichletCharacter ℂ D) (N : ℕ) :=
  ∑ p ∈ Nat.primesLE N, (recip12 p : ℂ) * χ p

lemma chiRec_step (χ : DirichletCharacter ℂ D) (N : ℕ) :
    chiPLog χ (N+1) - chiPLog χ N =
      (chiRec χ (N+1) - chiRec χ N) * (Real.log (N+1:ℕ):ℂ) := by
  have hn : N+1 ∉ Nat.primesLE N := fun h => by have := (Nat.mem_primesLE.mp h).1; omega
  simp only [chiPLog,chiRec,Nat.primesLE_succ]
  split
  · rw [sum_insert hn,sum_insert hn]
    simp only [signLog,recip12,Complex.ofReal_div,Complex.ofReal_one]
    ring
  ring
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma rough_split {n L : ℕ} (hn : 0 < n) (hl : 0 < L) :
    ∃ e t : ℕ, n = e*t ∧ e.primeFactors ⊆ L.primeFactors ∧ t.Coprime L := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n.Coprime L
    · exact ⟨1,n,by simp,by simp,h⟩
    obtain ⟨p,hp,hpn,hpl⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    obtain ⟨e,t,he,hs,ht⟩ := ih (n/p) (Nat.div_lt_self hn hp.one_lt)
      (Nat.div_pos (Nat.le_of_dvd hn hpn) hp.pos)
    have hn' : n = p*e*t := by rw [mul_assoc,←he,Nat.mul_div_cancel' hpn]
    refine ⟨p*e,t,hn',?_,ht⟩
    have he' : e ≠ 0 := by intro h0; simp [h0] at hn';omega
    rw [Nat.primeFactors_mul hp.ne_zero he',hp.primeFactors]
    exact union_subset (singleton_subset_iff.mpr (Nat.mem_primeFactors.mpr ⟨hp,hpl,hl.ne'⟩)) hs

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma gapPrime_le (n : ℕ) : gapPrime n ≤ n := Nat.sub_le .. 

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma lam_prime_all {p : ℕ} (hp : p.Prime) : carmichael p = p-1 := by
  by_cases he : p = 2
  · subst p
    have h := lam_pos (by decide : 0 < 2)
    have hh := lam_lt (by decide : 1 < 2)
    omega
  exact lam_prime hp he

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

def primeSlice (Z Y : ℕ) := Nat.primesLE Y \ Nat.primesLE Z

lemma mem_primeSlice {Z Y p : ℕ} : p ∈ primeSlice Z Y ↔ Z < p ∧ p ≤ Y ∧ p.Prime := by
  rw [primeSlice,Finset.mem_sdiff,Nat.mem_primesLE,Nat.mem_primesLE]
  exact ⟨fun h => ⟨lt_of_not_ge (fun h' => h.2 ⟨h',h.1.2⟩),h.1⟩,
    fun h => ⟨h.2,fun h' => h.1.not_ge h'.1⟩⟩

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma sqrt_beats_log {C : ℝ} (hc : 0 < C) :
    ∀ᶠ Y : ℕ in atTop, C * Real.log Y ≤ Real.sqrt Y := by
  have h := Real.isLittleO_log_id_atTop.bound (show 0 < 1/(2*C) by positivity)
  filter_upwards [(Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually h]
    with Y hh
  simp only [Real.norm_eq_abs,Function.comp_apply,id_eq,Real.log_sqrt (Nat.cast_nonneg _),
    abs_of_nonneg (Real.sqrt_nonneg _)] at hh
  have h1 := (le_abs_self _).trans hh
  rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)] at h1
  linarith only [h1]

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma mobOne_bound (d : ℕ) : |(moebius d:ℝ)| ≤ 1 := by
  by_cases hd : Squarefree d
  · rw [←Int.cast_abs,abs_moebius_eq_one_of_squarefree hd,Int.cast_one]
  simp [moebius_eq_zero_of_not_squarefree hd]

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

open OMA.TotientPrimePairs

namespace GridSize
variable {Y V : ℕ} (h : GridSize Y V)
include h

lemma le : V ≤ Y :=
  (Nat.le_self_pow (by decide : 1000 ≠ 0) _).trans h.size

end GridSize
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

open DirichletCharacter
open scoped Topology
variable {D : ℕ} [NeZero D]

lemma short_chiLog (χ : DirichletCharacter ℂ D) :
    ‖∑ i ∈ Ico 1 3, chiLog χ i‖ ≤ 2 := by
  refine (norm_sum_le ..).trans ?_
  refine le_trans (b:=∑ _ ∈ Ico (1:ℕ) 3, (1:ℝ)) (sum_le_sum ?_) (by simp)
  intro n hn
  have hn0 := (mem_Ico.mp hn).1
  have he := Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr hn0 : 0 < (n:ℝ))
  rw [chiLog,norm_mul,Complex.norm_real,Real.norm_of_nonneg
    (div_nonneg (log_nat_nonneg n) (by positivity))]
  refine (mul_le_of_le_one_right (div_nonneg (log_nat_nonneg n) (by positivity))
    (χ.norm_le_one _)).trans ?_
  rw [div_le_one (by positivity)]
  linarith

lemma chiBound_upper (χ : DirichletCharacter ℂ D) :
    chiBound χ ≤ 20*D/‖LFunction χ 1‖ := by
  have he : (1:ℝ) ≤ D := Nat.one_le_cast.mpr (NeZero.pos D)
  unfold chiBound
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  linarith only [short_chiLog χ,he,
    mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)) (Nat.cast_nonneg (α:=ℝ) D),
    mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)) (Nat.cast_nonneg (α:=ℝ) D)]

lemma test_bound_small {χ : DirichletCharacter ℂ D} (hχ : χ ≠ 1)
    {Q : ℝ} (hq : 2 ≤ Q) (hl : (D:ℝ) ≤ Q) (hh : ‖LFunction χ 1‖ ≤ 1/Q^12) :
    ‖value χ (testPoint Q)‖ ≤ 2/Q^12 := by
  have ht := test_gt hq
  have hd : ‖LFunction χ 1 - value χ (testPoint Q)‖ ≤ 2 * D * (testPoint Q - 1) := by
    have hl' : Tendsto (fun t : ℝ => 2*(D:ℝ)*(testPoint Q-t))
        (𝓝[>] 1) (𝓝 (2*(D:ℝ)*(testPoint Q-1))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub nhdsWithin_le_nhds)
    apply le_of_tendsto_of_tendsto ((value_tends hχ).sub tendsto_const_nhds).norm hl'
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)]
      with s hs ht'
    exact value_diff hχ hs (le_of_lt ht')
  have hq0 : 0 < Q := by linarith
  have h2 : 2*D*(testPoint Q - 1) ≤ 1/Q^12 := by
    rw [testPoint,add_sub_cancel_left]
    refine le_trans (b:=2*Q*(1/Q^16)) (by gcongr) ?_
    field_simp
    nlinarith [pow_le_pow_right₀ (show 1 ≤ Q by linarith) (by decide : 1 ≤ 3)]
  rw [show 2/Q^12 = 1/Q^12 + 1/Q^12 by ring]
  linarith only [norm_sub_rev (LFunction χ 1) (value χ (testPoint Q)),hh,hd,h2,
    norm_sub_norm_le (value χ (testPoint Q)) (LFunction χ 1)]
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

lemma pair_lb_cross {k l : ℕ} [NeZero k] [NeZero l]
    {χ : DirichletCharacter ℂ l} {ψ : DirichletCharacter ℂ k}
    (hc : cross χ ψ ≠ 1) (hc' : cross χ (ψ⁻¹) ≠ 1)
    {t : ℝ} (ht : 1 < t) {Q : ℝ} (hl : (l:ℝ) ≤ Q) (hk : (k:ℝ) ≤ Q) :
    1 ≤ (1 + 1/(t-1)) * ‖value χ t‖ * ‖value ψ t‖ * Q^2 := by
  have hq : 0 < Q := lt_of_lt_of_le (by exact_mod_cast NeZero.pos l : (0:ℝ) < l) hl
  have h1 : 0 < 1+1/(t-1) := by
    have : 0 < t-1 := by linarith
    positivity
  have hχ' := value_pos χ ht
  have hψ' := value_pos ψ ht
  have htr := Real.log_le_log (value_pos _ ht) (value_trivial (1 : DirichletCharacter ℂ 1) ht)
  have hu (φ : DirichletCharacter ℂ k) (hφ : cross χ φ ≠ 1) :
      Real.log ‖value (cross χ φ) t‖ ≤ Real.log (Q^2) := by
    apply Real.log_le_log (value_pos _ ht)
    refine (value_bound hφ ht).trans ?_
    rw [Nat.cast_mul,sq]
    exact mul_le_mul hl hk (by positivity) hq.le
  conv_lhs => rw [← Real.exp_zero]
  apply (Real.le_log_iff_exp_le (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul h1.ne' hχ'.ne']
  linarith only [htr,hu ψ hc,hu (ψ⁻¹) hc',log_positive_pair χ ψ ht]

lemma cross_one_of_small {Q : ℝ} (hq : 2 ≤ Q) {l k : ℕ} [NeZero l] [NeZero k]
    (hl : (l:ℝ) ≤ Q) (hk : (k:ℝ) ≤ Q)
    {χ : DirichletCharacter ℂ l} {ψ : DirichletCharacter ℂ k}
    (hx : ‖value χ (testPoint Q)‖ ≤ 2/Q^12) (hy : ‖value ψ (testPoint Q)‖ ≤ 2/Q^12) :
    cross χ ψ = 1 ∨ cross χ (ψ⁻¹) = 1 := by
  by_contra! h
  have hq0 : 0 < Q := by linarith
  have h16 : 1 ≤ Q^16 := one_le_pow₀ (by linarith)
  have h1 : 1+1/(testPoint Q-1) ≤ 2*Q^16 := by
    rw [testPoint,add_sub_cancel_left,one_div,one_div,inv_inv]
    linarith
  have h2 := pair_lb_cross h.1 h.2 (test_gt hq) hl hk
  have ht : 0 < testPoint Q - 1 := by linarith [test_gt hq]
  refine h2.not_gt (lt_of_le_of_lt ?_ (show (2*Q^16)*(2/Q^12)*(2/Q^12)*Q^2 < 1 from ?_))
  · gcongr
  field_simp
  nlinarith [pow_le_pow_left₀ (by norm_num) hq 6]

variable {l k : ℕ} [NeZero l] [NeZero k] {χ : DirichletCharacter ℂ l} {ψ : DirichletCharacter ℂ k}

lemma chiPrime_inv_norm (χ : DirichletCharacter ℂ l) (N : ℕ) :
    ‖chiPrime (χ⁻¹) N‖ = ‖chiPrime χ N‖ := by
  have he : chiPrime (χ⁻¹) N = star (chiPrime χ N) := by
    rw [chiPrime,chiPrime,star_sum]
    apply sum_congr rfl
    intro p _
    have h : (χ⁻¹) p = star (χ p) := by rw [← MulChar.star_eq_inv]; rfl
    rw [h,star_mul,Complex.star_def,Complex.conj_ofReal,mul_comm]
  rw [he,norm_star]

lemma cross_agree (hl : l ≤ k) (hc : cross χ ψ = 1) {p : ℕ}
    (hp : p.Prime) (hk : k < p) : ψ p = (χ⁻¹) p := by
  have h₁ := hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (NeZero.pos l) (hl.trans_lt hk))
  have h₂ := hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (NeZero.pos k) hk)
  have h : χ p * ψ p = 1 := by
    rw [←cross_apply,hc,MulChar.one_apply ((ZMod.isUnit_iff_coprime p _).mpr (h₁.mul_right h₂))]
  have he : (χ⁻¹) p * χ p = 1 := by
    rw [←MulChar.mul_apply,inv_mul_cancel,MulChar.one_apply ((ZMod.isUnit_iff_coprime p _).mpr h₁)]
  calc
    _ = (χ⁻¹) p * χ p * ψ p := by rw [he,one_mul]
    _ = _ := by rw [mul_assoc,h,mul_one]

lemma share_term_one {p : ℕ} (hp : p.Prime) (χ : DirichletCharacter ℂ l) :
    ‖(logShare p:ℂ)*χ p‖ ≤ 1 := by
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (logShare_nn _)]
  refine (mul_le_of_le_one_right (logShare_nn _) (χ.norm_le_one _)).trans ?_
  rw [logShare,Nat.cast_sub hp.one_lt.le,Nat.cast_one,
    div_le_one (sub_pos.mpr (by exact_mod_cast hp.one_lt))]
  exact log_le_sub_one_of_pos (by exact_mod_cast hp.pos)

lemma chiPrime_compare (hl : l ≤ k) (hc : cross χ ψ = 1) (N : ℕ) :
    ‖chiPrime ψ N‖ ≤ 2*k + ‖chiPrime χ N‖ := by
  rw [←chiPrime_inv_norm χ]
  refine (norm_le_norm_sub_add ..).trans (add_le_add_left ?_ _)
  rw [chiPrime,chiPrime,←sum_sub_distrib]
  refine (norm_sum_le ..).trans (le_trans (b:=∑ p ∈ Nat.primesLE N, if p ≤ k then (2:ℝ) else 0)
    (sum_le_sum ?_) ?_)
  · intro p hp
    have ht := (Nat.mem_primesLE.mp hp).2
    split
    · linarith only [norm_sub_le ((logShare p:ℂ)*ψ p) ((logShare p:ℂ)*(χ⁻¹) p),
        share_term_one ht ψ,share_term_one ht (χ⁻¹)]
    · next he =>
        rw [cross_agree hl hc ht (lt_of_not_ge he),sub_self,norm_zero]
  · rw [←sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    have hs : (Nat.primesLE N).filter (· ≤ k) ⊆ Icc 1 k :=
      fun p hp => mem_Icc.mpr ⟨(Nat.mem_primesLE.mp (mem_filter.mp hp).1).2.pos,(mem_filter.mp hp).2⟩
    have ht := card_le_card hs
    rw [Nat.card_Icc] at ht
    gcongr
    omega
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace LabelSieve
variable {S P : Finset ℕ} {A B : Labels} {p Z : ℕ}

lemma mix_calc {s z t m b c e w : ℝ} (hz : 1 ≤ z) (hs : z+1 ≤ s)
    (ht : 0 ≤ t) (hw : 0 ≤ w)
    (hb : 2*z*|b - m| ≤ t*e) (hc : 2*|c| ≤ t*w) :
    2*z*|(1-1/s)*b-c-(1-1/s)*m| ≤ (s-1)*t*(1/s*e+w) := by
  have hz0 : 0 ≤ z := by linarith
  have hp : 0 < s := by linarith
  have hh : 0 ≤ 1-1/s := by rw [sub_nonneg,div_le_one hp];linarith
  rw [show (1-1/s)*b-c-(1-1/s)*m = (1-1/s)*(b-m)-c by ring]
  refine (mul_le_mul_of_nonneg_left (abs_sub ..) (by positivity : 0 ≤ 2*z)).trans ?_
  rw [abs_mul,abs_of_nonneg hh]
  have h1 := mul_le_mul_of_nonneg_left hb hh
  have h2 := mul_le_mul_of_nonneg_left hc hz0
  have h3 := mul_le_mul_of_nonneg_right (show z ≤ s-1 by linarith) (mul_nonneg ht hw)
  rw [show 1-1/s=(s-1)*(1/s) by field_simp] at h1 ⊢
  linarith only [h1,h2,h3]

end LabelSieve
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

noncomputable def twoFactor (p : ℕ) : ℝ :=
  p*((p-2:ℝ)^2-(p-3))/((p-1:ℝ)*(p-2)^2)

lemma twoFactor_bounds {p : ℕ} (hp : 5 ≤ p) :
    0 ≤ twoFactor p ∧ twoFactor p ≤ 1 := by
  have hl : 5 ≤ (p:ℝ) := by exact_mod_cast hp
  have hh : 0 < (p-1:ℝ)*((p:ℝ)-2)^2 := by
    have h1 : 0 < (p:ℝ)-1 := by linarith
    have h2 : 0 < (p:ℝ)-2 := by linarith
    positivity
  unfold twoFactor
  refine ⟨div_nonneg (mul_nonneg (Nat.cast_nonneg _) ?_) hh.le,(div_le_iff₀ hh).mpr ?_⟩
  · nlinarith
  · linarith

lemma twoFactor_loss {p : ℕ} (hp : 8 ≤ p) :
    twoFactor p ≤ 1 - 1/(2*(p:ℝ)^2) := by
  have hl : 8 ≤ (p:ℝ) := by exact_mod_cast hp
  have h1 : 0 < (p:ℝ)-1 := by linarith
  have h2 : 0 < (p:ℝ)-2 := by linarith
  rw [twoFactor,div_le_iff₀ (by positivity),sub_mul,one_mul,div_mul_eq_mul_div,one_mul,
    le_sub_comm,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg (p:ℝ)),
    mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α:=ℝ) p),hl]

namespace TwoResidues
variable {p : ℕ} [Fact p.Prime]

end TwoResidues
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

def twoPrimes (k : ℕ) :=
  (Nat.primesLE k).filter fun p => 5 ≤ p ∧ ¬p ∣ joint k
noncomputable def twoWeight (k : ℕ) := localWeight k * ∏ p ∈ twoPrimes k, twoFactor p
noncomputable def twoTotal (X : ℕ) := ∑ k ∈ cyclicInputs X, twoWeight k
def freeWindow (Z k : ℕ) :=
  (holeWindow Z).filter fun p => 256*Z ≤ k ∧ ¬p ∣ joint k

lemma twoPrimes_sub {Z k : ℕ} (hz : 8 ≤ Z) :
    freeWindow Z k ⊆ twoPrimes k := by
  intro p hp
  obtain ⟨hp,hl,hd⟩ := mem_filter.mp hp
  obtain ⟨h1,h2,h3⟩ := holeWindow_spec.mp hp
  exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨h2.trans hl,h3⟩,by omega,hd⟩

lemma twoProd_nn (k : ℕ) : 0 ≤ ∏ p ∈ twoPrimes k, twoFactor p :=
  prod_nonneg fun _ hp => (twoFactor_bounds (mem_filter.mp hp).2.1).1

lemma twoWeight_nn (k : ℕ) : 0 ≤ twoWeight k :=
  mul_nonneg (localWeight_nn k) (twoProd_nn _)

lemma prod_keep {S T : Finset ℕ} (hs : S ⊆ T) (ht : ∀ p ∈ T, 5 ≤ p) :
    ∏ p ∈ T, twoFactor p ≤ ∏ p ∈ S, twoFactor p := by
  rw [←prod_sdiff hs]
  apply mul_le_of_le_one_left (prod_nonneg fun p hp => (twoFactor_bounds (ht p (hs hp))).1)
  exact prod_le_one (fun p hp => (twoFactor_bounds (ht p (mem_sdiff.mp hp).1)).1)
    (fun p hp => (twoFactor_bounds (ht p (mem_sdiff.mp hp).1)).2)

lemma twoWeight_le (k : ℕ) : twoWeight k ≤ localWeight k :=
  mul_le_of_le_one_right (localWeight_nn k)
    (prod_le_one (fun _ hp => (twoFactor_bounds (mem_filter.mp hp).2.1).1)
      (fun _ hp => (twoFactor_bounds (mem_filter.mp hp).2.1).2))

lemma prod_saving {S : Finset ℕ} {U : ℕ} (hu : 1 ≤ U) (hs : ∀ p ∈ S, 8 ≤ p ∧ p ≤ U) :
    (S.card:ℝ) ≤ 4*(U:ℝ)^2 * (1-∏ p ∈ S, twoFactor p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hn ih =>
    have he := hs p (mem_insert_self ..)
    have ht : ∀ p ∈ S, 8 ≤ p ∧ p ≤ U := fun _ hi => hs _ (mem_insert_of_mem hi)
    have hp := he.1
    have hl := (twoFactor_loss hp).trans
      (sub_le_sub_left (one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
          (Nat.cast_le.mpr he.2) 2) (by norm_num))) 1)
    have hb : (S.card:ℝ) ≤ U := by
      have hi : S ⊆ Icc 1 U := fun _ h => mem_Icc.mpr ⟨by have := (ht _ h).1;omega,(ht _ h).2⟩
      simpa using (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hi))
    have hu' := Nat.one_le_cast (α:=ℝ) |>.mpr hu
    have h0 := (twoFactor_bounds (show 5 ≤ p by omega)).1
    have h1 := mul_le_mul_of_nonneg_left (ih ht) h0
    rw [card_insert_of_notMem hn,Nat.cast_add,Nat.cast_one,prod_insert hn]
    have h2 : (1:ℝ) ≤ (1-twoFactor p)*(4*(U:ℝ)^2-S.card) := by
      refine le_trans (b:=1/(2*(U:ℝ)^2)*(2*(U:ℝ)^2)) (by rw [one_div,inv_mul_cancel₀ (by positivity)]) ?_
      exact mul_le_mul (by linarith only [hl]) (by nlinarith) (by positivity) (sub_nonneg.mpr (twoFactor_bounds (show 5 ≤ p by omega)).2)
    linarith only [h1,h2]

lemma twoWeight_saving {Z : ℕ} (hz : 8 ≤ Z) (k : ℕ) :
    (freeWindow Z k).card * localWeight k ≤
      4*(256*(Z:ℝ))^2 * (localWeight k - twoWeight k) := by
  have h1 := prod_saving (by omega : 1 ≤ 256*Z) (S:=freeWindow Z k)
    (fun p h => by
      obtain ⟨hl,hu,_⟩ := holeWindow_spec.mp (mem_filter.mp h).1
      exact ⟨by omega,hu⟩)
  have h2 := prod_keep (twoPrimes_sub hz (k:=k)) (fun _ hp => (mem_filter.mp hp).2.1)
  rw [Nat.cast_mul,Nat.cast_ofNat] at h1
  refine (mul_le_mul_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_left h2 1) (by positivity))) (localWeight_nn _)).trans_eq ?_
  unfold twoWeight
  ring

noncomputable def freeCores (X Z p : ℕ) := (cyclicInputs X).filter fun k => 256*Z ≤ k ∧ ¬p ∣ joint k

lemma twoTotal_saving {Z : ℕ} (hz : 8 ≤ Z) (X : ℕ) :
    ∑ p ∈ holeWindow Z, ∑ k ∈ freeCores X Z p, localWeight k ≤
      4*(256*(Z:ℝ))^2 * (fullSum X - twoTotal X) := by
  have hh := sum_le_sum (s:=cyclicInputs X) (fun k _ => twoWeight_saving hz k)
  rw [←mul_sum,sum_sub_distrib] at hh
  refine le_trans (le_of_eq ?_) hh
  simp only [freeCores,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [←nsmul_eq_mul,←sum_const,freeWindow,sum_filter]
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

lemma core_blanket {X Z p : ℕ} (hp : p ∈ holeWindow Z) :
    clearOf X (apPrimes X p ∪ holeWindow Z) ⊆
      ((cyclicInputs X).filter (fun k => ¬p ∣ joint k)).biUnion (fun k => wideStrip (X/k) k) := by
  intro n h
  obtain ⟨hn,hh⟩ := mem_sdiff.mp h
  obtain ⟨k,hk,he⟩ := mem_biUnion.mp (show n ∈ (cyclicInputs X).biUnion
    (fun k => wideStrip (X/k) k) from (wideStrip_exact X).symm ▸ hn)
  have hd := (wideStrip_core (cyclic_mem.mp hk).2 he).2.dvd
  refine mem_biUnion.mpr ⟨k,mem_filter.mpr ⟨hk,fun hp' => hh ?_⟩,he⟩
  have hpos := (cyclic_mem.mp hk).1.1
  have ht : k ∈ costFiber X p := mem_filter.mpr ⟨hk,Nat.mem_primeFactors.mpr
    ⟨(holeWindow_spec.mp hp).2.2,hp',(Nat.mul_pos hpos (lam_pos hpos)).ne'⟩⟩
  rcases mem_union.mp (costFiber_subset X p ht) with h1|h2
  · exact mem_biUnion.mpr ⟨p,mem_union_right _ hp,mem_filter.mpr ⟨hn,(mem_filter.mp h1).2.trans hd⟩⟩
  obtain ⟨r,hr,ht⟩ := mem_biUnion.mp h2
  exact mem_biUnion.mpr ⟨r,mem_union_left _ hr,mem_filter.mpr ⟨hn,(mem_filter.mp ht).2.trans hd⟩⟩

lemma freeCore_initial {X Z p : ℕ} (hx : 0 < X)
    (h : mass (holeWindow Z) ≤ 1/4) (hp : p ∈ holeWindow Z)
    (ha : mass (apPrimes X p) ≤ 1/4) :
    Real.log X / 2 ≤ ∑ k ∈ (cyclicInputs X).filter (fun k => ¬p ∣ joint k), localWeight k := by
  have hs (r : ℕ) (hr : r ∈ apPrimes X p ∪ holeWindow Z) : 0 < r := by
    rcases mem_union.mp hr with h|h
    · exact (Nat.mem_primesLE.mp (mem_filter.mp h).1).2.pos
    exact (holeWindow_spec.mp h).2.2.pos
  refine (clearOf_mass hx hs ((mass_union_le _ _).trans (by linarith))).trans
    ((mass_mono (core_blanket hp)).trans ((mass_biUnion_le _ _).trans ?_))
  apply sum_le_sum
  intro k hk
  obtain ⟨⟨hl,hu⟩,_⟩ := cyclic_mem.mp (mem_filter.mp hk).1
  rw [wideStrip_mass _ hl,localWeight]
  exact div_le_div_of_nonneg_right
    (smooth_bounds (Nat.div_pos hu hl) _ (fun _ => Nat.prime_of_mem_primeFactors)).1
    (Nat.cast_nonneg _)
lemma localWeight_bound {k : ℕ} (hk : 0 < k) : localWeight k ≤ k := by
  have hp : 0 < joint k := Nat.mul_pos hk (lam_pos hk)
  have he : 1 ≤ ((joint k).totient:ℝ) := Nat.one_le_cast.mpr (Nat.totient_pos.mpr hp)
  rw [localWeight,div_le_iff₀ (by positivity)]
  refine (le_mul_of_one_le_right (ratio_pos (joint k)).le he).trans ?_
  rw [ratio_totient hp,joint,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (lam_le_self hk)) (by positivity)

lemma freeCores_lower {X Z p : ℕ} (hx : 0 < X)
    (h : mass (holeWindow Z) ≤ 1/4) (hp : p ∈ holeWindow Z)
    (ha : mass (apPrimes X p) ≤ 1/4)
    (hl : 4*(256*(Z:ℝ))^2 ≤ Real.log X) :
    Real.log X / 4 ≤ ∑ k ∈ freeCores X Z p, localWeight k := by
  let S := (cyclicInputs X).filter fun k => ¬p ∣ joint k
  have hs : S ⊆ freeCores X Z p ∪ Icc 1 (256*Z) := by
    intro k hk
    obtain ⟨hk,he⟩ := mem_filter.mp hk
    rcases le_total (256*Z) k with hh|hh
    · exact mem_union_left _ (mem_filter.mpr ⟨hk,hh,he⟩)
    exact mem_union_right _ (mem_Icc.mpr ⟨(cyclic_mem.mp hk).1.1,hh⟩)
  have hh := sum_le_sum_of_subset_of_nonneg hs (fun k _ _ => localWeight_nn k)
  have hhi := sum_union_inter (f:=localWeight) (s₁:=freeCores X Z p) (s₂:=Icc 1 (256*Z))
  have hhn := sum_nonneg (s:=freeCores X Z p ∩ Icc 1 (256*Z)) (fun k _ => localWeight_nn k)
  have hb : ∑ k ∈ Icc 1 (256*Z), localWeight k ≤ ∑ _ ∈ Icc 1 (256*Z), (↑(256*Z:ℕ):ℝ) :=
    sum_le_sum fun k hk => (localWeight_bound (mem_Icc.mp hk).1).trans (Nat.cast_le.mpr (mem_Icc.mp hk).2)
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,Nat.cast_mul,Nat.cast_ofNat] at hb
  have ht : Real.log X / 2 ≤ ∑ k ∈ S, localWeight k := freeCore_initial hx h hp ha
  linarith only [hh,hhi,hhn,ht,hb,hl]

lemma twoTotal_debit {X Z : ℕ} (hz : 8 ≤ Z) (hx : 0 < X)
    (h : mass (holeWindow Z) ≤ 1/4)
    (hw : (Z:ℝ) ≤ (holeWindow Z).card * Real.log Z)
    (ha : ∀ p ∈ holeWindow Z, mass (apPrimes X p) ≤ 1/4)
    (hl : 4*(256*(Z:ℝ))^2 ≤ Real.log X) :
    Real.log X ≤ 8*holePrice Z*(fullSum X - twoTotal X) := by
  have hh := sum_le_sum (s:=holeWindow Z) (fun p hp => freeCores_lower hx h hp (ha p hp) hl)
  rw [sum_const,nsmul_eq_mul] at hh
  have he := hh.trans (twoTotal_saving hz X)
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<Z)
  rw [holePrice]
  linarith only [mul_le_mul_of_nonneg_right he (log_nat_nonneg Z),
    mul_le_mul_of_nonneg_right hw (log_nat_nonneg X)]

set_option maxRecDepth 5000 in
lemma twoTotal_debit_at :
    ∀ᶠ R : ℕ in atTop, Real.log (sizeR R) ≤
      8*scalePrice R*(fullSum (sizeR R) - twoTotal (sizeR R)) := by
  filter_upwards [boost_top.eventually (eventually_ge_atTop 8),
    boost_top.eventually window_upper,boost_top.eventually window_lower,
    size_tendsto.eventually (eventually_ge_atTop 1),many_small_progressions,
    sound_level,eventually_ge_atTop (2*boostMod^2),eventually_ge_atTop (4*256^2),
    eventually_ge_atTop 1] with R hz hu hw hx ha ht hr' hr hr1
  apply twoTotal_debit hz hx hu.1 hw ha
  have he := reserve_upper hr'
  unfold reserve at he
  rw [Nat.cast_mul]
  have h1 : (1:ℝ) ≤ R := by exact_mod_cast hr1
  have h2 : (4:ℝ)*256^2 ≤ R := by exact_mod_cast hr
  linarith only [mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ)≤2*256^2),
    mul_le_mul_of_nonneg_right h2 (by positivity : (0:ℝ)≤(R:ℝ)^3),
    pow_le_pow_right₀ h1 (by decide : 4 ≤ 16),ht,pow_nonneg (Nat.cast_nonneg (α:=ℝ) R) 3]

lemma wideStrip_cap {M R : ℕ} (hr : 1 ≤ R) (hm : 0 < M)
    (hx : Real.log (sizeR R) ≤ (2:ℝ)^(5*R)) :
    fullSum (sizeR R) * (Real.log M - 40*R) ≤
      (1+Real.log (sizeR R)+Real.log M)*Real.log M := by
  let X := sizeR R
  have hx0 : 0 < X := by have := sizeR_two R;unfold X;omega
  have hs : (cyclicInputs X).biUnion (wideStrip M) ⊆ Icc 1 (X*M) := by
    intro x hx
    obtain ⟨k,hk,hs⟩ := mem_biUnion.mp hx
    obtain ⟨⟨_,hkX⟩,hc⟩ := cyclic_mem.mp hk
    exact Icc_subset_Icc le_rfl (Nat.mul_le_mul_right _ hkX) (wideStrip_core hc hs).1
  have he : mass ((cyclicInputs X).biUnion (wideStrip M)) =
      ∑ k ∈ cyclicInputs X, mass (wideStrip M k) :=
    sum_biUnion (wideStrip_disjoint X (fun _ => M))
  have ht := (mass_mono hs).trans (mass_sides (Nat.mul_pos hx0 hm)).2
  rw [he,Nat.cast_mul,Real.log_mul (by positivity) (by positivity),←add_assoc] at ht
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ht (log_nat_nonneg M))
  rw [fullSum,sum_mul,sum_mul]
  apply sum_le_sum
  intro k hk
  obtain ⟨⟨hl,hu⟩,_⟩ := cyclic_mem.mp hk
  rw [wideStrip_mass M hl,localWeight,div_mul_eq_mul_div,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine le_trans ?_ (smooth_approx hm)
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_left (localCost_le hr hl hu hx) _) (ratio_pos _).le
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

lemma fullSum_scale_calc {a b p r h L : ℝ} (ha : a ≤ 6*L) (hb : b > 0) (hp : 0 ≤ p)
    (hr : 0 < r) (hh : 0 < h) (hl : 0 ≤ L)
    (h1 : a*(h-40*r) ≤ (1+L+h)*h)
    (h2 : 480*b*p*r ≤ h) (h3 : 2*b*p*(1+h) ≤ L) :
    b*p*(a-L) ≤ L := by
  apply le_of_mul_le_mul_right _ hh
  have he := mul_le_mul_of_nonneg_left ha (show 0 ≤ 40*r by positivity)
  linarith only [mul_le_mul_of_nonneg_left h1 (show 0 ≤ b*p by positivity),
    mul_le_mul_of_nonneg_left he (show 0 ≤ b*p by positivity),
    mul_le_mul_of_nonneg_right h2 hl,mul_le_mul_of_nonneg_right h3 hh.le]

set_option maxRecDepth 5000 in
lemma fullSum_precise {b : ℝ} (hb : 0 < b) :
    ∀ᶠ R : ℕ in atTop, b*scalePrice R*(fullSum (sizeR R)-Real.log (sizeR R)) ≤
      Real.log (sizeR R) := by
  filter_upwards [fullSum_upper,price_bounds,log_size_upper,sound_level,
    eventually_ge_atTop (2*boostMod^2),eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (1000*b))]
    with R ha hp hx hl hr' hr ht
  have h1 : (1:ℝ) ≤ R := by exact_mod_cast hr
  have h2 : 1000*b ≤ (R:ℝ) := ht
  have h3 := hp.2.trans (reserve_upper hr')
  have h4 : 0 ≤ scalePrice R := zero_le_one.trans hp.1
  have hh : Real.log (smoothCap R) = (R:ℝ)^5 * Real.log 2 := by
    rw [smoothCap,Nat.cast_pow,Real.log_pow,Nat.cast_pow,Nat.cast_ofNat]
  refine fullSum_scale_calc ha hb h4 (by positivity) ?_ (log_nat_nonneg _)
    (wideStrip_cap hr (smoothCap_pos R) hx) ?_ ?_
  · rw [hh]
    exact mul_pos (by positivity) (by linarith [Real.log_two_gt_d9])
  · rw [hh]
    linarith only [mul_le_mul_of_nonneg_left h3 (show (0:ℝ)≤b*R by positivity),
      mul_le_mul_of_nonneg_right h2 (show (0:ℝ)≤(R:ℝ)^4 by positivity),
      mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (show (0:ℝ)≤(R:ℝ)^5 by positivity),
      pow_nonneg (Nat.cast_nonneg (α:=ℝ) R) 5]
  · have h5 : 1+Real.log (smoothCap R) ≤ 2*(R:ℝ)^5 := by
      rw [hh]
      nlinarith [one_le_pow₀ h1 (n:=5),Real.log_two_lt_d9]
    have h6 := log_nat_nonneg (smoothCap R)
    refine (mul_le_mul (mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2*b by positivity)) h5
      (by positivity) (by positivity)).trans ?_
    refine le_trans ?_ ((pow_le_pow_right₀ h1 (by decide : 9 ≤ 16)).trans hl)
    linarith only [mul_le_mul_of_nonneg_right (show 4*b ≤ (R:ℝ) by linarith)
      (show 0 ≤ (R:ℝ)^8 by positivity)]
theorem twoTotal_deficit :
    ∀ᶠ R : ℕ in atTop, Real.log (sizeR R) ≤
      16*scalePrice R*(Real.log (sizeR R) - twoTotal (sizeR R)) := by
  filter_upwards [fullSum_precise (by norm_num : (0:ℝ)<16),twoTotal_debit_at] with R h hd
  linarith only [h,hd]
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

structure PrimeCredit (w : ℕ → ℝ) : Prop where
  lower_bound : ∀ k, 0 ≤ w k
  upper_bound : ∀ k, w k ≤ Real.log k
  first : ∀ k, Cyclic k → (gapPrime k).Prime → FirstOutput k → w k = Real.log (gapPrime k)

noncomputable def creditSum (w : ℕ → ℝ) (X : ℕ) :=
  ∑ k ∈ cyclicInputs X, w k / k

lemma PrimeCredit.inject {w : ℕ → ℝ} (hw : PrimeCredit w) (X : ℕ) (S : Finset ℕ)
    (h : ∀ p ∈ S, ∃ k ∈ cyclicInputs X, p.Prime ∧ k < p^2 ∧ gapPrime k=p ∧ FirstOutput k) :
    ∑ p ∈ S, logShare p ≤ creditSum w X + ∑ p ∈ S, shareLoss (scale p) p := by
  choose! f hf hg using h
  have hi : Set.InjOn f (S:Set ℕ) := by
    intro p hp q hq he
    exact (hg p hp).2.2.1.symm.trans ((congrArg gapPrime he).trans (hg q hq).2.2.1)
  have hs : S.image f ⊆ cyclicInputs X := image_subset_iff.mpr hf
  have hh : ∑ p ∈ S, w (f p)/(f p:ℝ) ≤ creditSum w X := by
    have hb := sum_le_sum_of_subset_of_nonneg (f:=fun k => w k/(k:ℝ)) hs (fun k _ _ => div_nonneg (hw.lower_bound k) (by positivity))
    rw [sum_image hi] at hb
    exact hb
  refine le_trans ?_ (add_le_add_left hh _)
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro p hp
  obtain ⟨hp',hk,he,hf'⟩ := hg p hp
  rw [hw.first _ (cyclic_mem.mp (hf p hp)).2 (by rwa [he]) hf',he]
  simpa only [mangoldtWeight,he,vonMangoldt_apply_prime hp'] using witness_charge hp' hk he

lemma PrimeCredit.lower {w : ℕ → ℝ} (hw : PrimeCredit w) (hf : {n : ℕ | 1 ≤ n ∧ a n = prime n ^ 2}.Finite) :
    ∃ C : ℝ, ∀ R : ℕ, 4 ≤ sizeR R →
      Real.log (sizeR R) ≤ creditSum w (sizeR R) + C + 86*blockUnit R := by
  obtain ⟨M,hM⟩ := witness_if_finite hf
  obtain ⟨C,hC⟩ := all_shareLoss
  let T := Nat.primesLE (M+2)
  refine ⟨(∑ p ∈ T, logShare p)+3+C,fun R hx => ?_⟩
  let X := sizeR R
  let S := Nat.primesLE (X/2)
  have hh : ∑ p ∈ S \ T, logShare p ≤
      creditSum w X + ∑ p ∈ S \ T, shareLoss (scale p) p := by
    apply hw.inject
    intro p hp
    obtain ⟨hs,ht⟩ := mem_sdiff.mp hp
    obtain ⟨hX,hp⟩ := Nat.mem_primesLE.mp hs
    have hl : M+2 < p := lt_of_not_ge fun h => ht (Nat.mem_primesLE.mpr ⟨h,hp⟩)
    obtain ⟨k,hk,he⟩ := hM p (by omega) hp
    have hk' := cyclic_mem.mp (mem_filter.mp (covered_hit hp (by omega) hX hk he)).1
    have hex : ∃ j, Cyclic j ∧ gapPrime j = p := ⟨k,hk'.2,he⟩
    let j := Nat.find hex
    obtain ⟨hc,hj⟩ := Nat.find_spec hex
    have hu : j ≤ k := Nat.find_min' hex ⟨hk'.2,he⟩
    refine ⟨j,cyclic_mem.mpr ⟨⟨Nat.pos_of_ne_zero hc.sq.ne_zero,hu.trans hk'.1.2⟩,hc⟩,
      hp,hu.trans_lt hk,hj,?_⟩
    exact fun i hi hci heq => Nat.find_min hex hi ⟨hci,heq.trans hj⟩
  have hcost := hC R (S \ T) sdiff_subset
  have hi := sum_le_sum_of_subset_of_nonneg (f:=logShare)
    (inter_subset_right (s₁:=S) (s₂:=T)) (fun _ _ _ => logShare_nn _)
  change 4 ≤ X at hx
  have h1 : 0 < X/2 := by omega
  have h2 := Real.log_le_log (by positivity : (0:ℝ)<X)
    (by exact_mod_cast (show X ≤ 4*(X/2) by omega) : (X:ℝ) ≤ 4*↑(X/2:ℕ))
  rw [Real.log_mul (by norm_num) (by positivity),show (4:ℝ)=2^2 by norm_num,
    Real.log_pow,Nat.cast_ofNat] at h2
  have hs : Real.log (X/2:ℕ) - 1 ≤ ∑ p ∈ S, logShare p := logShare_sum h1
  have he : (∑ p ∈ S \ T, logShare p) + (∑ p ∈ S ∩ T, logShare p) = ∑ p ∈ S, logShare p := by
    rw [← sum_union (by rw [disjoint_left]; exact fun i h h' => (mem_sdiff.mp h).2 (mem_inter.mp h').2),sdiff_union_inter]

  linarith only [hcost,hs,hh,hi,he,h2,Real.log_two_lt_d9]
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

noncomputable def twoError (w : ℕ → ℝ) (k : ℕ) :=
  if Cyclic k then w k / k - twoWeight k else 0

lemma twoError_sum (w : ℕ → ℝ) (X : ℕ) :
    recSum (twoError w) X = creditSum w X - twoTotal X := by
  rw [creditSum,twoTotal,←sum_sub_distrib,cyclicInputs,sum_filter];rfl

lemma holePrice_factor {a b m : ℕ} (ha : 1 ≤ a) (h : m*a ≤ b) :
    (m:ℝ)*holePrice a ≤ holePrice b := by
  rcases Nat.eq_zero_or_pos m with hm|hm
  · rw [hm,Nat.cast_zero,zero_mul,holePrice]
    exact mul_nonneg (by positivity) (log_nat_nonneg b)
  have he := (Nat.le_mul_of_pos_left a hm).trans h
  have hl := Real.log_le_log (by positivity : (0:ℝ)<a) (Nat.cast_le.mpr he)
  have hc : (m:ℝ)*a ≤ b := by exact_mod_cast h
  unfold holePrice
  rw [←mul_assoc,mul_left_comm (m:ℝ)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hc (by positivity)) hl (log_nat_nonneg _) (by positivity)

set_option maxRecDepth 5000 in
lemma scalePrice_quad (m : ℕ) (hm : 0 < m) :
    ∀ᶠ R : ℕ in atTop, 688*m*scalePrice R ≤ ((R:ℝ)+1)^2 := by
  have hb := boostMod_pos
  filter_upwards [price_quad (m*boostMod) (by positivity),eventually_ge_atTop 1] with R h hr
  rw [mul_assoc (688:ℝ)]
  exact (mul_le_mul_of_nonneg_left
    (holePrice_factor (Nat.mul_pos hb hr) (mul_assoc m boostMod R).symm.le) (by norm_num)).trans h

lemma price_block_tiny :
    ∀ᶠ R : ℕ in atTop, 64*scalePrice R*(86*blockUnit R) ≤ Real.log (sizeR R) := by
  filter_upwards [scalePrice_quad 8 (by decide)] with R h
  rw [blockUnit,←mul_assoc,←mul_div_assoc,div_le_iff₀ (by positivity),mul_comm (Real.log _)]
  push_cast at h
  exact mul_le_mul_of_nonneg_right (by linarith only [h]) (log_nat_nonneg _)

theorem PrimeCredit.excess {w : ℕ → ℝ} (hw : PrimeCredit w)
    (hf : {n : ℕ | 1 ≤ n ∧ a n = prime n ^ 2}.Finite) :
    ∀ᶠ R : ℕ in atTop, Real.log (sizeR R) <
      32*scalePrice R*recSum (twoError w) (sizeR R) := by
  obtain ⟨C,hC⟩ := hw.lower hf
  filter_upwards [twoTotal_deficit,price_bounds,price_block_tiny,bias_gap (16*C),
    size_tendsto.eventually (eventually_ge_atTop 4)] with R hd hp hh he hx
  rw [twoError_sum]
  have h0 := zero_le_one.trans hp.1
  linarith only [hd,hh,he,mul_le_mul_of_nonneg_left (hC R hx) h0]

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

noncomputable def halfIncrease (f : ℕ → ℝ) (x : ℕ) :=
  rawSum f x - rawSum f (x/2)

lemma rawSum_abs (f : ℕ → ℝ) {x N : ℕ} (hx : x ≤ N) :
    |rawSum f x| ≤ recSum (fun k => |f k|) N * N := by
  rw [rawSum,recSum]
  refine (abs_sum_le_sum_abs ..).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (sum_le_sum_of_subset_of_nonneg
      (Icc_subset_Icc (show 1 ≤ (1:ℕ) by omega) hx) (fun k _ _ => abs_nonneg (f k))) (Nat.cast_nonneg _)))
  rw [sum_mul]
  apply sum_le_sum
  intro k hk
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) k)]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ((mem_Icc.mp hk).2.trans hx)) (abs_nonneg _)

lemma rawSum_half {f : ℕ → ℝ} {N X : ℕ} {δ : ℝ} (hd : 0 ≤ δ)
    (h : ∀ x : ℕ, N < x → x ≤ X → halfIncrease f x ≤ δ*x) :
    ∀ x ≤ X, rawSum f x ≤ recSum (fun k => |f k|) N * N + 2*δ*x := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro hx
    rcases le_or_gt x N with hn|hn
    · exact (le_abs_self _).trans ((rawSum_abs f hn).trans (le_add_of_nonneg_right (by positivity)))
    have hh := ih (x/2) (by omega) (by omega)
    have he := h x hn hx
    have ht : (2:ℝ)*↑(x/2:ℕ) ≤ x := by exact_mod_cast Nat.mul_div_le x 2
    unfold halfIncrease at he
    linarith only [hh,he,mul_le_mul_of_nonneg_left ht hd]

lemma partial_step_upper {f : ℕ → ℝ} {x : ℕ} {B δ : ℝ} (hx : 1 ≤ x)
    (h : rawSum f x ≤ B+δ*x) :
    partialRem f (x+1) + B/↑(x+1:ℕ) ≤
      partialRem f x + B/x + δ*(1/↑(x+1:ℕ)) := by
  rw [partial_step f hx]
  have hh := div_le_div_of_nonneg_right h (show (0:ℝ) ≤ x*↑(x+1:ℕ) by positivity)
  refine (add_le_add (add_le_add le_rfl hh) le_rfl).trans_eq ?_
  push_cast
  field_simp
  <;> ring

lemma partial_early (f : ℕ → ℝ) {N : ℕ} (hn : 1 ≤ N) :
    partialRem f N + recSum (fun k => |f k|) N * N / N ≤ 3*recSum (fun k => |f k|) N := by
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr hn
  have he : recSum f N ≤ recSum (fun k => |f k|) N :=
    sum_le_sum fun k _ => le_abs_self _
  have hl := (neg_le_abs _).trans (rawSum_abs f (le_refl N))
  have hu := (div_le_iff₀ hp).mpr hl
  rw [neg_div] at hu
  rw [partialRem,mul_div_cancel_right₀ _ hp.ne']
  linarith only [he,hu]

lemma half_to_rec {f : ℕ → ℝ} {N X : ℕ} {δ : ℝ} (hn : 1 ≤ N) (hx : N ≤ X)
    (hd : 0 ≤ δ) (h : ∀ x : ℕ, N < x → x ≤ X → halfIncrease f x ≤ δ*x) :
    recSum f X ≤ 3*recSum (fun k => |f k|) N + 2*δ*(2+Real.log X) := by
  let E := recSum (fun k => |f k|) N
  have hr := rawSum_half hd h
  have hb (x : ℕ) (hl : N ≤ x) (hu : x ≤ X) :
      partialRem f x + E*N/x ≤ 3*E + 2*δ*mass (Icc 1 x) := by
    induction x,hl using Nat.le_induction with
    | base => exact (partial_early f hn).trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (mass_nonneg _)))
    | succ x hl ih =>
      have ht := partial_step_upper (hn.trans hl) (hr x (by omega))
      have hm : mass (Icc 1 (x+1)) = mass (Icc 1 x) + 1/↑(x+1:ℕ) := by
        rw [mass,mass,sum_Icc_succ_top (by omega)]
      rw [hm]
      specialize ih (by omega)
      change partialRem f _ + E*N/_ ≤ partialRem f _ + E*N/_ + _ at ht
      linarith only [ht,ih]
  have hp : 0 < X := by omega
  have he := hb X hx le_rfl
  have ht : rawSum f X / X ≤ E*N/X + 2*δ := by
    rw [div_le_iff₀ (by positivity),add_mul,div_mul_cancel₀ _ (by positivity)]
    exact hr _ le_rfl
  rw [partialRem] at he
  change recSum f X ≤ 3*E + _
  linarith only [he,ht,mul_le_mul_of_nonneg_left (mass_sides hp).2 hd]
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

lemma PrimeCredit.abs_error {w : ℕ → ℝ} (hw : PrimeCredit w) {N : ℕ} (hn : 0 < N) :
    recSum (fun k => |twoError w k|) N ≤ Real.log N * (1+Real.log N) + fullSum N := by
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (mass_sides hn).2 (log_nat_nonneg _)) le_rfl)
  rw [recSum,mass,fullSum,cyclicInputs,sum_filter,mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro k hk
  obtain ⟨hl,hu⟩ := mem_Icc.mp hk
  have hlog := log_nat_nonneg N
  unfold twoError
  split
  · refine (abs_sub ..).trans ?_
    rw [abs_of_nonneg (div_nonneg (hw.lower_bound k) (by positivity)),abs_of_nonneg (twoWeight_nn k),
      ←mul_div_assoc,mul_one]
    exact add_le_add (div_le_div_of_nonneg_right
      ((hw.upper_bound k).trans (Real.log_le_log (by positivity) (Nat.cast_le.mpr hu))) (by positivity))
      (twoWeight_le k)
  · rw [abs_zero]
    positivity

lemma natQuarter_top : Tendsto (fun n : ℕ => n/4) atTop atTop := by
  refine tendsto_atTop.2 fun N => ?_
  filter_upwards [eventually_ge_atTop (4*N)] with n h
  omega

lemma PrimeCredit.early {w : ℕ → ℝ} (hw : PrimeCredit w) :
    ∀ᶠ R : ℕ in atTop, recSum (fun k => |twoError w k|) (sizeR (R/4)) ≤ (2:ℝ)^(3*R) := by
  filter_upwards [natQuarter_top.eventually fullSum_upper,natQuarter_top.eventually log_size_upper,
    eventually_ge_atTop 8] with R h hl hr
  let N := sizeR (R/4)
  have hn := sizeR_two (R/4)
  have he : 1 ≤ Real.log N := (one_le_pow₀ (by norm_num : (1:ℝ)≤2)).trans (log_size_low _)
  have hh : Real.log N * (1+Real.log N) + fullSum N ≤ 8 * Real.log N ^ 2 := by
    change fullSum N ≤ 6*Real.log N at h
    nlinarith
  refine (hw.abs_error (N:=N) (by unfold N;omega)).trans (hh.trans ?_)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (log_nat_nonneg _) hl 2)
    (by norm_num : (0:ℝ) ≤ 8)).trans ?_
  rw [show (8:ℝ)=2^3 by norm_num,←pow_mul,←pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)
lemma early_product :
    ∀ᶠ R : ℕ in atTop, 192*scalePrice R*(2:ℝ)^(3*R) ≤ Real.log (sizeR R) := by
  filter_upwards [price_bounds,eventually_ge_atTop (2*boostMod^2),
    (isLittleO_pow_const_const_pow_of_one_lt (R:=ℝ) 3 (by norm_num : (1:ℝ)<2)).bound
      (by norm_num : (0:ℝ)<1/192)] with R hp hr h
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)] at h
  refine le_trans ?_ (log_size_low _)
  have he : 192*scalePrice R ≤ (2:ℝ)^R := by linarith only [h,hp.2.trans (reserve_upper hr)]
  refine (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (2:ℝ)^(3*R))).trans ?_
  rw [←pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

theorem PrimeCredit.local_excess {w : ℕ → ℝ} (hw : PrimeCredit w)
    (hf : {n : ℕ | 1 ≤ n ∧ a n = prime n ^ 2}.Finite) :
    ∀ᶠ R : ℕ in atTop, ∃ x : ℕ, sizeR (R/4) < x ∧ x ≤ sizeR R ∧
      (x:ℝ) < 512*scalePrice R*halfIncrease (twoError w) x := by
  filter_upwards [hw.excess hf,hw.early,early_product,price_bounds,
    log_size_top.eventually (eventually_ge_atTop 2)] with R he ha hh hp hl
  by_contra! hn
  let N := sizeR (R/4)
  let X := sizeR R
  let d := 1/(512*scalePrice R)
  have hp0 : 0 < scalePrice R := zero_lt_one.trans_le hp.1
  have hd : 0 < d := by unfold d;positivity
  have hs : 1 ≤ N := le_trans (by decide : 1 ≤ 2) (sizeR_two _)
  have hx : N ≤ X := size_mono (Nat.div_le_self ..)
  have ht (x : ℕ) (hx : N < x) (hu : x ≤ X) : halfIncrease (twoError w) x ≤ d*x := by
    rw [show d=1/(512*scalePrice R) from rfl,div_mul_eq_mul_div,one_mul,
      le_div_iff₀ (by positivity),mul_comm]
    exact hn x hx hu
  have hb := half_to_rec hs hx hd.le ht
  have hc : 512*scalePrice R*d = 1 := by unfold d;field_simp
  change 2 ≤ Real.log X at hl
  have hj := mul_le_mul_of_nonneg_left ha hp0.le
  change Real.log X < 32*scalePrice R*recSum (twoError w) X at he
  change 192*scalePrice R*(2:ℝ)^(3*R) ≤ Real.log X at hh
  linarith only [he,hh,hj,mul_le_mul_of_nonneg_left hb hp0.le,hl,
    congrArg (fun z : ℝ => z*(2+Real.log X)) hc]

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

noncomputable def firstLog (k : ℕ) :=
  if Cyclic k ∧ (gapPrime k).Prime ∧ FirstOutput k then Real.log (gapPrime k) else 0

lemma firstLog_credit : PrimeCredit firstLog where
  lower_bound k := by unfold firstLog; split; exact log_nat_nonneg _; exact le_rfl
  upper_bound k := by
    unfold firstLog
    split
    next h => exact Real.log_le_log (Nat.cast_pos.mpr h.2.1.pos) (Nat.cast_le.mpr (gapPrime_le k))
    next => exact log_nat_nonneg _
  first k hc hp hf := if_pos ⟨hc,hp,hf⟩

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

def eighthSize (R : ℕ) := sizeR (R/8)

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

open DirichletCharacter
variable {d e T U : ℕ} [NeZero d] [NeZero e]
  {χ : DirichletCharacter ℂ d} {ψ : DirichletCharacter ℂ e}

def ExcessChar (T : ℕ) (χ : DirichletCharacter ℂ d) : Prop :=
  χ ≠ 1 ∧ ∃ N : ℕ, 2 ≤ N ∧ (T:ℝ)^40 < ‖chiPrime χ N‖
def ExcessMod (T d : ℕ) : Prop :=
  0 < d ∧ d ≤ T ∧ ∃ χ : DirichletCharacter ℂ d, χ ≠ 1 ∧ ∃ N : ℕ, 2 ≤ N ∧ (T:ℝ)^40 < ‖chiPrime χ N‖
def UniformMod (T : ℕ) := ¬∃ d, ExcessMod T d

omit [NeZero d] in
lemma ExcessMod.down (h : ExcessMod U d) (hT : T ≤ U) (hd : d ≤ T) : ExcessMod T d := by
  obtain ⟨hp,_,χ,hχ,N,hN,hb⟩ := h
  exact ⟨hp,hd,χ,hχ,N,hN,(pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hT) _).trans_lt hb⟩

lemma ExcessChar.small (h : ExcessChar T χ) (hd : d ≤ T)
    (ht : 10 ≤ (T:ℝ)) (ha : ∑' n : ℕ, primeErr n ≤ T) :
    ‖LFunction χ 1‖ ≤ 1/(T:ℝ)^30 := by
  obtain ⟨hχ,N,hN,hb⟩ := h
  have ht0 : (0:ℝ) < T := by linarith
  have ht1 : 1 ≤ (T:ℝ) := by linarith
  by_contra! hh
  have he := (chiBound_upper χ).trans ((div_le_div_of_nonneg_right
    (by gcongr : 20*(d:ℝ) ≤ 20*T) (norm_nonneg _)).trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hh.le))
  rw [one_div,div_inv_eq_mul] at he
  have hu := hb.trans_le (chiPrime_bound hχ hN)
  have h1 : (100:ℝ) ≤ (T:ℝ)^9 :=
    (show (100:ℝ) ≤ (T:ℝ)^2 by nlinarith).trans (pow_le_pow_right₀ ht1 (by decide))
  linarith only [hu,he,ha,mul_le_mul_of_nonneg_right h1
    (by positivity : (0:ℝ) ≤ (T:ℝ)^31),le_self_pow₀ ht1 (by decide : 31 ≠ 0),ht]

lemma ExcessChar.test (h : ExcessChar T χ) (hd : d ≤ T)
    (ht : 10 ≤ (T:ℝ)) (ha : ∑' n : ℕ, primeErr n ≤ T)
    (hl : T ≤ U) (hk : (U:ℝ) ≤ (T:ℝ)^2) :
    ‖value χ (testPoint U)‖ ≤ 2/(U:ℝ)^12 := by
  have hU : 0 < U := lt_of_lt_of_le (NeZero.pos d) (hd.trans hl)
  have he : (T:ℝ) ≤ U := Nat.cast_le.mpr hl
  apply test_bound_small h.1 (by linarith) (Nat.cast_le.mpr (hd.trans hl))
  refine (h.small hd ht ha).trans (one_div_le_one_div_of_le (by positivity) ?_)
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hk 12).trans (by
    rw [←pow_mul];exact pow_le_pow_right₀ (by linarith) (by decide))

lemma ExcessChar.move (h : ExcessChar T χ) (h' : ExcessChar U ψ)
    (hd : d ≤ T) (he : e ≤ U) (hde : d ≤ e)
    (ht : 10 ≤ (T:ℝ)) (ha : ∑' n : ℕ, primeErr n ≤ T)
    (hl : T ≤ U) (hk : (U:ℝ) ≤ (T:ℝ)^2) (N : ℕ) :
    ‖chiPrime ψ N‖ ≤ 2*(U:ℝ) + ‖chiPrime χ N‖ := by
  have hu : (T:ℝ) ≤ U := Nat.cast_le.mpr hl
  have hx := h.test hd ht ha hl hk
  have hy := h'.test he (ht.trans hu) (ha.trans hu) le_rfl
    (le_self_pow₀ (by linarith) (by decide))
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr he)
    (by norm_num : (0:ℝ)≤2)) le_rfl)
  rcases cross_one_of_small (by linarith) (Nat.cast_le.mpr (hd.trans hl))
    (Nat.cast_le.mpr he) hx hy with hc|hc
  · exact chiPrime_compare hde hc _
  · rw [←chiPrime_inv_norm ψ]
    exact chiPrime_compare hde hc _

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

open DirichletCharacter
def ModFailure (T : ℕ) (C : ℝ) : Prop :=
  ∃ d : ℕ, 0 < d ∧ d ≤ T ∧ (∀ e, ExcessMod T e → d ≤ e) ∧
    ∃ χ : DirichletCharacter ℂ d, (χ ≠ 1 ∧ ∃ N : ℕ, 2 ≤ N ∧ (T:ℝ)^40 < ‖chiPrime χ N‖) ∧
      ∀ N : ℕ, 2 ≤ N → ‖chiPrime χ N‖ ≤ C + 2*(T:ℝ)^2

lemma UniformMod.failure {T : ℕ} (h : ¬ UniformMod T) :
    ∃ d, ExcessMod T d ∧ ∀ e, ExcessMod T e → d ≤ e := by
  have hh : ∃ d, ExcessMod T d := not_not.mp h
  exact ⟨Nat.find hh,Nat.find_spec hh,fun _ => Nat.find_min' hh⟩

lemma ModFailure.begin {T : ℕ} (h : ¬ UniformMod T) : ∃ C : ℝ, ModFailure T C := by
  obtain ⟨d,⟨hd,hu,χ,hχ,hx⟩,hm⟩ := UniformMod.failure h
  have : NeZero d := ⟨hd.ne'⟩
  exact ⟨(∑' n : ℕ, primeErr n) + chiBound χ,d,hd,hu,hm,χ,⟨hχ,hx⟩,fun N hn =>
    (chiPrime_bound hχ hn).trans (le_add_of_nonneg_right (by positivity))⟩

lemma ModFailure.advance {T U : ℕ} {C : ℝ} (h : ModFailure T C) (hf : ¬ UniformMod U)
    (ht : 10 ≤ (T:ℝ)) (ha : ∑' n : ℕ, primeErr n ≤ T)
    (hl : T < U) (hk : (U:ℝ) ≤ (T:ℝ)^2) : ModFailure U C := by
  obtain ⟨d,hd,hdT,hm,χ,hχ,hb⟩ := h
  obtain ⟨e,he,he'⟩ := UniformMod.failure hf
  haveI : NeZero d := ⟨hd.ne'⟩
  have hde : d ≤ e := by
    rcases le_total e T with hh|hh
    · exact hm e (he.down hl.le hh)
    exact hdT.trans hh
  obtain ⟨he,heU,ψ,hψ⟩ := he
  haveI : NeZero e := ⟨he.ne'⟩
  refine ⟨e,he,heU,he',ψ,hψ,fun N hn => ?_⟩
  have he := ExcessChar.move (χ:=χ) (ψ:=ψ) hχ hψ hdT heU hde ht ha hl.le hk N
  have hh : (T:ℝ)+1 ≤ U := by exact_mod_cast (show T+1 ≤ U from hl)
  linarith only [he,hb N hn,hh,ht,mul_le_mul_of_nonneg_right hh (show 0 ≤ (T:ℝ)+U by positivity)]

lemma ModFailure.absurd {T : ℕ} {C : ℝ} (h : ModFailure T C)
    (ht : 10 ≤ (T:ℝ)) (hc : C ≤ T) : False := by
  obtain ⟨d,_,_,_,χ,⟨_,N,hn,hx⟩,hb⟩ := h
  have hh := pow_le_pow_right₀ (show (1:ℝ) ≤ T by linarith) (by decide : 3 ≤ 40)
  linarith only [ht,hc,hh,hx,hb N hn,
    mul_le_mul_of_nonneg_right ht (sq_nonneg (T:ℝ)),le_self_pow₀
      (by linarith : 1 ≤ (T:ℝ)) (by decide : 2 ≠ 0)]

theorem uniformMod_often {f : ℕ → ℕ} (hf : Tendsto f atTop atTop)
    (hs : ∀ᶠ n : ℕ in atTop, f n < f (n+1) ∧ f (n+1) ≤ f n ^ 2) :
    ∃ᶠ n : ℕ in atTop, UniformMod (f n) := by
  by_contra hn
  rw [not_frequently] at hn
  have ht := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp hf
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hn.and (hs.and ((ht.eventually
    (eventually_ge_atTop 10)).and (ht.eventually (eventually_ge_atTop (∑' n : ℕ, primeErr n))))))
  obtain ⟨C,hC⟩ := ModFailure.begin (hN N le_rfl).1
  have hh (n : ℕ) (hn : N ≤ n) : ModFailure (f n) C := by
    induction n,hn using Nat.le_induction with
    | base => exact hC
    | succ n hn ih =>
      obtain ⟨_,⟨ha,hb⟩,hc,hd⟩ := hN n hn
      exact ih.advance (hN (n+1) (by omega)).1 hc hd ha (by exact_mod_cast hb)
  obtain ⟨n,hn,hc⟩ := ((eventually_ge_atTop N).and (ht.eventually (eventually_ge_atTop C))).exists
  exact (hh n hn).absurd (hN n hn).2.2.1 hc

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

lemma log_abel_precision {W : ℕ} (hw : 2 ≤ W) {H r : ℕ → ℂ} {C B : ℝ}
    (h : ∀ n : ℕ, 2 ≤ n → ‖H n‖ ≤ C)
    (hs : ∀ n : ℕ, H (n+1) - H n = (r (n+1) - r n) * (Real.log (n+1:ℕ):ℂ))
     (hr : r W = 0) (hc : 2*C ≤ B*Real.log W) :
    ∀ n : ℕ, W ≤ n → ‖r n‖ ≤ B := by
  let u (n : ℕ) := r n * (Real.log n:ℂ) - H n
  have he (n : ℕ) (hn : 2 ≤ n) (hh : ‖u n‖ + C ≤ B * Real.log n) : ‖r n‖ ≤ B := by
    have hl := Real.log_pos (by exact_mod_cast hn : (1:ℝ)<n)
    apply le_of_mul_le_mul_right _ hl
    refine le_trans ?_ ((add_le_add le_rfl (h n hn)).trans hh)
    have hx := norm_le_norm_sub_add (r n * (Real.log n:ℂ)) (H n)
    rwa [norm_mul,Complex.norm_real,Real.norm_of_nonneg hl.le] at hx
  intro n hn
  refine he n (hw.trans hn) ?_
  induction n, hn using Nat.le_induction with
  | base =>
    unfold u
    rw [hr,zero_mul,zero_sub,norm_neg]
    linarith only [hc,h W hw]
  | succ n hn ih =>
    have hh : u (n+1) = u n + r n * (↑(Real.log (n+1:ℕ) - Real.log n:ℝ):ℂ) := by
      unfold u
      rw [Complex.ofReal_sub]
      linear_combination -(hs n)
    have h1 := sub_nonneg.mpr (log_nat_step n)
    have h2 := mul_le_mul_of_nonneg_right (he n (hw.trans hn) ih) h1
    have h3 := norm_add_le (u n) (r n * (↑(Real.log (n+1:ℕ) - Real.log n:ℝ):ℂ))
    rw [←hh,norm_mul,Complex.norm_real,Real.norm_of_nonneg h1] at h3
    linarith only [ih,h2,h3]

open DirichletCharacter
variable {D T : ℕ} [NeZero D] {χ : DirichletCharacter ℂ D}
lemma chiPLog_charge (χ : DirichletCharacter ℂ D) (N : ℕ) :
    ‖chiPLog χ N‖ ≤ (∑' n : ℕ, primeErr n) + ‖chiPrime χ N‖ := by
  refine (norm_le_norm_sub_add _ (chiPrime χ N)).trans (add_le_add ?_ le_rfl)
  rw [chiPLog,chiPrime,←sum_sub_distrib]
  refine (norm_sum_le ..).trans (le_trans ?_ (primeErr_summable.sum_le_tsum (Nat.primesLE N)
    (fun _ _ => primeErr_nn _)))
  apply sum_le_sum
  intro p hp
  have hpr := (Nat.mem_primesLE.mp hp).2
  rw [←sub_mul,←Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm,
    primeErr,if_pos hpr,zero_div,add_zero]
  exact (mul_le_of_le_one_right (abs_nonneg _) (χ.norm_le_one _)).trans (share_abs hpr)

lemma UniformMod.prime_bound (ht : UniformMod T) (hd : D ≤ T) (hχ : χ ≠ 1)
    {n : ℕ} (hn : 2 ≤ n) : ‖chiPrime χ n‖ ≤ (T:ℝ)^40 :=
  le_of_not_gt fun hh => ht ⟨D,NeZero.pos D,hd,χ,hχ,n,hn,hh⟩

lemma UniformMod.recip_bound (ht : UniformMod T) (hd : D ≤ T) (hχ : χ ≠ 1)
    {U V : ℕ} (hu : 2 ≤ U) (hv : U ≤ V) {B : ℝ}
    (hb : 2*((∑' n : ℕ, primeErr n) + (T:ℝ)^40) ≤ B*Real.log U) :
    ‖chiRec χ V - chiRec χ U‖ ≤ B := by
  refine log_abel_precision hu (r:=fun n => chiRec χ n - chiRec χ U) (H:=chiPLog χ)
    (fun n hn => (chiPLog_charge χ n).trans
      (add_le_add le_rfl (ht.prime_bound hd hχ hn))) ?_ (sub_self _) hb V hv
  intro n
  rw [chiRec_step,sub_sub_sub_cancel_right]

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

open DirichletCharacter
variable {D U V : ℕ} [NeZero D]
noncomputable def primeClass (U V : ℕ) (a : (ZMod D)ˣ) :=
  (primeSlice U V).filter fun p : ℕ => (p : ZMod D) = a

noncomputable def classSum (U V : ℕ) (a : (ZMod D)ˣ) (χ : DirichletCharacter ℂ D) :=
  (chiRec χ V - chiRec χ U) * χ (↑(a⁻¹) : ZMod D)

lemma classSum_all (hu : U ≤ V) (a : (ZMod D)ˣ) :
    (∑ χ : DirichletCharacter ℂ D, classSum U V a χ) =
      (D.totient:ℂ) * ↑(mass (primeClass U V a)) := by
  have he (χ : DirichletCharacter ℂ D) : chiRec χ V - chiRec χ U =
      ∑ p ∈ primeSlice U V, (recip12 p:ℂ)*χ p := by
    rw [primeSlice,sum_sdiff_eq_sub (Nat.primesLE_mono hu)]
    rfl
  simp only [classSum,he,sum_mul]
  rw [sum_comm,primeClass,mass,Complex.ofReal_sum,mul_sum,sum_filter]
  apply sum_congr rfl
  intro p hp
  simp only [mul_assoc,←map_mul]
  rw [←mul_sum,DirichletCharacter.sum_characters_eq]
  simp only [Units.mul_inv_eq_one]
  unfold recip12
  split <;> ring

lemma classSum_main (hd : D ≤ U) (hu : U ≤ V) (a : (ZMod D)ˣ) :
    classSum U V a 1 = (mass (primeSlice U V):ℂ) := by
  let χ : DirichletCharacter ℂ D := 1
  have he : chiRec χ V - chiRec χ U =
      ∑ p ∈ primeSlice U V, (recip12 p:ℂ)*χ p := by
    rw [primeSlice,sum_sdiff_eq_sub (Nat.primesLE_mono hu)]
    rfl
  have ha : χ (↑(a⁻¹) : ZMod D) = 1 := MulChar.one_apply (a⁻¹).isUnit
  change (chiRec χ V - chiRec χ U) * χ _ = _
  rw [he,ha,mul_one,mass,Complex.ofReal_sum]
  apply sum_congr rfl
  intro p hp
  obtain ⟨hl,_,hp⟩ := mem_primeSlice.mp hp
  have hc := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (NeZero.pos D) (hd.trans_lt hl))
  have hh : χ p = 1 := MulChar.one_apply ((ZMod.isUnit_iff_coprime p D).mpr hc)
  rw [hh,mul_one]
  rfl

open DirichletCharacter
variable {D U V T : ℕ} [NeZero D]

lemma UniformMod.primeClass_bound (ht : UniformMod T) (hd : D ≤ T) (hl : D ≤ U)
    (hu : 2 ≤ U) (hv : U ≤ V) {B : ℝ} (hb0 : 0 ≤ B)
    (hb : 2*((∑' n : ℕ, primeErr n) + (T:ℝ)^40) ≤ B*Real.log U)
    (a : (ZMod D)ˣ) :
    |mass (primeClass U V a) - mass (primeSlice U V)/(D.totient:ℝ)| ≤ B := by
  let S := univ.erase (1 : DirichletCharacter ℂ D)
  have he : ‖∑ χ ∈ S, classSum U V a χ‖ ≤ D.totient*B := by
    refine (norm_sum_le ..).trans ?_
    refine (sum_le_sum (g:=fun _ => B) ?_).trans ?_
    · intro χ hχ
      rw [classSum,norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)).trans
        (ht.recip_bound hd (mem_erase.mp hχ).1 hu hv hb)
    rw [sum_const,nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) hb0
    refine (card_le_card (erase_subset _ _)).trans_eq ?_
    rw [card_univ,←Nat.card_eq_fintype_card,card_eq_totient_of_hasEnoughRootsOfUnity]
  unfold S at he
  rw [sum_erase_eq_sub (mem_univ _),classSum_all hv,classSum_main hl hv,
    ←Complex.ofReal_natCast,←Complex.ofReal_mul,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at he
  have hp : (0:ℝ)<D.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos D))
  apply le_of_mul_le_mul_left _ hp
  rw [←abs_of_pos hp,←abs_mul,abs_of_pos hp,mul_sub,mul_div_cancel₀ _ hp.ne']
  exact he

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

variable {D d U V T : ℕ} [NeZero D]

lemma class_crt (h : D.Coprime d) (a : (ZMod D)ˣ) :
    ∃ b : (ZMod (D*d))ˣ, ∀ p : ℕ,
      (p:ZMod (D*d)) = b ↔ (p:ZMod D) = a ∧ (p:ZMod d) = 1 := by
  let e := ZMod.chineseRemainder h
  let b := (Units.mapEquiv e.toMulEquiv).symm (MulEquiv.prodUnits.symm (a,1))
  have hb : e b.val = (a.val,1) := by
    change ((Units.mapEquiv e.toMulEquiv) b).val = _
    rw [show (Units.mapEquiv e.toMulEquiv) b = _ from
      (Units.mapEquiv e.toMulEquiv).apply_symm_apply _]
    rfl
  refine ⟨b,fun p => ?_⟩
  rw [←e.injective.eq_iff,hb,map_natCast,Prod.mk.injEq]
  rfl

lemma primeClass_crt (h : D.Coprime d) (a : (ZMod D)ˣ) :
    ∃ b : (ZMod (D*d))ˣ, (primeClass U V a).filter (fun p => d ∣ p-1) = primeClass U V b := by
  obtain ⟨b,hb⟩ := class_crt h a
  refine ⟨b,?_⟩
  ext p
  simp only [primeClass,mem_filter,hb,and_assoc]
  by_cases hp : p ∈ primeSlice U V
  · have h := (mem_primeSlice.mp hp).2.2
    rw [←Nat.modEq_iff_dvd' h.one_lt.le,←ZMod.natCast_eq_natCast_iff,Nat.cast_one]
    simp [eq_comm]
  simp [hp]

lemma primeClass_one (U V d : ℕ) :
    (primeSlice U V).filter (fun p => d ∣ p-1) = primeClass U V (1:(ZMod d)ˣ) := by
  ext p
  rw [primeClass,mem_filter,mem_filter,Units.val_one]
  by_cases hp : p ∈ primeSlice U V
  · have h := (mem_primeSlice.mp hp).2.2
    rw [←Nat.modEq_iff_dvd' h.one_lt.le,←ZMod.natCast_eq_natCast_iff,Nat.cast_one]
    simp [eq_comm]
  simp [hp]

noncomputable def rowDev (D d : ℕ) (S A : Finset ℕ) :=
  mass (A.filter (fun q => d ∣ q-1)) - mass (S.filter (fun q => d ∣ q-1))/D.totient

lemma UniformMod.rowDev_small (ht : UniformMod T) (h : D.Coprime d)
    (hd : 0 < d) (hT : D*d ≤ T) (hl : T ≤ U)
    (hu : 2 ≤ U) (hv : U ≤ V) {B : ℝ} (hb0 : 0 ≤ B)
    (hb : 2*((∑' n : ℕ, primeErr n) + (T:ℝ)^40) ≤ B*Real.log U)
    (a : (ZMod D)ˣ) :
    |rowDev D d (primeSlice U V) (primeClass U V a)| ≤ 2*B := by
  obtain ⟨b,hb'⟩ := primeClass_crt (U:=U) (V:=V) h a
  have : NeZero d := ⟨hd.ne'⟩
  have he := ht.primeClass_bound hT (hT.trans hl) hu hv hb0 hb b
  have hdT := (Nat.le_mul_of_pos_left d (NeZero.pos D)).trans hT
  have hh := ht.primeClass_bound hdT (hdT.trans hl) hu hv hb0 hb (1:(ZMod d)ˣ)
  rw [Nat.totient_mul h,Nat.cast_mul,mul_comm (D.totient:ℝ),←div_div] at he
  rw [rowDev,hb',primeClass_one]
  have hp := Nat.one_le_cast (α:=ℝ) |>.mpr (Nat.totient_pos.mpr (NeZero.pos D))
  have hn := div_le_self hb0 hp
  have h1 := div_le_div_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) D.totient)
  rw [←abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) D.totient),←abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) D.totient),sub_div] at h1
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp he).1,(abs_le.mp he).2,(abs_le.mp h1).1,(abs_le.mp h1).2,hn]

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

noncomputable def rowCoeff (f : ℕ → ℝ) (d : ℕ) :=
  ∑ x ∈ d.divisorsAntidiagonal, (moebius x.1:ℝ)*f x.2

lemma rowCoeff_bound {f : ℕ → ℝ} (hf : ∀ n, |f n| ≤ 1) (d : ℕ) :
    |rowCoeff f d| ≤ d.divisors.card := by
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine (sum_le_sum (g:=fun _ => (1:ℝ)) (fun i _ => ?_)).trans_eq ?_
  · rw [abs_mul]
    exact mul_le_one₀ (mobOne_bound _) (abs_nonneg _) (hf _)
  rw [sum_const,nsmul_eq_mul,mul_one,←Nat.map_div_right_divisors,card_map]

lemma rowCoeff_gcd (f : ℕ → ℝ) {L : ℕ} (hl : 0 < L) (n : ℕ) :
    f (L.gcd n) = ∑ d ∈ L.divisors, if d ∣ n then rowCoeff f d else 0 := by
  have hh : L.gcd n ≠ 0 := (Nat.gcd_pos_of_pos_left n hl).ne'
  have he : (L.divisors.filter (· ∣ n)) = (L.gcd n).divisors := by
    ext d
    simp [Nat.mem_divisors,Nat.dvd_gcd_iff,hl.ne',hh]
  rw [←sum_filter,he]
  exact ((sum_eq_iff_sum_mul_moebius_eq (f:=rowCoeff f) (g:=f)).mpr
    (fun _ _ => rfl) _ (Nat.pos_of_ne_zero hh)).symm

noncomputable def rowAverage (f : ℕ → ℝ) (L : ℕ) (S : Finset ℕ) :=
  ∑ q ∈ S, f (L.gcd (q-1))/q

lemma rowAverage_expand (f : ℕ → ℝ) {L : ℕ} (hl : 0 < L) (S : Finset ℕ) :
    rowAverage f L S = ∑ d ∈ L.divisors, rowCoeff f d * mass (S.filter (fun q => d ∣ q-1)) := by
  unfold rowAverage
  simp only [rowCoeff_gcd f hl,Finset.sum_div]
  rw [sum_comm]
  simp only [mass,mul_sum,sum_filter,ite_div,zero_div,mul_ite,mul_zero,←mul_div_assoc,mul_one]

lemma rowDev_expand (f : ℕ → ℝ) {L : ℕ} (hl : 0 < L) (D : ℕ) (S A : Finset ℕ) :
    rowAverage f L A - rowAverage f L S / D.totient =
      ∑ d ∈ L.divisors, rowCoeff f d * rowDev D d S A := by
  rw [rowAverage_expand f hl, rowAverage_expand f hl,Finset.sum_div,←sum_sub_distrib]
  simp only [rowDev,mul_sub,mul_div_assoc]

lemma rowDev_bound {D U V : ℕ} [NeZero D] (a : (ZMod D)ˣ) (d : ℕ) :
    |rowDev D d (primeSlice U V) (primeClass U V a)| ≤ 2 * mass (apPrimes V d) := by
  let S := (primeSlice U V).filter (fun q => d ∣ q-1)
  have hs : S ⊆ apPrimes V d :=
    filter_subset_filter _ (sdiff_subset ..)
  have ha : (primeClass U V a).filter (fun q => d ∣ q-1) ⊆ S :=
    filter_subset_filter _ (filter_subset _ _)
  refine (abs_sub ..).trans ?_
  rw [abs_of_nonneg (mass_nonneg _),abs_of_nonneg
    (div_nonneg (mass_nonneg _) (Nat.cast_nonneg _)),two_mul]
  exact add_le_add (mass_mono (ha.trans hs))
    ((div_le_self (mass_nonneg _) (Nat.one_le_cast.mpr
      (Nat.totient_pos.mpr (NeZero.pos D)))).trans (mass_mono hs))

noncomputable def rowTail (D L T V : ℕ) :=
  ∑ d ∈ L.divisors with T < D*d, (d.divisors.card:ℝ) * mass (apPrimes V d)

lemma rowShort_sum {D L T : ℕ} (hd : 0 < D) :
    ∑ d ∈ L.divisors with ¬T < D*d, (d.divisors.card:ℝ) ≤ (T:ℝ)^2 := by
  let S := L.divisors.filter (fun d => ¬T < D*d)
  have hs : S ⊆ Icc 1 T := fun d h => mem_Icc.mpr ⟨Nat.pos_of_mem_divisors (mem_filter.mp h).1,
    (Nat.le_mul_of_pos_left _ hd).trans (le_of_not_gt (mem_filter.mp h).2)⟩
  have hh (d : ℕ) (hx : d ∈ S) : d.divisors ⊆ Icc 1 T := by
    intro e he
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors he,
      (Nat.le_of_dvd (mem_Icc.mp (hs hx)).1 (Nat.dvd_of_mem_divisors he)).trans (mem_Icc.mp (hs hx)).2⟩
  refine (sum_le_sum (fun d h => Nat.cast_le (α:=ℝ) |>.mpr (card_le_card (hh d h)))).trans
    ((sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.cast_nonneg _)).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,sq]

theorem UniformMod.gcd_mix {D L T U V : ℕ} [NeZero D] (ht : UniformMod T)
    (hc : D.Coprime L) (hL : 0 < L) (hl : T ≤ U) (hu : 2 ≤ U) (hv : U ≤ V)
    {B : ℝ} (hb0 : 0 ≤ B)
    (hb : 2*((∑' n : ℕ, primeErr n) + (T:ℝ)^40) ≤ B*Real.log U)
    (a : (ZMod D)ˣ) {f : ℕ → ℝ} (hf : ∀ n, |f n| ≤ 1) :
    |rowAverage f L (primeClass U V a) - rowAverage f L (primeSlice U V) / D.totient| ≤
      2 * rowTail D L T V + 2 * B * (T:ℝ)^2 := by
  rw [rowDev_expand f hL]
  refine (abs_sum_le_sum_abs ..).trans ?_
  rw [←sum_filter_add_sum_filter_not _ (fun d => T < D*d)]
  refine add_le_add ?_ (le_trans ?_ (mul_le_mul_of_nonneg_left
    (rowShort_sum (L:=L) (T:=T) (NeZero.pos D)) (by positivity : 0 ≤ 2*B)))
  · rw [rowTail,mul_sum]
    apply sum_le_sum
    intro d _
    rw [abs_mul,mul_left_comm]
    exact mul_le_mul (rowCoeff_bound hf d) (rowDev_bound a d) (abs_nonneg _) (by positivity)
  rw [mul_sum]
  apply sum_le_sum
  intro d hd
  obtain ⟨hd,hT⟩ := mem_filter.mp hd
  rw [abs_mul,mul_comm (2*B)]
  exact mul_le_mul (rowCoeff_bound hf d) (ht.rowDev_small
    (hc.of_dvd_right (Nat.dvd_of_mem_divisors hd)) (Nat.pos_of_mem_divisors hd) (le_of_not_gt hT)
    hl hu hv hb0 hb a) (abs_nonneg _) (by positivity)

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

noncomputable def tiltInv (t : ℝ) (d : ℕ) := Real.exp (t * Real.log d) / d

lemma tiltInv_nn (t : ℝ) (d : ℕ) : 0 ≤ tiltInv t d := by unfold tiltInv;positivity

lemma tiltInv_mul (t : ℝ) {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    tiltInv t (u*v) = tiltInv t u * tiltInv t v := by
  rw [tiltInv,tiltInv,tiltInv,Nat.cast_mul,Real.log_mul (by positivity) (by positivity),
    mul_add,Real.exp_add,div_mul_div_comm]

lemma tilt_inv_factor {p : ℕ} (hp : p.Prime) {t : ℝ} (h : t*Real.log p ≤ 1/8) :
    1 ≤ (1-tiltInv t p) * (1+4/(p:ℝ)) := by
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 := hp.pos
  have he : Real.exp (t * Real.log p) ≤ 5/4 := by
    have hb := Real.add_one_le_exp (-(t * Real.log p))
    rw [Real.exp_neg] at hb
    have hc := mul_le_mul_of_nonneg_right hb (Real.exp_pos (t*Real.log p)).le
    rw [inv_mul_cancel₀ (Real.exp_pos _).ne'] at hc
    linarith only [hc,mul_le_mul_of_nonneg_right h (Real.exp_pos (t*Real.log p)).le]
  unfold tiltInv
  field_simp
  linarith only [hp2,he,mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) p)]

noncomputable def tiltSum (t : ℝ) (M : ℕ) (S : Finset ℕ) :=
  ∑ d ∈ smoothPart M S, tiltInv t d

lemma tiltSum_step (t : ℝ) (M : ℕ) {r : ℕ} {S : Finset ℕ}
    (hr : r.Prime) (hs : r ∉ S) :
    (1-tiltInv t r)*tiltSum t M (insert r S) ≤ tiltSum t M S := by
  let T := smoothPart M (insert r S)
  have he : ∑ d ∈ T with r*d ≤ M, tiltInv t (r*d) ≤ tiltInv t r*tiltSum t M (insert r S) := by
    rw [tiltSum,mul_sum]
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ T)
      (fun _ _ _ => tiltInv_nn t _)).trans_eq ?_
    exact sum_congr rfl (fun d hd => tiltInv_mul t hr.pos (smoothPart_spec.mp hd).1.1)
  have hh := smooth_split_sum (tiltInv t) M hr hs
  unfold tiltSum at *
  unfold T at he
  linarith only [hh,he]

lemma tiltSum_upper {M : ℕ} (hm : 0 < M) {t : ℝ} (S : Finset ℕ)
    (hs : ∀ p ∈ S, Nat.Prime p ∧ t*Real.log p ≤ 1/8) :
    tiltSum t M S ≤ Real.exp (4*mass S) := by
  induction S using Finset.induction_on with
  | empty => simp [tiltSum,smoothPart_one hm,tiltInv,mass]
  | @insert r S hn ih =>
    obtain ⟨hp,he⟩ := hs _ (mem_insert_self ..)
    have hi := ih (fun _ h => hs _ (mem_insert_of_mem h))
    have hh := (tiltSum_step t M hp hn).trans hi
    have h1 := mul_le_mul_of_nonneg_right (tilt_inv_factor hp he)
      (show 0 ≤ tiltSum t M (insert r S) from sum_nonneg fun _ _ => tiltInv_nn _ _)
    have h2 := mul_le_mul_of_nonneg_right hh (show (0:ℝ) ≤ 1+4/(r:ℝ) by positivity)
    have h3 : mass (insert r S) = mass S + 1/(r:ℝ) := by rw [mass,sum_insert hn,add_comm];rfl
    rw [h3,mul_add,←mul_div_assoc,mul_one,Real.exp_add]
    linarith only [h1,h2,mul_le_mul_of_nonneg_left (Real.add_one_le_exp (4/(r:ℝ)))
      (Real.exp_pos (4*mass S)).le]

lemma tilt_pair_bound {L : ℕ} (hl : 0 < L) {S : Finset ℕ} (hs : L.primeFactors ⊆ S) (t : ℝ) :
    ∑ d ∈ L.divisors, (d.divisors.card:ℝ) * tiltInv t d ≤ tiltSum t L S ^ 2 := by
  let A := smoothPart L S
  let P := L.divisors.biUnion (fun n => n.divisorsAntidiagonal)
  have hd : (L.divisors:Set ℕ).PairwiseDisjoint (fun n => n.divisorsAntidiagonal) := by
    intro d hd e he hne
    rw [Function.onFun,disjoint_left]
    intro x hx hy
    exact hne ((Nat.mem_divisorsAntidiagonal.mp hx).1.symm.trans (Nat.mem_divisorsAntidiagonal.mp hy).1)
  have hm (d : ℕ) (hd : d ∣ L) : d ∈ A :=
    smoothPart_spec.mpr ⟨⟨Nat.pos_of_dvd_of_pos hd hl,Nat.le_of_dvd hl hd⟩,
      (Nat.primeFactors_mono hd hl.ne').trans hs⟩
  have hh : P ⊆ A ×ˢ A := by
    intro z hz
    obtain ⟨d,hd,hz⟩ := mem_biUnion.mp hz
    have hp : z.1*z.2 ∣ L := (Nat.mem_divisorsAntidiagonal.mp hz).1.symm ▸ Nat.dvd_of_mem_divisors hd
    exact mem_product.mpr ⟨hm _ ((dvd_mul_right ..).trans hp),hm _ ((dvd_mul_left ..).trans hp)⟩
  rw [sq,tiltSum,sum_mul_sum,←sum_product']
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hh
    (fun z _ _ => mul_nonneg (tiltInv_nn t z.1) (tiltInv_nn t z.2)))
  unfold P
  rw [sum_biUnion hd]
  apply sum_le_sum
  intro d hd
  have ht : d.divisors.card = d.divisorsAntidiagonal.card := by
    rw [←Nat.map_div_right_divisors,card_map]
  rw [ht,←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro z hz
  obtain ⟨he,hp⟩ := Nat.mem_divisorsAntidiagonal.mp hz
  have h0 : 0 < z.1*z.2 := he.symm ▸ Nat.pos_of_ne_zero hp
  rw [←he,tiltInv_mul t (Nat.pos_of_mul_pos_right h0) (Nat.pos_of_mul_pos_left h0)]

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

lemma rowTail_denom {V X d L : ℕ} {A : ℝ}
    (hv : V ≤ X) (hd : d ∈ L.divisors) (ha : 0 ≤ A)
    (h : ProgressionBound X 1 A (fun q => 1 / (q:ℝ))) :
    mass (apPrimes V d) ≤ A * ratio L / d := by
  have hp := Nat.pos_of_mem_divisors hd
  have hh := (Nat.mem_divisors.mp hd).2
  have hn := Nat.totient_pos.mpr hp
  have he : mass (apPrimes X d) ≤ A/d.totient := h d hp (Nat.coprime_one_right _)
  refine ((mass_mono (show apPrimes V d ⊆ apPrimes X d from
    filter_subset_filter _ (Nat.primesLE_mono hv))).trans he).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity),mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ ha
  exact (ratio_totient hp).symm.le.trans (mul_le_mul_of_nonneg_right
    (ratio_mono (Nat.dvd_of_mem_divisors hd) (Nat.pos_of_ne_zero hh)) (Nat.cast_nonneg _))

lemma rowTail_factor {D T d : ℕ} (hd : 0 < d) (hD : 0 < D)
    (hT : 0 < T) (hh : T < D*d) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (t*(Real.log T - Real.log D)) ≤ Real.exp (t*Real.log d) := by
  have he := Real.log_le_log (Nat.cast_pos.mpr hT : (0:ℝ)<T) (Nat.cast_le.mpr hh.le)
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)] at he
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith only [he]) ht)

lemma rowTail_upper {D L T V X Z : ℕ} {A t : ℝ}
    (hD : 0 < D) (hl : 0 < L) (hT : 0 < T) (hv : V ≤ X)
    (ha : 0 ≤ A) (h : ProgressionBound X 1 A (fun q => 1 / (q:ℝ)))
    (hs : L.primeFactors ⊆ Nat.primesLE Z)
    (ht : 0 ≤ t) (hz : t*Real.log Z ≤ 1/8) :
    rowTail D L T V ≤ A * ratio L *
      Real.exp (8*mass (Nat.primesLE Z) - t*(Real.log T - Real.log D)) := by
  have hu := tiltSum_upper hl (t:=t) (Nat.primesLE Z) (fun p hp =>
    ⟨(Nat.mem_primesLE.mp hp).2,(mul_le_mul_of_nonneg_left (Real.log_le_log
      (Nat.cast_pos.mpr (Nat.mem_primesLE.mp hp).2.pos : (0:ℝ) < p)
      (Nat.cast_le.mpr (Nat.mem_primesLE.mp hp).1)) ht).trans hz⟩)
  have hh := (tilt_pair_bound hl hs t).trans (pow_le_pow_left₀
    (show 0 ≤ tiltSum t L (Nat.primesLE Z) from sum_nonneg fun _ _ => tiltInv_nn _ _) hu 2)
  rw [sq,←Real.exp_add,show 4*mass (Nat.primesLE Z) + 4*mass (Nat.primesLE Z) =
    8*mass (Nat.primesLE Z) by ring] at hh
  rw [Real.exp_sub,←mul_div_assoc,le_div_iff₀ (Real.exp_pos _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (mul_nonneg ha (ratio_pos _).le))
  rw [rowTail,sum_mul,mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun d => T < D*d) L.divisors)
    (fun d _ _ => mul_nonneg (mul_nonneg ha (ratio_pos _).le)
      (mul_nonneg (Nat.cast_nonneg _) (tiltInv_nn _ _))))
  apply sum_le_sum
  intro d hd
  obtain ⟨hd,hb⟩ := mem_filter.mp hd
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (rowTail_denom hv hd ha h)
    (Nat.cast_nonneg _)) (rowTail_factor (Nat.pos_of_mem_divisors hd) hD hT hb ht)
    (Real.exp_pos _).le (mul_nonneg (Nat.cast_nonneg _)
      (div_nonneg (mul_nonneg ha (ratio_pos _).le) (Nat.cast_nonneg _)))).trans_eq ?_
  unfold tiltInv
  ring

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

noncomputable def rowClash (X Z L : ℕ) :=
  ((abovePrimes X Z).filter (· ∣ L)).biUnion fun r => apPrimes X r

lemma rowClash_eq {L X e t Z : ℕ} (h : L=e*t) (hl : 0 < L) (hx : L ≤ X)
    (ht : t.Coprime Z.factorial) {q : ℕ} (hq : q ∈ Nat.primesLE X)
    (ha : q ∉ rowClash X Z L) :
    L.gcd (q-1) = e.gcd (q-1) := by
  have hc : t.Coprime (q-1) := by
    by_contra hh
    obtain ⟨p,hp,hd,he⟩ := Nat.Prime.not_coprime_iff_dvd.mp hh
    have hdL : p ∣ L := hd.trans (h.symm ▸ dvd_mul_left ..)
    have hb : Z < p := lt_of_not_ge fun hu =>
      hp.not_dvd_one (ht.gcd_eq_one ▸ Nat.dvd_gcd hd (hp.dvd_factorial.mpr hu))
    exact ha (mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨abovePrimes_spec.mpr
      ⟨(Nat.le_of_dvd hl hdL).trans hx,hp,hb⟩,hdL⟩,mem_filter.mpr ⟨hq,he⟩⟩)
  rw [h]
  apply Nat.dvd_antisymm
  · have hc' := (hc.of_dvd_right (Nat.gcd_dvd_right (e*t) (q-1))).symm
    exact Nat.dvd_gcd (hc'.dvd_of_dvd_mul_right (Nat.gcd_dvd_left (e*t) (q-1)))
      (Nat.gcd_dvd_right ..)
  exact Nat.dvd_gcd ((Nat.gcd_dvd_left ..).trans (dvd_mul_right ..)) (Nat.gcd_dvd_right ..)

lemma rowAverage_drop {L X e t Z : ℕ} (h : L=e*t) (hl : 0 < L) (hx : L ≤ X)
    (ht : t.Coprime Z.factorial) {S : Finset ℕ} (hs : S ⊆ Nat.primesLE X)
    {f : ℕ → ℝ} (hf : ∀ n, |f n| ≤ 1) :
    |rowAverage f L S - rowAverage f e S| ≤ 2 * mass (rowClash X Z L) := by
  rw [rowAverage,rowAverage,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  have he : S.filter (· ∈ rowClash X Z L) ⊆ rowClash X Z L := fun _ hh => (mem_filter.mp hh).2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mass_mono he) (by norm_num))
  rw [mass,mul_sum,sum_filter]
  apply sum_le_sum
  intro q hq
  split
  · rw [←sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) q),←mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right ((abs_sub ..).trans ((add_le_add (hf _) (hf _)).trans
      (by norm_num))) (Nat.cast_nonneg _)
  rename_i ha
  rw [rowClash_eq h hl hx ht (hs hq) ha,sub_self,abs_zero]

lemma rowClash_aggregate (X Z : ℕ) :
    ∑ k ∈ cyclicInputs X, mass (rowClash X Z (carmichael k)) / k ≤
      ∑ r ∈ abovePrimes X Z, mass (apPrimes X r) * mass (costFiber X r) := by
  have he (r : ℕ) : mass (apPrimes X r) * mass (costFiber X r) =
      ∑ k ∈ cyclicInputs X, mass (apPrimes X r) * (if r ∈ (joint k).primeFactors then 1/(k:ℝ) else 0) := by
    rw [←mul_sum,←sum_filter]
    rfl
  simp_rw [he]
  rw [sum_comm (s:=abovePrimes X Z)]
  apply sum_le_sum
  intro k hk
  have hl := (cyclic_mem.mp hk).1.1
  refine (div_le_div_of_nonneg_right (mass_biUnion_le
    ((abovePrimes X Z).filter (· ∣ carmichael k)) (apPrimes X))
    (Nat.cast_nonneg (α:=ℝ) k)).trans ?_
  rw [Finset.sum_div,sum_filter]
  apply sum_le_sum
  intro r hr
  change (if r ∣ carmichael k then mass (apPrimes X r) / k else 0) ≤
    mass (apPrimes X r) * (if r ∈ (joint k).primeFactors then 1/(k:ℝ) else 0)
  split
  next h =>
    have he : r ∈ (joint k).primeFactors := Nat.mem_primeFactors.mpr
      ⟨(abovePrimes_spec.mp hr).2.1,dvd_mul_of_dvd_right h k,(Nat.mul_pos hl (lam_pos hl)).ne'⟩
    rw [if_pos he,←mul_div_assoc,mul_one]
  split
  · exact mul_nonneg (mass_nonneg _) (by positivity)
  rw [mul_zero]

lemma rowClash_bound {X Z : ℕ} (hz : 0 < Z) {A : ℝ} (ha : 0 ≤ A)
    (h : ProgressionBound X 1 A (fun q => 1 / (q:ℝ))) :
    ∑ k ∈ cyclicInputs X, mass (rowClash X Z (carmichael k)) / k ≤
      mass (Icc 1 X)*(1+2*A)*A*(1/(Z:ℝ)) := by
  refine (rowClash_aggregate X Z).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (abovePrimes_sum X hz)
      (mul_nonneg (mul_nonneg (mass_nonneg _) (by positivity)) ha)))
  rw [mul_sum]
  apply sum_le_sum
  intro r hr
  have hp := (abovePrimes_spec.mp hr).2.1
  have he : mass (apPrimes X r) ≤ A/r.totient := h r hp.pos (Nat.coprime_one_right _)
  rw [Nat.totient_prime hp] at he
  refine (mul_le_mul he (costFiber_uniform ha h hp) (mass_nonneg _) (by positivity)).trans_eq ?_
  simp only [div_eq_mul_inv,mul_inv]
  ring

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

noncomputable def mixCost (X T Z : ℕ) (A B t : ℝ) :=
  2 * (A * W X * Real.exp (8*mass (Nat.primesLE Z) - t*(Real.log T - Real.log Z))) +
    2*B*(T:ℝ)^2

lemma mixCost_nn {X T Z : ℕ} {A B t : ℝ} (hx : 0 < X) (ha : 0 ≤ A) (hb : 0 ≤ B) :
    0 ≤ mixCost X T Z A B t := by
  have he : 0 ≤ W X := (ratio_pos 1).le.trans (ratio_bound hx one_pos (one_le_pow₀ hx))
  unfold mixCost
  positivity

theorem UniformMod.gcd_mix_full {D L T U V X Z : ℕ} [NeZero D] (ht : UniformMod T)
    (hc : D.Coprime L) (hL : 0 < L) (hx : L ≤ X) (hl : T ≤ U)
    (hu : 2 ≤ U) (hv : U ≤ V) (hV : V ≤ X)
    {B : ℝ} (hb0 : 0 ≤ B) (hb : 2*((∑' n : ℕ, primeErr n) + (T:ℝ)^40) ≤ B*Real.log U)
    (hT : 0 < T) (hD : D ≤ Z)
    {A t : ℝ} (ha : 0 ≤ A) (h : ProgressionBound X 1 A (fun q => 1 / (q:ℝ)))
    (ht0 : 0 ≤ t) (hz : t*Real.log Z ≤ 1/8)
    (a : (ZMod D)ˣ) {f : ℕ → ℝ} (hf : ∀ n, |f n| ≤ 1) :
    |rowAverage f L (primeClass U V a) - rowAverage f L (primeSlice U V) / D.totient| ≤
      4*mass (rowClash X Z L) + mixCost X T Z A B t := by
  obtain ⟨e,w,he,hs,hw⟩ := rough_split hL (Nat.factorial_pos Z)
  have hd : e ∣ L := he.symm ▸ dvd_mul_right ..
  have he0 := Nat.pos_of_dvd_of_pos hd hL
  have heX := (Nat.le_of_dvd hL hd).trans hx
  have hn : e.primeFactors ⊆ Nat.primesLE Z := by
    intro p hp
    have hh := Nat.prime_of_mem_primeFactors hp
    exact Nat.mem_primesLE.mpr ⟨hh.dvd_factorial.mp (Nat.dvd_of_mem_primeFactors (hs hp)),hh⟩
  have h1 := rowTail_upper (NeZero.pos D) he0 hT hV ha h hn ht0 hz
  have he' := ratio_bound (hL.trans_le hx) he0 (heX.trans (Nat.le_self_pow (by decide) _))
  have h2 : 2 * rowTail D e T V + 2*B*(T:ℝ)^2 ≤ mixCost X T Z A B t := by
    unfold mixCost
    refine add_le_add (mul_le_mul_of_nonneg_left (h1.trans ?_) (by norm_num)) le_rfl
    have hW := (ratio_pos e).le.trans he'
    apply mul_le_mul (mul_le_mul_of_nonneg_left he' ha) _ (Real.exp_pos _).le (by positivity)
    exact Real.exp_le_exp.mpr (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left
      (sub_le_sub le_rfl (Real.log_le_log (Nat.cast_pos.mpr (NeZero.pos D)) (Nat.cast_le.mpr hD))) ht0))
  have hm := (ht.gcd_mix (hc.of_dvd_right hd) he0 hl hu hv hb0 hb a hf).trans h2
  have hh : primeSlice U V ⊆ Nat.primesLE X := (sdiff_subset ..).trans (Nat.primesLE_mono hV)
  have hh' : primeClass U V a ⊆ Nat.primesLE X := (filter_subset ..).trans hh
  have h3 := rowAverage_drop he hL hx hw hh' hf
  have h4 := rowAverage_drop he hL hx hw hh hf
  have h5 : |(rowAverage f L (primeSlice U V) - rowAverage f e (primeSlice U V))/D.totient| ≤
      2*mass (rowClash X Z L) := by
    rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) D.totient)]
    exact (div_le_self (abs_nonneg _) (Nat.one_le_cast.mpr (Nat.totient_pos.mpr (NeZero.pos D)))).trans h4
  rw [sub_div] at h5
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp h3).1,(abs_le.mp h3).2,(abs_le.mp hm).1,
    (abs_le.mp hm).2,(abs_le.mp h5).1,(abs_le.mp h5).2]

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

noncomputable def residueError (L U V : ℕ) {D : ℕ} (a : (ZMod D)ˣ) (f : ℕ → ℝ) :=
  |rowAverage f L (primeClass U V a) - rowAverage f L (primeSlice U V) / D.totient|

theorem UniformMod.mean_mix {D T U X Z : ℕ} [NeZero D] (ht : UniformMod T)
    (hl : T ≤ U) (hu : 2 ≤ U) (hx : 0 < X)
    {B : ℝ} (hb0 : 0 ≤ B) (hb : 2*((∑' n : ℕ, primeErr n) + (T:ℝ)^40) ≤ B*Real.log U)
    (hT : 0 < T) (hD : D ≤ Z)
    {A t : ℝ} (ha : 0 ≤ A) (h : ProgressionBound X 1 A (fun q => 1 / (q:ℝ)))
    (ht0 : 0 ≤ t) (hz : t*Real.log Z ≤ 1/8)
    {S : Finset ℕ} (hs : S ⊆ cyclicInputs X) (hc : ∀ k ∈ S, D.Coprime (carmichael k))
    {V : ℕ → ℕ} (hv : ∀ k ∈ S, U ≤ V k ∧ V k ≤ X)
    (a : ℕ → (ZMod D)ˣ) {f : ℕ → ℕ → ℝ} (hf : ∀ k ∈ S, ∀ n, |f k n| ≤ 1) :
    (∑ k ∈ S, residueError (carmichael k) U (V k) (a k) (f k)/k) ≤
      mass (Icc 1 X)*(4*(1+2*A)*A*(1/(Z:ℝ)) + mixCost X T Z A B t) := by
  have hh : S ⊆ Icc 1 X := fun k hk => mem_Icc.mpr (cyclic_mem.mp (hs hk)).1
  have hm := sum_le_sum_of_subset_of_nonneg (f:=fun k => mass (rowClash X Z (carmichael k))/k)
    hs (fun _ _ _ => div_nonneg (mass_nonneg _) (Nat.cast_nonneg _))
  have h1 := hm.trans (rowClash_bound ((NeZero.pos D).trans_le hD) ha h)
  have h2 := mul_le_mul_of_nonneg_left (mass_mono hh) (mixCost_nn (T:=T) (Z:=Z) (t:=t) hx ha hb0)
  have he : (∑ k ∈ S, residueError (carmichael k) U (V k) (a k) (f k)/k) ≤
      4*(∑ k ∈ S, mass (rowClash X Z (carmichael k))/k) + mixCost X T Z A B t * mass S := by
    rw [show mass S = ∑ k ∈ S, 1/(k:ℝ) from rfl,mul_sum,mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro k hk
    obtain ⟨hk0,hx⟩ := mem_Icc.mp (hh hk)
    rw [←mul_div_assoc,←mul_div_assoc,mul_one,←add_div]
    exact div_le_div_of_nonneg_right (ht.gcd_mix_full (hc k hk) (lam_pos hk0)
      ((lam_le_self hk0).trans hx) hl hu (hv k hk).1 (hv k hk).2 hb0 hb hT hD ha h ht0 hz
      (a k) (hf k hk)) (Nat.cast_nonneg _)
  linarith only [he,h1,h2]

def apStart (n : ℕ) := eighthSize (n^2)
def apMax (n : ℕ) := sizeR (n^2)

lemma ap_uniform : ∃ᶠ n : ℕ in atTop, UniformMod (2^n) := by
  apply uniformMod_often (f:=fun n => 2^n)
  · exact tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [eventually_ge_atTop 1] with n h
  rw [←pow_mul]
  exact ⟨Nat.pow_lt_pow_right (by decide) (by omega),Nat.pow_le_pow_right (by decide) (by omega)⟩

lemma apStart_large :
    ∀ᶠ n : ℕ in atTop, ((2:ℝ)^n)^46 ≤ Real.log (apStart n) := by
  filter_upwards [eventually_ge_atTop 100] with n hn
  refine le_trans ?_ (log_size_low _)
  rw [←pow_mul]
  apply pow_le_pow_right₀ (by norm_num)
  nlinarith [Nat.mod_add_div (n^2) 8,Nat.mod_lt (n^2) (by decide : 0 < 8)]

noncomputable def apTolerance (n : ℕ) := 1/((2:ℝ)^n)^4
lemma apStart_ready :
    ∀ᶠ n : ℕ in atTop, 2^n ≤ apStart n ∧ 2 ≤ apStart n ∧
      2*((∑' j : ℕ, primeErr j) + (↑(2^n:ℕ):ℝ)^40) ≤ apTolerance n*Real.log (apStart n) := by
  filter_upwards [apStart_large,(tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually
    (eventually_ge_atTop (∑' j : ℕ, primeErr j)),eventually_ge_atTop 1] with n h ha hn
  let T := (2:ℝ)^n
  have ht : 2 ≤ T := le_self_pow₀ (by norm_num) (by omega)
  have h1 := le_self_pow₀ (show 1 ≤ T by linarith) (by decide : 46 ≠ 0)
  have h2 := sizeR_two (n^2/8)
  have hx : 0 < apStart n := lt_of_lt_of_le (by decide) h2
  have hx' := Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr hx : (0:ℝ)<apStart n)
  refine ⟨?_,h2,?_⟩
  · have hh : (2:ℝ)^n ≤ apStart n := by unfold T at h1; linarith only [h1,h,hx']
    exact_mod_cast hh
  rw [apTolerance,Nat.cast_pow,Nat.cast_ofNat,one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)]
  change 2*((∑' j : ℕ, primeErr j)+T^40)*T^4 ≤ Real.log (apStart n)
  change T^46 ≤ _ at h
  change (∑' j : ℕ, primeErr j) ≤ T at ha
  have hh := ha.trans (le_self_pow₀ (by linarith : 1 ≤ T) (by decide : 40 ≠ 0))
  linarith only [h,mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ T^4),
    mul_le_mul_of_nonneg_right (show 4 ≤ T^2 by nlinarith) (by positivity : 0 ≤ T^44)]

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

noncomputable def apTilt (n a : ℕ) := 1 / (8*Real.log (↑(n^a:ℕ):ℝ))

lemma apTilt_spec {n a : ℕ} (hn : 2 ≤ n) (ha : 0 < a) :
    0 ≤ apTilt n a ∧ apTilt n a * Real.log (↑(n^a:ℕ):ℝ) = 1/8 := by
  have hh := hn.trans (Nat.le_self_pow ha.ne' n)
  have hp := Real.log_pos (by exact_mod_cast hh : (1:ℝ) < ↑(n^a:ℕ))
  unfold apTilt
  exact ⟨by positivity,by field_simp⟩

lemma apExp_decay {a : ℕ} (ha : 0 < a) (m : ℕ) :
    ∀ᶠ n : ℕ in atTop, Real.exp (8*mass (Nat.primesLE (n^a)) - apTilt n a *
      (Real.log (↑(2^n:ℕ):ℝ) - Real.log (↑(n^a:ℕ):ℝ))) ≤ 1/(n:ℝ)^m := by
  let K : ℝ := 100*a*(10*a+m+1)
  have hk : 0 < K := by unfold K;positivity
  filter_upwards [sqrt_beats_log hk,eventually_ge_atTop 2] with n hh hn
  have h1 : (1:ℝ) ≤ a := Nat.one_le_cast.mpr ha
  have h2 : (0:ℝ) < n := by positivity
  have h3 : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  have h4 := pow_le_pow_left₀ (mul_nonneg hk.le h3.le) hh 2
  rw [Real.sq_sqrt (by positivity)] at h4
  have h5 := (mass_mono (show Nat.primesLE (n^a) ⊆ Icc 1 (n^a) from
    fun _ h => mem_Icc.mpr ⟨(Nat.mem_primesLE.mp h).2.pos,(Nat.mem_primesLE.mp h).1⟩)).trans
    (mass_sides (by positivity)).2
  rw [Nat.cast_pow,Real.log_pow] at h5
  rw [←Real.le_log_iff_exp_le (by positivity),one_div,Real.log_inv,Real.log_pow,apTilt]
  simp only [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  rw [

    div_mul_eq_mul_div,one_mul,sub_le_comm,le_div_iff₀ (by positivity)]
  have hk2 : 32*(a:ℝ)*(8*a+m) ≤ K^2 := by
    refine le_trans (b:=K) ?_ (le_self_pow₀ ?_ (by decide))
    · unfold K;nlinarith [Nat.cast_nonneg (α:=ℝ) m,show (0:ℝ)≤a*m by positivity]
    · unfold K;nlinarith [Nat.cast_nonneg (α:=ℝ) m,show (0:ℝ)≤a*m by positivity]
  have hc : 260*(a:ℝ) ≤ K^2*Real.log n := by
    have ht : (1:ℝ)/2 ≤ Real.log n := le_trans (by linarith [Real.log_two_gt_d9])
      (Real.log_le_log (by norm_num : (0:ℝ)<2) (by exact_mod_cast hn))
    have hu : 520*(a:ℝ) ≤ K^2 := by
      have hK : 520*(a:ℝ) ≤ K := by unfold K;nlinarith [Nat.cast_nonneg (α:=ℝ) m,show (0:ℝ)≤a*m by positivity]
      exact hK.trans (le_self_pow₀ (by linarith) (by decide))
    linarith only [hu,mul_le_mul_of_nonneg_left ht (sq_nonneg K)]
  have hs : 1/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  linarith only [h4,mul_le_mul_of_nonneg_right hs h2.le,
    mul_le_mul_of_nonneg_right hk2 (sq_nonneg (Real.log n)),mul_le_mul_of_nonneg_right hc h3.le,
    mul_le_mul_of_nonneg_right h5 (mul_nonneg (Nat.cast_nonneg (α:=ℝ) a) h3.le)]

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

lemma mix_calc {n T c w W E : ℝ} {m : ℕ}
    (hn : 1 ≤ n) (ht : 0 < T) (hc : 0 ≤ c) (hw : 0 ≤ w) (hW : W ≤ w*n^2)
    (he : 0 ≤ E) (he' : E ≤ 1/n^(m+5))
    (hn' : 2*(4*(1+2*c)*c+2*c*w) ≤ n) (ht' : 4*n^m ≤ T^2) :
    4*(1+2*(c*n^2))*(c*n^2)*(1/n^(m+5)) +
      (2*(c*n^2*W*E) + 2*(1/T^4)*T^2) ≤ 1/n^m := by
  have hn0 : 0 < n := by linarith
  have ha : 1+2*(c*n^2) ≤ (1+2*c)*n^2 := by nlinarith
  have hh : c*n^2*W*E ≤ c*n^2*(w*n^2)*(1/n^(m+5)) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hW (by positivity)) he' he (by positivity)
  have hd : 2*(1/T^4)*T^2 ≤ (1/2)*(1/n^m) := by field_simp;linarith
  have hu : 4*((1+2*c)*n^2)*(c*n^2)*(1/n^(m+5)) +
      2*(c*n^2*(w*n^2)*(1/n^(m+5))) ≤ (1/2)*(1/n^m) := by
    rw [pow_add]
    field_simp
    linarith only [hn']
  linarith only [hh,hd,hu,mul_le_mul_of_nonneg_right ha
    (by positivity : 0 ≤ c*n^2*(1/n^(m+5)))]

lemma two_dominates_pow (m : ℕ) :
    ∀ᶠ n : ℕ in atTop, 4*(n:ℝ)^m ≤ ((2:ℝ)^n)^2 := by
  filter_upwards [(isLittleO_pow_const_const_pow_of_one_lt (R:=ℝ) m (by norm_num : (1:ℝ)<2)).bound
    (by norm_num : (0:ℝ)<1/4)] with n h
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)] at h
  linarith only [h,le_self_pow₀ (one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n:=n)) (by decide : 2 ≠ 0)]

noncomputable def apAllowance (n : ℕ) := 100*(bandBase:ℝ)*↑(n^2:ℕ)
lemma apAllowance_nn (n : ℕ) : 0 ≤ apAllowance n :=
  mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

lemma squareNat_top : Tendsto (fun n : ℕ => n^2) atTop atTop :=
  tendsto_atTop_mono (f:=id) (fun n => Nat.le_self_pow (by decide) n) tendsto_id

set_option maxRecDepth 5000 in
lemma mixBudget (m : ℕ) :
    ∀ᶠ n : ℕ in atTop, 4*(1+2*apAllowance n)*apAllowance n*(1/(↑(n^(m+5):ℕ):ℝ)) +
      mixCost (apMax n) (2^n) (n^(m+5)) (apAllowance n) (apTolerance n) (apTilt n (m+5)) ≤
        1/(n:ℝ)^m := by
  let c : ℝ := 100*bandBase
  let w : ℝ := 14*Real.exp 14
  filter_upwards [apExp_decay (by omega : 0 < m+5) (m+5), two_dominates_pow m,
    squareNat_top.eventually W_linear,eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (eventually_ge_atTop (2*(4*(1+2*c)*c+2*c*w)))] with n he ht hW hn hc
  change W (apMax n) ≤ w*↑(n^2:ℕ) at hW
  rw [Nat.cast_pow] at hW
  have hc0 : 0 ≤ c := mul_nonneg (by norm_num) (Nat.cast_nonneg _)
  have hh := mix_calc (Nat.one_le_cast.mpr hn) (by positivity) hc0 (by unfold w; positivity)
    hW (Real.exp_pos _).le he hc ht
  simp only [mixCost,apAllowance,apTolerance,Nat.cast_pow,Nat.cast_ofNat,c] at hh ⊢
  exact hh

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

def MixScale (m n : ℕ) : Prop :=
  ∀ D : ℕ, ∀ [NeZero D], D ≤ n^(m+5) →
    ∀ S : Finset ℕ, S ⊆ cyclicInputs (apMax n) → (∀ k ∈ S, D.Coprime (carmichael k)) →
    ∀ V : ℕ → ℕ, (∀ k ∈ S, apStart n ≤ V k ∧ V k ≤ apMax n) →
    ∀ (a : ℕ → (ZMod D)ˣ) (f : ℕ → ℕ → ℝ), (∀ k ∈ S, ∀ j, |f k j| ≤ 1) →
    (∑ k ∈ S, residueError (carmichael k) (apStart n) (V k) (a k) (f k)/k) ≤
      mass (Icc 1 (apMax n)) / (n:ℝ)^m

theorem mixScale_frequent (m : ℕ) : ∃ᶠ n : ℕ in atTop, MixScale m n := by
  refine (ap_uniform.and_eventually (apStart_ready.and
    ((mixBudget m).and ((squareNat_top.eventually ap_initial).and (eventually_ge_atTop 2))))).mono ?_
  rintro n ⟨ht,⟨hl,hu,hb⟩,he,h,hn⟩ D _ hd S hs hc V hv a f hf
  have hx : 0 < apMax n := lt_of_lt_of_le (by decide) (sizeR_two _)
  have hz := apTilt_spec hn (show 0 < m+5 by omega)
  have hh := ht.mean_mix hl hu hx (by unfold apTolerance; positivity) hb (by positivity)
    hd (apAllowance_nn n) h hz.1 hz.2.le hs hc hv a hf
  exact hh.trans ((mul_le_mul_of_nonneg_left he (mass_nonneg _)).trans_eq (by rw [←mul_div_assoc,mul_one]))

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace ResidueRow
variable {p k q : ℕ} [Fact p.Prime]

def slopeVal (p k d : ℕ) : ZMod p := ↑(carmichael k / d : ℕ)
noncomputable def bit (k : ℕ) (x : ZMod p) (d : ℕ) : ℝ :=
  if (k:ZMod p)*x = slopeVal p k d * (x-1) then 1 else 0
noncomputable def active (p k d : ℕ) : ℝ :=
  if (k:ZMod p) = slopeVal p k d then 0 else 1

lemma bit_le (k d : ℕ) (x : ZMod p) : |bit k x d| ≤ 1 := by
  unfold bit; split <;> norm_num

lemma root_sum {h : ZMod p} (hh : h ≠ 0) (c : ZMod p) :
    (∑ x : (ZMod p)ˣ, if c*x.val = h*(x.val-1) then (1:ℝ) else 0) =
      if c=h then 0 else 1 := by
  by_cases he : c=h
  · rw [if_pos he]
    apply sum_eq_zero
    intro x _
    refine if_neg (fun ht => hh ?_)
    rw [he] at ht
    linear_combination ht
  rw [if_neg he]
  have hd := sub_ne_zero.mpr he
  let u : (ZMod p)ˣ := Units.mk0 ((-h)/(c-h)) (div_ne_zero (neg_ne_zero.mpr hh) hd)
  have hu (x : (ZMod p)ˣ) : c*x.val = h*(x.val-1) ↔ x=u := by
    rw [Units.ext_iff]
    change _ ↔ x.val=(-h)/(c-h)
    rw [eq_div_iff hd]
    constructor <;> intro ht <;> linear_combination ht
  simp_rw [hu]
  simp

lemma bit_total (hc : p.Coprime (carmichael k)) (q : ℕ) :
    (∑ x : (ZMod p)ˣ, bit k x.val ((carmichael k).gcd (q-1))) =
      active p k ((carmichael k).gcd (q-1)) := by
  apply root_sum
  rw [slopeVal,Ne,ZMod.natCast_eq_zero_iff]
  exact (Fact.out : p.Prime).coprime_iff_not_dvd.mp
    (hc.of_dvd_right (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..)))

lemma bit_exact (hk : 0 < k) (hq : q.Prime) (hc : ¬q ∣ k) :
    bit k (q:ZMod p) ((carmichael k).gcd (q-1)) =
      if p ∣ gapPrime (k*q) then 1 else 0 := by
  have hp := Nat.gcd_pos_of_pos_left (q-1) (lam_pos hk)
  have he : carmichael (k*q) =
      (carmichael k / (carmichael k).gcd (q-1)) * (q-1) := by
    rw [carmichael_mul (hq.coprime_iff_not_dvd.mpr hc).symm,lam_prime_all hq]
    apply Nat.eq_of_mul_eq_mul_left hp
    rw [Nat.gcd_mul_lcm,←mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)]
  have hh : (gapPrime (k*q):ZMod p) =
      (k:ZMod p)*q - slopeVal p k ((carmichael k).gcd (q-1)) * ((q:ZMod p)-1) := by
    rw [gapPrime,Nat.cast_sub (lam_le_self (Nat.mul_pos hk hq.pos)),he,Nat.cast_mul,
      Nat.cast_mul,Nat.cast_sub hq.one_lt.le,Nat.cast_one]
    rfl
  unfold bit
  simp only [←ZMod.natCast_eq_zero_iff,hh,sub_eq_zero]
end ResidueRow

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace ResidueRow
variable {p k U V : ℕ} [Fact p.Prime]
noncomputable def observed (p k U V : ℕ) [Fact p.Prime] :=
  ∑ q ∈ primeSlice U V, bit k (q:ZMod p) ((carmichael k).gcd (q-1))/q
noncomputable def actual (p k U V : ℕ) :=
  mass ((primeSlice U V).filter fun q => p ∣ gapPrime (k*q))
noncomputable def prediction (p k U V : ℕ) :=
  rowAverage (active p k) (carmichael k) (primeSlice U V)/p.totient

lemma class_total (hu : p ≤ U) :
    ∑ x : (ZMod p)ˣ, rowAverage (bit k x.val) (carmichael k) (primeClass U V x) =
      observed p k U V := by
  simp only [rowAverage,primeClass,sum_filter]
  rw [sum_comm,observed]
  apply sum_congr rfl
  intro q hq
  obtain ⟨hl,_,hq⟩ := mem_primeSlice.mp hq
  have hc := hq.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (Fact.out : p.Prime).pos (hu.trans_lt hl))
  obtain ⟨x,hx⟩ := (ZMod.isUnit_iff_coprime q p).mpr hc
  rw [sum_eq_single x]
  · rw [if_pos hx.symm,hx]
  · intro y _ hy
    exact if_neg fun he => hy (Units.ext (he.symm.trans hx.symm))
  · simp

lemma class_model (hc : p.Coprime (carmichael k)) :
    ∑ x : (ZMod p)ˣ, rowAverage (bit k x.val) (carmichael k) (primeSlice U V)/p.totient =
      prediction p k U V := by
  rw [←Finset.sum_div,prediction]
  unfold rowAverage
  rw [sum_comm]
  simp_rw [←Finset.sum_div,bit_total hc]

lemma actual_error (p : ℕ) [Fact p.Prime] (hk : 0 < k) :
    |actual p k U V - observed p k U V| ≤ mass ((primeSlice U V).filter (· ∣ k)) := by
  rw [actual,mass,sum_filter,observed,←sum_sub_distrib,mass,sum_filter]
  refine (abs_sum_le_sum_abs ..).trans ?_
  apply sum_le_sum
  intro q hq
  by_cases hd : q ∣ k
  · rw [if_pos hd]
    unfold bit
    split_ifs <;> simp
  rw [if_neg hd,bit_exact hk (mem_primeSlice.mp hq).2.2 hd]
  split <;> simp

lemma predict_error (hk : 0 < k) (hu : p ≤ U) (hc : p.Coprime (carmichael k)) :
    |actual p k U V - prediction p k U V| ≤ mass ((primeSlice U V).filter (· ∣ k)) +
      ∑ x : (ZMod p)ˣ, residueError (carmichael k) U V x (bit k x.val) := by
  refine (abs_sub_le _ (observed p k U V) _).trans (add_le_add (actual_error _ hk) ?_)
  rw [←class_total hu,←class_model hc,←sum_sub_distrib]
  exact abs_sum_le_sum_abs .. 
end ResidueRow

namespace ResidueRow
lemma repeated_factor_mass {S : Finset ℕ} {U X : ℕ} (hs : S ⊆ Icc 1 X) (hu : 0 < U)
    {V : ℕ → ℕ} (hv : ∀ k ∈ S, V k ≤ X) :
    (∑ k ∈ S, mass ((primeSlice U (V k)).filter (· ∣ k))/k) ≤ mass (Icc 1 X)/U := by
  have hh (k : ℕ) (hk : k ∈ S) : mass ((primeSlice U (V k)).filter (· ∣ k))/k ≤
      ∑ q ∈ abovePrimes X U, if q ∣ k then (1/(k:ℝ))/q else 0 := by
    have he : primeSlice U (V k) ⊆ abovePrimes X U := by
      intro q hq
      obtain ⟨hl,ha,hq⟩ := mem_primeSlice.mp hq
      exact abovePrimes_spec.mpr ⟨ha.trans (hv k hk),hq,hl⟩
    refine (div_le_div_of_nonneg_right (mass_mono (filter_subset_filter (· ∣ k) he)) (Nat.cast_nonneg _)).trans_eq ?_
    rw [mass,Finset.sum_div,sum_filter]
    apply sum_congr rfl
    intro q _
    rw [div_right_comm]
  refine (sum_le_sum hh).trans ?_
  rw [sum_comm,show mass (Icc 1 X)/(U:ℝ) = mass (Icc 1 X)*(1/(U:ℝ)) by ring]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (abovePrimes_sum X hu) (mass_nonneg _))
  rw [mul_sum]
  apply sum_le_sum
  intro q hq
  have hp := (abovePrimes_spec.mp hq).2.1
  have h0 := hp.pos
  have h1 : 0 < q-1 := by have := hp.two_le;omega
  rw [←sum_filter,←Finset.sum_div]
  refine (div_le_div_of_nonneg_right ((mass_mono (filter_subset_filter (q ∣ ·) hs)).trans
    (divisiblePart_mass X h0)) (Nat.cast_nonneg _)).trans ?_
  rw [←mul_div_assoc,mul_one,←div_div]
  exact div_le_div_of_nonneg_left (div_nonneg (mass_nonneg _) (Nat.cast_nonneg _))
    (by positivity) (Nat.cast_le.mpr (Nat.sub_le ..))
end ResidueRow

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace ResidueRow
theorem mean_error {p m n : ℕ} [Fact p.Prime] (hm : MixScale m n)
    (hp : p ≤ n^(m+5)) (hu : p ≤ apStart n)
    {S : Finset ℕ} (hs : S ⊆ cyclicInputs (apMax n)) (hc : ∀ k ∈ S, p.Coprime (carmichael k))
    {V : ℕ → ℕ} (hv : ∀ k ∈ S, apStart n ≤ V k ∧ V k ≤ apMax n) :
    (∑ k ∈ S, |actual p k (apStart n) (V k) - prediction p k (apStart n) (V k)| / k) ≤
      mass (Icc 1 (apMax n))*(1/(apStart n:ℝ)+(p.totient:ℝ)/(n:ℝ)^m) := by
  have hh := sum_le_sum (s:=S) fun k hk => div_le_div_of_nonneg_right
    (predict_error (V:=V k) (cyclic_mem.mp (hs hk)).1.1 hu (hc k hk)) (Nat.cast_nonneg (α:=ℝ) k)
  simp only [add_div,Finset.sum_div] at hh
  rw [sum_add_distrib,sum_comm (t:=univ)] at hh
  have hr := repeated_factor_mass (show S ⊆ Icc 1 (apMax n) from fun k hk =>
    mem_Icc.mpr (cyclic_mem.mp (hs hk)).1) (lt_of_lt_of_le (Fact.out : p.Prime).pos hu)
      (V:=V) (fun k hk => (hv k hk).2)
  have he := sum_le_sum (s:=univ) fun (x : (ZMod p)ˣ) _ =>
    hm p hp S hs hc V hv (fun _ => x) (fun k => bit k x.val) (fun k _ j => bit_le k j x.val)
  rw [sum_const,nsmul_eq_mul,card_univ,ZMod.card_units_eq_totient] at he
  refine hh.trans ((add_le_add hr he).trans_eq ?_)
  ring
end ResidueRow

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace ResidueRow
lemma price_cut (j : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, p ≤ n^j →
      p ≤ apStart n ∧ 1/(apStart n:ℝ) + (p.totient:ℝ)/(n:ℝ)^(2*j+1) ≤ 1/(n:ℝ)^j := by
  filter_upwards [apStart_large,two_dominates_pow j,eventually_ge_atTop 2] with n ha ht hn p hp
  have h2 := sizeR_two (n^2/8)
  have hx : 0 < apStart n := lt_of_lt_of_le (by decide) h2
  have hx' := Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr hx : (0:ℝ)<apStart n)
  have hu := pow_le_pow_right₀ (one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n:=n))
    (by decide : 2 ≤ 46)
  have hh : 4*(n:ℝ)^j ≤ apStart n := by linarith only [ht,ha,hx',hu]
  have hd : (p.totient:ℝ) ≤ (n:ℝ)^j := by exact_mod_cast (Nat.totient_le _).trans hp
  constructor
  · exact hp.trans (by exact_mod_cast (show (n:ℝ)^j ≤ apStart n by linarith))
  have hh1 : 1/(apStart n:ℝ) ≤ 1/(2*(n:ℝ)^j) := one_div_le_one_div_of_le
    (by positivity) (by linarith)
  have hh2 : (p.totient:ℝ)/(n:ℝ)^(2*j+1) ≤ 1/(2*(n:ℝ)^j) := by
    rw [pow_succ,mul_comm 2 j,pow_mul]
    have he : (2:ℝ) ≤ n := by exact_mod_cast hn
    field_simp
    nlinarith
  exact (add_le_add hh1 hh2).trans_eq (by field_simp <;> ring)

end ResidueRow

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace GeneralRow
variable {p k q : ℕ} [NeZero p]

def slopeVal (p k d : ℕ) : ZMod p := ↑(carmichael k / d : ℕ)
noncomputable def bit (k : ℕ) (x : ZMod p) (d : ℕ) : ℝ :=
  if (k:ZMod p)*x = slopeVal p k d * (x-1) then 1 else 0
noncomputable def active (p k d : ℕ) : ℝ :=
  if IsUnit (slopeVal p k d - (k:ZMod p)) then 1 else 0

lemma bit_le (k d : ℕ) (x : ZMod p) : |bit k x d| ≤ 1 := by
  unfold bit; split <;> norm_num

lemma root_sum {h : ZMod p} (hh : IsUnit h) (c : ZMod p) :
    (∑ x : (ZMod p)ˣ, if c*x.val = h*(x.val-1) then (1:ℝ) else 0) =
      if IsUnit (h-c) then 1 else 0 := by
  have eh (x : (ZMod p)ˣ) : c*x.val = h*(x.val-1) ↔ (h-c)*x.val=h := by
    constructor <;> intro hx <;> linear_combination -hx
  simp_rw [eh]
  split
  next hu =>
    obtain ⟨u,hu⟩ := hu
    obtain ⟨w,rfl⟩ := hh
    have he (x : (ZMod p)ˣ) : (w.val-c)*x.val=w.val ↔ x=u⁻¹*w := by
      rw [←hu,←Units.val_mul,←Units.ext_iff,eq_inv_mul_iff_mul_eq]
    simp_rw [he]
    simp
  next hn =>
    apply sum_eq_zero
    intro x _
    refine if_neg (fun he => hn ?_)
    have ht : IsUnit ((h-c)*x.val) := he.symm ▸ hh
    exact isUnit_of_mul_isUnit_left ht

lemma bit_total (hc : p.Coprime (carmichael k)) (q : ℕ) :
    (∑ x : (ZMod p)ˣ, bit k x.val ((carmichael k).gcd (q-1))) =
      active p k ((carmichael k).gcd (q-1)) := by
  have hh : IsUnit (slopeVal p k ((carmichael k).gcd (q-1))) :=
    (ZMod.isUnit_iff_coprime _ _).mpr
      (hc.of_dvd_right (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..))).symm
  unfold bit active
  have he := root_sum hh (k:ZMod p)
  split_ifs at he ⊢ with h <;> first | exact he | contradiction

lemma bit_exact (hk : 0 < k) (hq : q.Prime) (hc : ¬q ∣ k) :
    bit k (q:ZMod p) ((carmichael k).gcd (q-1)) =
      if p ∣ gapPrime (k*q) then 1 else 0 := by
  have hp := Nat.gcd_pos_of_pos_left (q-1) (lam_pos hk)
  have he : carmichael (k*q) =
      (carmichael k / (carmichael k).gcd (q-1)) * (q-1) := by
    rw [carmichael_mul (hq.coprime_iff_not_dvd.mpr hc).symm,lam_prime_all hq]
    apply Nat.eq_of_mul_eq_mul_left hp
    rw [Nat.gcd_mul_lcm,←mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)]
  have hh : (gapPrime (k*q):ZMod p) =
      (k:ZMod p)*q - slopeVal p k ((carmichael k).gcd (q-1)) * ((q:ZMod p)-1) := by
    rw [gapPrime,Nat.cast_sub (lam_le_self (Nat.mul_pos hk hq.pos)),he,Nat.cast_mul,
      Nat.cast_mul,Nat.cast_sub hq.one_lt.le,Nat.cast_one]
    rfl
  unfold bit
  simp only [←ZMod.natCast_eq_zero_iff,hh,sub_eq_zero]

end GeneralRow
namespace GeneralRow
variable {p k U V : ℕ} [NeZero p]
noncomputable def observed (p k U V : ℕ) [NeZero p] :=
  ∑ q ∈ primeSlice U V, bit k (q:ZMod p) ((carmichael k).gcd (q-1))/q
open ResidueRow (actual)
noncomputable def prediction (p k U V : ℕ) :=
  rowAverage (active p k) (carmichael k) (primeSlice U V)/p.totient

lemma class_total (hu : p ≤ U) :
    ∑ x : (ZMod p)ˣ, rowAverage (bit k x.val) (carmichael k) (primeClass U V x) =
      observed p k U V := by
  simp only [rowAverage,primeClass,sum_filter]
  rw [sum_comm,observed]
  apply sum_congr rfl
  intro q hq
  obtain ⟨hl,_,hq⟩ := mem_primeSlice.mp hq
  have hc := hq.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (NeZero.pos p) (hu.trans_lt hl))
  obtain ⟨x,hx⟩ := (ZMod.isUnit_iff_coprime q p).mpr hc
  rw [sum_eq_single x]
  · rw [if_pos hx.symm,hx]
  · intro y _ hy
    exact if_neg fun he => hy (Units.ext (he.symm.trans hx.symm))
  · simp

lemma class_model (hc : p.Coprime (carmichael k)) :
    ∑ x : (ZMod p)ˣ, rowAverage (bit k x.val) (carmichael k) (primeSlice U V)/p.totient =
      prediction p k U V := by
  rw [←Finset.sum_div,prediction]
  unfold rowAverage
  rw [sum_comm]
  simp_rw [←Finset.sum_div,bit_total hc]

lemma actual_error (p : ℕ) [NeZero p] (hk : 0 < k) :
    |actual p k U V - observed p k U V| ≤ mass ((primeSlice U V).filter (· ∣ k)) := by
  rw [actual,mass,sum_filter,observed,←sum_sub_distrib,mass,sum_filter]
  refine (abs_sum_le_sum_abs ..).trans ?_
  apply sum_le_sum
  intro q hq
  by_cases hd : q ∣ k
  · rw [if_pos hd]
    unfold bit
    split_ifs <;> simp
  rw [if_neg hd,bit_exact hk (mem_primeSlice.mp hq).2.2 hd]
  split <;> simp

lemma predict_error (hk : 0 < k) (hu : p ≤ U) (hc : p.Coprime (carmichael k)) :
    |actual p k U V - prediction p k U V| ≤ mass ((primeSlice U V).filter (· ∣ k)) +
      ∑ x : (ZMod p)ˣ, residueError (carmichael k) U V x (bit k x.val) := by
  refine (abs_sub_le _ (observed p k U V) _).trans (add_le_add (actual_error _ hk) ?_)
  rw [←class_total hu,←class_model hc,←sum_sub_distrib]
  exact abs_sum_le_sum_abs .. 

end GeneralRow

namespace GeneralRow
theorem mean_error {p m n : ℕ} [NeZero p] (hm : MixScale m n)
    (hp : p ≤ n^(m+5)) (hu : p ≤ apStart n)
    {S : Finset ℕ} (hs : S ⊆ cyclicInputs (apMax n)) (hc : ∀ k ∈ S, p.Coprime (carmichael k))
    {V : ℕ → ℕ} (hv : ∀ k ∈ S, apStart n ≤ V k ∧ V k ≤ apMax n) :
    (∑ k ∈ S, |ResidueRow.actual p k (apStart n) (V k) - prediction p k (apStart n) (V k)| / k) ≤
      mass (Icc 1 (apMax n))*(1/(apStart n:ℝ)+(p.totient:ℝ)/(n:ℝ)^m) := by
  have hh := sum_le_sum (s:=S) fun k hk => div_le_div_of_nonneg_right
    (predict_error (V:=V k) (cyclic_mem.mp (hs hk)).1.1 hu (hc k hk)) (Nat.cast_nonneg (α:=ℝ) k)
  simp only [add_div,Finset.sum_div] at hh
  rw [sum_add_distrib,sum_comm (t:=univ)] at hh
  have hr := ResidueRow.repeated_factor_mass (show S ⊆ Icc 1 (apMax n) from fun k hk =>
    mem_Icc.mpr (cyclic_mem.mp (hs hk)).1) (lt_of_lt_of_le (NeZero.pos p) hu)
      (V:=V) (fun k hk => (hv k hk).2)
  have he := sum_le_sum (s:=univ) fun (x : (ZMod p)ˣ) _ =>
    hm p hp S hs hc V hv (fun _ => x) (fun k => bit k x.val) (fun k _ j => bit_le k j x.val)
  rw [sum_const,nsmul_eq_mul,card_univ,ZMod.card_units_eq_totient] at he
  refine hh.trans ((add_le_add hr he).trans_eq ?_)
  ring

end GeneralRow

namespace GeneralRow
def DivisorApprox (j n : ℕ) := ∀ p : ℕ, 0 < p → p ≤ n^j →
    ∀ S : Finset ℕ, S ⊆ cyclicInputs (apMax n) → (∀ k ∈ S, p.Coprime (carmichael k)) →
    ∀ V : ℕ → ℕ, (∀ k ∈ S, apStart n ≤ V k ∧ V k ≤ apMax n) →
    (∑ k ∈ S, |ResidueRow.actual p k (apStart n) (V k) - prediction p k (apStart n) (V k)| / k) ≤
      mass (Icc 1 (apMax n))/(n:ℝ)^j

theorem divisorApprox_frequent (j : ℕ) : ∃ᶠ n : ℕ in atTop, DivisorApprox j n := by
  refine ((mixScale_frequent (2*j+1)).and_eventually ((ResidueRow.price_cut j).and
    (eventually_ge_atTop 1))).mono ?_
  rintro n ⟨hm,hh,hn⟩ p hp hu S hs hc V hv
  have : NeZero p := ⟨hp.ne'⟩
  obtain ⟨hl,he⟩ := hh p hu
  have hb := hu.trans (Nat.pow_le_pow_right hn (by omega : j ≤ 2*j+1+5))
  exact (mean_error hm hb hl hs hc hv).trans
    ((mul_le_mul_of_nonneg_left he (mass_nonneg _)).trans_eq (by rw [←mul_div_assoc,mul_one]))

end GeneralRow

namespace GeneralRow
open ResidueRow (actual)

noncomputable def jointError (j n : ℕ) (S : Finset ℕ) (V : ℕ → ℕ) : ℝ :=
  ∑ k ∈ S, ∑ d ∈ Icc 1 (n^j) with d.Coprime (carmichael k),
      |actual d k (apStart n) (V k) - prediction d k (apStart n) (V k)| / k

theorem jointError_bound {j n : ℕ} (hn : 1 ≤ n) (h : DivisorApprox (2*j) n)
    {S : Finset ℕ} (hs : S ⊆ cyclicInputs (apMax n)) {V : ℕ → ℕ}
    (hv : ∀ k ∈ S, apStart n ≤ V k ∧ V k ≤ apMax n) :
    jointError j n S V ≤ mass (Icc 1 (apMax n))/(n:ℝ)^j := by
  have hh := sum_le_sum (s:=Icc 1 (n^j)) (fun d hd =>
    h d (mem_Icc.mp hd).1 ((mem_Icc.mp hd).2.trans
      (Nat.pow_le_pow_right hn (by omega : j ≤ 2*j)))
      (S.filter (fun k => d.Coprime (carmichael k))) ((filter_subset _ _).trans hs)
      (fun _ hk => (mem_filter.mp hk).2) V (fun k hk => hv k (mem_filter.mp hk).1))
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,Nat.cast_pow,mul_comm 2 j,
    pow_mul] at hh
  simp only [sum_filter] at hh
  unfold jointError
  simp only [sum_filter]
  rw [sum_comm]
  refine hh.trans_eq ?_
  field_simp

theorem jointError_frequent (j : ℕ) : ∃ᶠ n : ℕ in atTop,
    ∀ S : Finset ℕ, S ⊆ cyclicInputs (apMax n) → ∀ V : ℕ → ℕ,
      (∀ k ∈ S, apStart n ≤ V k ∧ V k ≤ apMax n) →
      jointError j n S V ≤ mass (Icc 1 (apMax n))/(n:ℝ)^j := by
  exact ((divisorApprox_frequent (2*j)).and_eventually (eventually_ge_atTop 1)).mono
    (fun _ h _ hs _ hv => jointError_bound h.2 h.1 hs hv)
end GeneralRow

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace ShiftedRow
open GeneralRow (slopeVal root_sum)
variable {p c k U V : ℕ} [NeZero p]
noncomputable def bit (c k : ℕ) (x : ZMod p) (d : ℕ) : ℝ :=
  if (c:ZMod p)*x = slopeVal p k d * (x-1) then 1 else 0
noncomputable def active (p c k d : ℕ) : ℝ :=
  if IsUnit (slopeVal p k d - (c:ZMod p)) then 1 else 0

lemma bit_le (c k d : ℕ) (x : ZMod p) : |bit c k x d| ≤ 1 := by
  unfold bit; split <;> norm_num

lemma bit_total (hc : p.Coprime (carmichael k)) (q : ℕ) :
    (∑ x : (ZMod p)ˣ, bit c k x.val ((carmichael k).gcd (q-1))) =
      active p c k ((carmichael k).gcd (q-1)) := by
  have hh : IsUnit (slopeVal p k ((carmichael k).gcd (q-1))) :=
    (ZMod.isUnit_iff_coprime _ _).mpr
      (hc.of_dvd_right (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..))).symm
  unfold bit active
  have he := root_sum hh (c:ZMod p)
  split_ifs at he ⊢ with h <;> first | exact he | contradiction

noncomputable def observed (p c k U V : ℕ) [NeZero p] :=
  ∑ q ∈ primeSlice U V, bit c k (q:ZMod p) ((carmichael k).gcd (q-1))/q
open ResidueRow (actual)
noncomputable def prediction (p c k U V : ℕ) :=
  rowAverage (active p c k) (carmichael k) (primeSlice U V)/p.totient

lemma class_total (hu : p ≤ U) :
    ∑ x : (ZMod p)ˣ, rowAverage (bit c k x.val) (carmichael k) (primeClass U V x) =
      observed p c k U V := by
  simp only [rowAverage,primeClass,sum_filter]
  rw [sum_comm,observed]
  apply sum_congr rfl
  intro q hq
  obtain ⟨hl,_,hq⟩ := mem_primeSlice.mp hq
  have hc := hq.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (NeZero.pos p) (hu.trans_lt hl))
  obtain ⟨x,hx⟩ := (ZMod.isUnit_iff_coprime q p).mpr hc
  rw [sum_eq_single x]
  · rw [if_pos hx.symm,hx]
  · intro y _ hy
    exact if_neg fun he => hy (Units.ext (he.symm.trans hx.symm))
  · simp

lemma class_model (hc : p.Coprime (carmichael k)) :
    ∑ x : (ZMod p)ˣ, rowAverage (bit c k x.val) (carmichael k) (primeSlice U V)/p.totient =
      prediction p c k U V := by
  rw [←Finset.sum_div,prediction]
  unfold rowAverage
  rw [sum_comm]
  simp_rw [←Finset.sum_div,bit_total hc]

lemma predict_error (hu : p ≤ U) (hc : p.Coprime (carmichael k)) :
    |observed p c k U V - prediction p c k U V| ≤
      ∑ x : (ZMod p)ˣ, residueError (carmichael k) U V x (bit c k x.val) := by
  rw [←class_total hu,←class_model hc,←sum_sub_distrib]
  exact abs_sum_le_sum_abs ..

theorem mean_error {m n : ℕ} (hm : MixScale m n)
    (hp : p ≤ n^(m+5)) (hu : p ≤ apStart n)
    {S : Finset ℕ} (hs : S ⊆ cyclicInputs (apMax n)) (hc : ∀ k ∈ S, p.Coprime (carmichael k))
    {V : ℕ → ℕ} (hv : ∀ k ∈ S, apStart n ≤ V k ∧ V k ≤ apMax n) (C : ℕ → ℕ) :
    (∑ k ∈ S, |observed p (C k) k (apStart n) (V k) - prediction p (C k) k (apStart n) (V k)| / k) ≤
      (p.totient:ℝ)*(mass (Icc 1 (apMax n))/(n:ℝ)^m) := by
  have hh := sum_le_sum (s:=S) fun k hk => div_le_div_of_nonneg_right
    (predict_error (V:=V k) (c:=C k) hu (hc k hk)) (Nat.cast_nonneg (α:=ℝ) k)
  simp only [Finset.sum_div] at hh
  rw [sum_comm (t:=univ)] at hh
  have he := sum_le_sum (s:=univ) fun (x : (ZMod p)ˣ) _ =>
    hm p hp S hs hc V hv (fun _ => x) (fun k => bit (C k) k x.val) (fun k _ j => bit_le (C k) k j x.val)
  rw [sum_const,nsmul_eq_mul,card_univ,ZMod.card_units_eq_totient] at he
  exact hh.trans he
end ShiftedRow

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

def ControlledModuli (j n : ℕ) : Prop :=
    ∀ S : Finset ℕ, S ⊆ cyclicInputs (apMax n) → ∀ V : ℕ → ℕ,
      (∀ k ∈ S, apStart n ≤ V k ∧ V k ≤ apMax n) →
      GeneralRow.jointError j n S V ≤ mass (Icc 1 (apMax n))/(n:ℝ)^j

theorem main_of_sieved_blocks (j : ℕ)
    (h : ∀ᶠ n : ℕ in atTop, ControlledModuli j n → ∀ x : ℕ,
      sizeR (n^2/4) < x → x ≤ apMax n →
        512*scalePrice (n^2)*halfIncrease (twoError firstLog) x ≤ x) :
    {n : ℕ | 1 ≤ n ∧ a n = prime n ^ 2}.Infinite := by
  by_contra hf
  have ht := squareNat_top.eventually (firstLog_credit.local_excess (Set.not_infinite.mp hf))
  obtain ⟨n,hc,hb,x,hl,hu,he⟩ := ((GeneralRow.jointError_frequent j).and_eventually (h.and ht)).exists
  exact he.not_ge (hb hc x hl hu)

end OMA.A277312
open OMA.A277312 in
theorem OMA.solution : type_of% @OMA.S_oeis_a277312.main := by
  apply main_of_sieved_blocks 16
