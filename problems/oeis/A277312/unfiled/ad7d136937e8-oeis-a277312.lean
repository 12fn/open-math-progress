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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c660daf760d1c8aed5f8ff31efbf604df996df5e/proofs/oeis-a301587.R1.H2.lean#L1964-L2067
private noncomputable def weight (d : ℕ) := (d:ℝ)⁻¹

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
open Finset Filter Real ArithmeticFunction

noncomputable def pool (R : ℕ) := Nat.primesLE ⌊(sizeR R:ℝ)/2⌋₊

end OMA.A277312
namespace OMA.A277312
open ArithmeticFunction Finset Filter Real OMA.S_oeis_a277312

def loss (S : Finset ℕ) (k : ℕ) := ∏ l ∈ S, l^(cnt l k - 1)

lemma sqfree_lcm {k : ℕ} (hs : Squarefree k) :
    carmichael k = k.primeFactors.lcm carmichael := by
  have hp : (k.primeFactors : Set ℕ).Pairwise (Function.onFun Nat.Coprime id) :=
    fun _ hi _ hj he => (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hi)
      (Nat.prime_of_mem_primeFactors hj)).mpr he
  simpa [Nat.prod_primeFactors_of_squarefree hs] using carmichael_finsetProd hp

lemma divides_lam {k l : ℕ} (ho : Odd k) (hl : Nat.Prime l) (hc : 0 < cnt l k) :
    l ∣ carmichael k := by
  obtain ⟨q,hq⟩ := card_pos.mp hc
  obtain ⟨hm,he⟩ := mem_filter.mp hq
  have hp := Nat.prime_of_mem_primeFactors hm
  have hd := Nat.dvd_of_mem_primeFactors hm
  have hq2 : q ≠ 2 := by rintro rfl; rw [Nat.odd_iff] at ho; omega
  apply dvd_trans _ (carmichael_dvd hd)
  rw [lam_prime hp hq2,← Nat.modEq_iff_dvd' hp.one_lt.le]
  exact (show q ≡ 1 [MOD l] from he.trans (Nat.mod_eq_of_lt hl.one_lt).symm).symm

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

noncomputable def drift (R : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ p ∈ Nat.primesLE (sizeR R), (Real.exp (f p) / p - (p:ℝ)⁻¹)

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

lemma prime_mass_scale :
    ∀ᶠ R : ℕ in atTop, (∑ p ∈ Nat.primesLE (sizeR R), 1 / (p:ℝ)) ≤ 5*R + 7 := by
  filter_upwards [loglog_upper,log_size_top.eventually (eventually_ge_atTop 1),
    size_tendsto.eventually (eventually_ge_atTop 2)] with R hu hl hx
  have h := Real.log_le_log (by positivity : 0 < 1 + Real.log (sizeR R))
    (show 1+Real.log (sizeR R) ≤ 2*Real.log (sizeR R) by linarith)
  rw [Real.log_mul (by norm_num) (by linarith)] at h
  linarith [Real.log_two_lt_d9,prime_mass_upper hx]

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
open Finset Filter Real ArithmeticFunction

noncomputable def cost := (64:ℝ) * (2020*Real.exp 24)^3 * 4000^2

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

def Sound (Q : ℝ) (l : ℕ) :=
  ∀ χ : DirichletCharacter ℂ l, χ ≠ 1 → ∀ s : ℝ, 1 < s → s ≤ testPoint Q →
    1/Q^12 ≤ ‖value χ s‖

lemma test_gt {Q : ℝ} (hq : 2 ≤ Q) : 1 < testPoint Q := by
  have : 0 < Q := by linarith
  unfold testPoint
  exact lt_add_of_pos_right _ (by positivity)

lemma small_value {Q : ℝ} (hq : 2 ≤ Q) {l : ℕ} [NeZero l]
    (hl : (l:ℝ) ≤ Q) (h : ¬ Sound Q l) :
    ∃ χ : DirichletCharacter ℂ l, χ ≠ 1 ∧ ‖value χ (testPoint Q)‖ ≤ 2/Q^12 := by
  unfold Sound at h
  push Not at h
  obtain ⟨χ,hχ,s,hs,ht,hm⟩ := h
  refine ⟨χ,hχ,?_⟩
  have hq0 : 0 < Q := by linarith
  have h1 : testPoint Q - s ≤ 1/Q^16 := by unfold testPoint; linarith
  have h2 : 2*l*(testPoint Q - s) ≤ 1/Q^12 := by
    calc
      _ ≤ 2*Q*(1/Q^16) := by gcongr
      _ ≤ _ := by
        field_simp
        nlinarith [pow_le_pow_right₀ (show 1 ≤ Q by linarith) (show 1 ≤ 3 by decide)]
  rw [show 2/Q^12 = 1/Q^12 + 1/Q^12 by ring]
  linarith only [h2,hm,value_diff hχ hs ht,norm_sub_norm_le (value χ (testPoint Q)) (value χ s),
    norm_sub_rev (value χ (testPoint Q)) (value χ s)]

end OMA.A277312
namespace OMA.A277312
open Finset Filter ArithmeticFunction

lemma Sound.logsum {l : ℕ} [NeZero l] (hl : l.Prime) {Q : ℝ} (hq : 2 ≤ Q)
    (h : Sound Q l) {s : ℝ} (hs : 1 < s) (hs' : s ≤ 2) (ht : s ≤ testPoint Q) :
    Real.log (1/(s-1)) - (Real.log 2 + ((l-1:ℕ):ℝ)*(12*Real.log Q)) ≤
      ∑ χ : DirichletCharacter ℂ l, Real.log ‖LSeries (fun n : ℕ => χ n) (s:ℂ)‖ := by
  classical
  let A := univ.erase (1 : DirichletCharacter ℂ l)
  have hQ : 0 < Q := by linarith
  have hb (χ : DirichletCharacter ℂ l) (hχ : χ ∈ A) :
      -(12*Real.log Q) ≤ Real.log ‖LSeries (fun n : ℕ => χ n) (s:ℂ)‖ := by
    have hu := Real.log_le_log (by positivity : 0 < 1/Q^12) (h χ (mem_erase.mp hχ).1 s hs ht)
    rw [one_div,Real.log_inv,Real.log_pow] at hu
    norm_num only [Nat.cast_ofNat] at hu
    exact hu
  have hu := sum_le_sum hb
  rw [sum_const,nsmul_eq_mul] at hu
  have hcard : (A.card:ℝ) ≤ (↑(l-1:ℕ):ℝ) := by
    have hh := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ l
    rw [Nat.card_eq_fintype_card,Nat.totient_prime hl] at hh
    exact_mod_cast ((card_le_univ A).trans_eq hh)
  have hle := mul_le_mul_of_nonneg_right hcard
    (show 0 ≤ 12*Real.log Q from mul_nonneg (by norm_num) (Real.log_nonneg (by linarith)))
  rw [← add_sum_erase _ _ (mem_univ (1 : DirichletCharacter ℂ l))]
  unfold A at hu hle
  linarith only [Erdos980Mertens.principal_lb hl s hs hs',hu,hle]

lemma Sound.mertens {l X : ℕ} (hl : l.Prime) {Q : ℝ} (hq : 2 ≤ Q)
    (h : Sound Q l) (hx : 3 ≤ X) (hsize : Q^16 ≤ Real.log X) :
    Real.log (Real.log X) / l - (15 + 12 * Real.log Q) ≤
      ∑ p ∈ (Nat.primesLE X).filter (fun p => p%l=1), (1:ℝ)/p := by
  have : NeZero l := ⟨hl.ne_zero⟩
  have h0 : 0 < Q := by linarith
  have hg := Erdos980Mertens.mertens_of_estimate hl
    (Real.log 2 + ((l-1:ℕ):ℝ)*(12*Real.log Q)) X (by exact_mod_cast hx) (by
      intro s hs hs' he
      refine h.logsum hl hq hs hs' ?_
      rw [he,testPoint]
      exact add_le_add_right (one_div_le_one_div_of_le (by positivity) hsize) _)
  rw [Nat.floor_natCast] at hg
  have h1 : 1 ≤ ((l-1:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ l-1 by have := hl.two_le; omega)
  have h2 : (0:ℝ) < ((l-1:ℕ):ℝ) := by linarith
  have h3 : Real.log (Real.log X) / l ≤ 1 / (↑(l-1:ℕ):ℝ) * Real.log (Real.log X) := by
    rw [one_div,inv_mul_eq_div]
    apply div_le_div_of_nonneg_left _ h2 (by exact_mod_cast Nat.sub_le l 1)
    exact Real.log_nonneg ((one_le_pow₀ (show 1 ≤ Q by linarith)).trans hsize)
  have h4 : (Real.log 2 + ((l-1:ℕ):ℝ)*(12*Real.log Q)) / ((l-1:ℕ):ℝ) ≤
      1 + 12 * Real.log Q := by
    rw [div_le_iff₀ h2]
    linarith [Real.log_two_lt_d9]
  exact le_trans (by linarith only [h3,h4]) hg

end OMA.A277312
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

lemma sqrt_top : Tendsto Nat.sqrt atTop atTop :=
  tendsto_atTop.2 fun n => (eventually_ge_atTop (n*n)).mono fun _ h => Nat.le_sqrt.mpr h

lemma sqrt_four {R : ℕ} (h : 2 ≤ R.sqrt) : R ≤ R.sqrt^4 := by
  have hh : R.sqrt.succ ≤ R.sqrt^2 := by nlinarith
  exact (Nat.lt_succ_sqrt' R).le.trans ((Nat.pow_le_pow_left hh 2).trans_eq (by ring))

lemma log_sqrt {R : ℕ} (h : 2 ≤ R.sqrt) :
    Real.log R ≤ 4*Real.log R.sqrt := by
  have hR := h.trans (Nat.sqrt_le_self R)
  have hh := Real.log_le_log (by positivity : (0:ℝ) < R)
    (by exact_mod_cast sqrt_four h : (R:ℝ) ≤ (R.sqrt:ℝ)^4)
  rw [Real.log_pow] at hh
  norm_num at hh
  exact hh

lemma root_size : ∀ᶠ R : ℕ in atTop, (R.sqrt:ℝ)^16 ≤ Real.log (sizeR R) := by
  filter_upwards [sqrt_top.eventually (eventually_ge_atTop 2),
    sqrt_top.eventually (log_error (c:=1/100) (by norm_num) 10),
    log_size_top.eventually (eventually_gt_atTop 0)] with R hr he hx
  refine (Real.log_le_log_iff (by positivity) hx).mp ?_
  rw [Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [he,loglog_range R,show (R.sqrt:ℝ) ≤ R by exact_mod_cast Nat.sqrt_le_self R,
    Nat.cast_nonneg (α:=ℝ) R]

open scoped Classical in
noncomputable def smallMods (R : ℕ) :=
  (Nat.primesLE R.sqrt).filter (Sound R.sqrt)

lemma small_mem {l R : ℕ} :
    l ∈ smallMods R ↔ l.Prime ∧ l ≤ R.sqrt ∧ Sound R.sqrt l := by
  classical
  simp only [smallMods,mem_filter,Nat.mem_primesLE]
  tauto

lemma small_drift :
    ∀ᶠ R : ℕ in atTop, ∀ l ∈ smallMods R,
    (R:ℝ)/l + (∑ p ∈ Nat.primesLE (sizeR R), (wt l p - (p:ℝ)⁻¹)) ≤
      -(12*Real.log R) := by
  filter_upwards [sqrt_top.eventually (eventually_ge_atTop 2),
    sqrt_top.eventually (log_error (c:=1/100) (by norm_num) 10),root_size,
    size_tendsto.eventually (eventually_ge_atTop 3)] with R hr he hx hX l hl
  obtain ⟨hp,hq,hs⟩ := small_mem.mp hl
  have h1 := hs.mertens hp (by exact_mod_cast hr) hX hx
  have h2 := wt_diff l (sizeR R)
  have h3 : (5:ℝ)/2 * (R+1) / l ≤ Real.log (Real.log (sizeR R)) / l :=
    div_le_div_of_nonneg_right (loglog_range R) (by positivity)
  have hl' : (0:ℝ) < l := by exact_mod_cast hp.pos
  have h4 : (R:ℝ)/l - 1/2 * ((5:ℝ)/2 * (R+1) / l) ≤ -(R.sqrt:ℝ)/4 := by
    have hh : (R.sqrt:ℝ)*l ≤ R := by
      exact_mod_cast (Nat.mul_le_mul_left R.sqrt hq).trans (Nat.sqrt_le R)
    field_simp
    linarith only [hh]
  linarith only [h1,h2,h3,h4,he,log_sqrt hr,log_nat_nonneg R.sqrt]

end OMA.A277312
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

lemma uniform_few :
    ∀ᶠ R : ℕ in atTop, ∀ Y ≤ sizeR R, ∀ l ∈ smallMods R, ∀ V : ℕ,
      fewMass Y V R l ≤ Real.exp 5 / (R:ℝ)^12 * Real.log (sizeR R) := by
  filter_upwards [small_drift,size_tendsto.eventually (eventually_ge_atTop 2),
    log_size_top.eventually (eventually_ge_atTop 1),eventually_ge_atTop 1]
    with R hh hx hl hr Y hy l hl' V
  let X := sizeR R
  have ht := le_trans (few_bound (X:=X) (V:=V) (R:=R) (small_mem.mp hl').1)
    (mul_le_mul_of_nonneg_left (weight_prod hx (wt l)
      (fun p => by unfold wt; positivity)) (Real.exp_pos _).le)
  rw [← mul_assoc,← Real.exp_add] at ht
  have h1 : Real.exp 4 * (1 + Real.log X) ≤ Real.exp 5 * Real.log X := by
    rw [show (5:ℝ) = 4+1 by norm_num,Real.exp_add,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith [Real.exp_one_gt_d9]) (Real.exp_pos _).le
  refine (fewMass_mono hy).trans (ht.trans ((mul_le_mul (Real.exp_le_exp.mpr (hh l hl'))
    h1 (by have := log_nat_nonneg X; positivity) (Real.exp_pos _).le).trans ?_))
  have he : Real.exp (12 * Real.log R) = (R:ℝ)^12 := by
    simpa using (Real.exp_nat_mul (Real.log R) 12).trans
      (congrArg (fun x : ℝ => x^12) (Real.exp_log (by positivity : 0 < (R:ℝ))))
  rw [Real.exp_neg,he,← mul_assoc,mul_comm ((R:ℝ)^12)⁻¹,← div_eq_mul_inv]

lemma smallMods_card (R : ℕ) : (smallMods R).card ≤ R := by
  have h : smallMods R ⊆ Icc 1 R := by
    intro l hl
    obtain ⟨hp,hle,_⟩ := small_mem.mp hl
    exact mem_Icc.mpr ⟨hp.pos,hle.trans (Nat.sqrt_le_self R)⟩
  exact (card_le_card h).trans (by rw [Nat.card_Icc]; omega)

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
open OMA.TotientPrimePairs Finset Filter Real ArithmeticFunction

structure FullMod (R m : ℕ) : Prop where
  cyc : Cyclic m
  support : smallMods R ⊆ (carmichael m).primeFactors

end OMA.A277312
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

lemma pool_mem {R Y p k : ℕ} (hr : High R) (hs : scale p = R)
    (hpr : p.Prime) (hp : 2*p ≤ Y) (hy : Y ≤ sizeR R)
    (hk : k < p^2) (he : k - carmichael k = p) (hout : k ∉ skipK R Y) :
    ∃ i ∈ Icc 1 R, ∃ m ∈ fullPool R Y i, ∃ q, q.Prime ∧ k=m*q ∧ q = k.primeFactors.sup id ∧
      k ∈ (evenCap Y R m).biUnion (rowK Y (lev R i) m) := by
  classical
  have h2 := (level_ge R).trans_lt (hr.hV.trans_lt (hr.p_gt hs))
  obtain ⟨hpk,ho,hsq,hn⟩ := witness_shape hpr (by omega) hk he
  have hkl := two_lam_lt (by omega) ho hsq hn
  have hx : k ≤ Y := by omega
  have hcnt := cofactor_full hr hs hpr hp hk he hout
  unfold skipK at hout
  simp only [mem_union,not_or] at hout
  have hcard : k.primeFactors.card ≤ 40*R := le_of_not_gt fun ht =>
    hout.1.1.1.1 (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hx⟩,hsq,ht⟩)
  have hord : Ordinary R Y k :=
    ⟨by have := hr.hr; omega,hsq,ho,hx,hcard,hout.1.1.1.2,hout.1.1.2.1,hout.1.1.2.2⟩
  have hq : ∃ q ∈ k.primeFactors, levelR R^1000 < q := by
    by_contra! hq
    exact hout.1.2 (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hx⟩,hsq,
      fun q hq' => Nat.mem_primesLE.mpr ⟨hq q hq',Nat.prime_of_mem_primeFactors hq'⟩⟩)
  obtain ⟨i,hi,hq',hz⟩ := choose_lev hord.hr (hx.trans hy) hq
  have hu := (level_ge R).trans (lev_bounds hi).1
  obtain ⟨m,hm,hms,q,hprq,heq,hmax,g,hg,hge,heven,hrow⟩ :=
    rowK_mem hu hpr (lev_lt hi hs) hpk hx hsq he hn hq'
  have hd : m ∣ k := heq.symm ▸ dvd_mul_right ..
  have hdq : q ∣ k := heq.symm ▸ dvd_mul_left ..
  have hsub := Nat.primeFactors_mono hd hsq.ne_zero
  have hgcap : g ≤ capG R := hge.symm ▸ hord.gcd_cap (dvd_of_eq heq.symm) hprq
  have hqc := (Nat.mem_primesLE.mp (hz (Nat.mem_primeFactors.mpr
    ⟨hprq,hdq,hsq.ne_zero⟩))).1
  have hfull : FullMod R m := by
    have hoc := (coprime_witness hpr h2 hk he).of_dvd hd (carmichael_dvd hd)
    have hom := (Nat.odd_mul.mp (heq ▸ ho : Odd (m*q))).1
    exact ⟨⟨hms,hoc⟩,cofactor_mods hr.hr hom hprq (heq ▸ hcnt)⟩
  have hmc : m ∈ fullPool R Y i :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨hm,hms,hfull.disjoint,hsub.trans hz,
      coSize hi hs hpr.pos (Nat.pos_of_ne_zero hms.ne_zero) (hpk.trans_eq heq) hqc,
      k,hord,hd⟩,hfull⟩
  exact ⟨i,hi,m,hmc,q,hprq,heq,hmax,mem_biUnion.mpr
    ⟨g,mem_filter.mpr ⟨mem_filter.mpr ⟨hg,hgcap⟩,heven⟩,hrow⟩⟩

end OMA.A277312
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

lemma early_bound {R : ℕ} (hr : High R) :
    Real.log (sizeR R) * sizeR (R-2) ≤ sizeR (R-1) := by
  have h := hr.hr
  have h1 : Real.log (sizeR R) ≤ levelR R := by
    linarith [hr.hu,log_size_level R,show (0:ℝ) ≤ 2^(5*R) by positivity]
  refine le_trans (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)) ?_
  have h2 : levelR (R-2) ≤ levelR (R-1) := by
    rw [level_prev (by omega : 1 ≤ R-1),Nat.sub_sub]
    exact Nat.le_self_pow (by decide) _
  have h3 : levelR R * sizeR (R-2) ≤ sizeR (R-1) := by
    rw [level_prev (by omega : 1 ≤ R),sizeR,sizeR]
    refine le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 _)) ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by have := level_ge (R-1); omega)
      (by unfold exponentR; omega)
  exact_mod_cast h3

def gapPrime (k : ℕ) := k - carmichael k

end OMA.A277312
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

noncomputable def ticket (s F : Finset ℕ) : ℝ :=
  if Disjoint s F then subsetSum F else 0

lemma ticket_sum {P F : Finset ℕ} (h : F ⊆ P) :
    ∑ s ∈ P.powerset, prodWt s * ticket s F = subsetSum P := by
  have he : P.powerset.filter (fun s => Disjoint s F) = (P \ F).powerset := by
    ext s
    simp only [mem_filter,mem_powerset,Finset.subset_sdiff]
  unfold ticket
  simp only [mul_ite,mul_zero,← sum_filter,he,← sum_mul]
  have hs : (∑ s ∈ (P \ F).powerset, prodWt s) = subsetSum (P \ F) := (prod_one_add _).symm
  rw [hs]
  exact prod_sdiff h

end OMA.A277312
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

noncomputable def debit := 1/(160000 * cellCost)

end OMA.A277312
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

noncomputable def stepCost := 4 * 10000^2 * countCost * Real.exp overlapCap + 6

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
open Finset Filter Real ArithmeticFunction

noncomputable def sector (n T : ℕ) := toBlock T \ toBlock n

lemma sector_lower {n T : ℕ} (hn : 1 ≤ n) (ht : n ≤ T)
    (hm : ∀ r ≥ n, (r:ℝ) ≤ mass (toBlock r) ∧ mass (toBlock r) ≤ 6*r) :
    Real.log T + 2 * mass (toBlock T) / T ≤ Real.log n + 12 + 2 * supply (sector n T) n T := by
  have aux (r : ℕ) (hr : n ≤ r) (hr' : r ≤ T) :
      Real.log r + 2 * mass (toBlock r) / r ≤ Real.log n + 12 + 2 * supply (sector n T) n r := by
    induction r,hr using Nat.le_induction with
    | base =>
      have h : 2 * mass (toBlock n) / n ≤ 12 := by
        rw [div_le_iff₀ (by positivity)]
        linarith [(hm n le_rfl).2]
      simpa [supply] using add_le_add (le_refl (Real.log n)) h
    | succ r hr ih =>
      have h := mass_step_log (by omega) (sector_slice hr hr') (hm r hr).1
      unfold supply at *
      rw [sum_Icc_succ_top (by omega)]
      linarith [ih (by omega)]
  exact aux _ ht le_rfl
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

noncomputable def energy (b : ℝ) (S : Finset ℕ) :=
  b * mass S + 10000 * Real.exp (mass S)

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

noncomputable def deviation (p : ℕ) :=
  |Real.log ((successful p).card + 1 : ℝ) - Real.log 2 * Real.log (Real.log p)|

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

noncomputable def tilt (t : ℝ) (m : ℕ) := Real.exp (t * Real.log m)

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

noncomputable def earlier (B p h : ℕ) (S : Finset ℕ) :=
  ((Nat.primesLE p).filter (· < p)).filter fun u =>
    B * (p-u) < h ∧ u+h < u^2 ∧
    (u+h).totient = (p+h).totient ∧ carmichael (u+h) = h ∧ S ⊆ (u+h).primeFactors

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

open OMA.TotientPrimePairs

noncomputable def correlation (X : ℕ) :=
  ∑ k ∈ cyclicInputs X, (vonMangoldt (gapPrime k) - ratio (carmichael k)) / (k:ℝ)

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

lemma Cyclic.odd {k : ℕ} (h : Cyclic k) (hk : 2 < k) : Odd k := by
  apply Nat.odd_iff.mpr
  by_contra h'
  have := Nat.dvd_gcd (show 2 ∣ k by omega) (lam_even hk)
  rw [h.cop.gcd_eq_one] at this
  omega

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

lemma Cyclic.gap_coprime {k : ℕ} (hk : Cyclic k) : (gapPrime k).Coprime (carmichael k) := by
  refine Nat.coprime_of_dvd fun p hp hd hl => ?_
  have hh : p ∣ k := by
    have he : gapPrime k + carmichael k = k := Nat.sub_add_cancel
      (lam_le_self (Nat.pos_of_ne_zero hk.sq.ne_zero))
    exact he ▸ dvd_add hd hl
  exact hp.dvd_iff_not_coprime.mp hl (hk.cop.of_dvd_left hh)

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

def Rule (P : ℕ → Prop) := Regular (Pass P)

variable (P : ℕ → Prop)

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

noncomputable def moment (n m : ℕ) := relGap m ^ ((1:ℝ)/n)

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

def screen (T : Finset ℕ) (m : ℕ) := ∀ p ∈ T, ¬p ∣ m
instance decScreen (T : Finset ℕ) (m : ℕ) : Decidable (screen T m) := by
  unfold screen; infer_instance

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

noncomputable def sliceCost := 4 + ∑' n : ℕ, primeErr n

lemma sliceCost_pos : 0 < sliceCost :=
  add_pos_of_pos_of_nonneg (by norm_num) (tsum_nonneg primeErr_nn)

lemma prime_log_lower {Z : ℕ} (hz : 0 < Z) :
    Real.log Z - 1 - (∑' n : ℕ, primeErr n) ≤ ∑ p ∈ Nat.primesLE Z, Real.log p / p := by
  rw [sub_le_iff_le_add]
  refine (logShare_sum hz).trans ?_
  refine le_trans ?_ (add_le_add le_rfl (primeErr_summable.sum_le_tsum (Nat.primesLE Z)
    (fun n _ => primeErr_nn n)))
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro p hp
  have h := (Nat.mem_primesLE.mp hp).2
  rw [primeErr,if_pos h,zero_div,add_zero]
  linarith only [(le_abs_self _).trans (share_abs h)]

lemma primeSlice_mass {Z Y : ℕ} (hz : 0 < Z) (hy : Z ≤ Y) :
    mass (primeSlice Z Y) * Real.log Z ≤ Real.log Y - Real.log Z + sliceCost := by
  rw [mass,sum_mul]
  refine le_trans (b:=∑ p ∈ primeSlice Z Y, Real.log p/p) ?_ ?_
  · apply sum_le_sum
    intro p hp
    rw [one_div,inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity)
      (Nat.cast_le.mpr (mem_primeSlice.mp hp).1.le)) (by positivity)
  rw [primeSlice,sum_sdiff_eq_sub (Nat.primesLE_mono hy),sliceCost]
  linarith only [prime_log_lower hz,prime_log_upper (hz.trans_le hy)]

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma primeSlice_filter (Z Y : ℕ) :
    primeSlice Z Y = (Ioc Z Y).filter Nat.Prime := by
  ext p
  rw [mem_primeSlice,mem_filter,mem_Ioc]
  tauto

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma primeSlice_succ {Z Y : ℕ} (hy : Z ≤ Y) (f : ℕ → ℝ) :
    ∑ p ∈ primeSlice Z (Y+1), f p =
      ∑ p ∈ primeSlice Z Y, f p + if Nat.Prime (Y+1) then f (Y+1) else 0 := by
  rw [primeSlice_filter,primeSlice_filter,sum_filter,sum_filter,sum_Ioc_succ_top hy]

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

noncomputable def fragileCof (R M : ℕ) := (smallMods R).biUnion fun l => few M 1 R l

lemma full_or_fragile {R M m : ℕ} (hR : 1 ≤ R) (hi : m ∈ Icc 3 M) (hc : Cyclic m) :
    FullMod R m ∨ m ∈ fragileCof R M := by
  by_cases hs : smallMods R ⊆ (carmichael m).primeFactors
  · exact Or.inl ⟨hc,hs⟩
  obtain ⟨l,hl,hn⟩ := not_subset.mp hs
  have hm := (mem_Icc.mp hi).1
  have hp := (small_mem.mp hl).1
  have h0 : cnt l m = 0 := by
    by_contra! he
    exact hn (Nat.mem_primeFactors.mpr
      ⟨hp,divides_lam (hc.odd hm) hp (Nat.pos_of_ne_zero he),(lam_pos (by omega)).ne'⟩)
  exact Or.inr (mem_biUnion.mpr ⟨l,hl,mem_filter.mpr ⟨by simpa using hi,hc.sq,by simpa [h0]⟩⟩)

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma fragile_mass :
    ∀ᶠ R : ℕ in atTop, ∀ M ≤ sizeR R,
      mass (fragileCof R M) ≤ Real.exp 5 / (R:ℝ)^10 * Real.log (sizeR R) := by
  filter_upwards [uniform_few,eventually_ge_atTop 1] with R hu hr M hm
  have h1 := mass_biUnion_le (smallMods R) (fun l => few M 1 R l)
  have h2 := sum_le_sum fun l hl => hu M hm l hl 1
  unfold mass at h1 ⊢
  simp only [one_div] at h1 ⊢
  refine h1.trans (h2.trans ?_)
  rw [sum_const,nsmul_eq_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (log_nat_nonneg _)
  have h3 : ((smallMods R).card:ℝ) ≤ (R:ℝ)^2 := by
    exact_mod_cast (smallMods_card R).trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
  rw [← mul_div_assoc]
  field_simp
  linarith

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

open scoped Topology
open DirichletCharacter

lemma testPoint_tendsto : Tendsto testPoint atTop (𝓝[>] (1:ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have ht : Tendsto (fun Q : ℝ => 1/Q^16) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide))
    unfold testPoint
    simpa only [zero_add,add_zero,testPoint] using
      (tendsto_const_nhds (x:=(1:ℝ))).add ht
  filter_upwards [eventually_ge_atTop 2] with Q hQ
  exact test_gt hQ

lemma fixed_sound {l : ℕ} (hl : l.Prime) : ∀ᶠ Q : ℝ in atTop, Sound Q l := by
  classical
  have : NeZero l := ⟨hl.ne_zero⟩
  have hu : ∀ᶠ Q : ℝ in atTop, ∀ χ ∈ (univ : Finset (DirichletCharacter ℂ l)),
      χ ≠ 1 → 2/Q^12 < ‖value χ (testPoint Q)‖ := by
    apply (eventually_all_finset _).mpr
    intro χ _
    by_cases h : χ = 1
    · simp [h]
    have hc : 0 < ‖LFunction χ 1‖ := norm_pos_iff.mpr (LFunction_apply_one_ne_zero h)
    have h0 : Tendsto (fun Q : ℝ => 2/Q^12) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide))
    filter_upwards [h0.eventually_lt ((value_tends h).comp testPoint_tendsto).norm hc] with Q hQ
    exact fun _ => hQ
  filter_upwards [hu,eventually_ge_atTop 2,eventually_ge_atTop (l:ℝ)] with Q hu hq hlQ
  by_contra h
  obtain ⟨χ,hχ,hh⟩ := small_value hq hlQ h
  exact hh.not_gt (hu χ (mem_univ _) hχ)

lemma fixed_smallMod {l : ℕ} (hl : l.Prime) : ∀ᶠ R : ℕ in atTop, l ∈ smallMods R := by
  filter_upwards [sqrt_top.eventually (eventually_ge_atTop l),
    (tendsto_natCast_atTop_atTop.comp sqrt_top).eventually (fixed_sound hl)] with R hu hs
  exact small_mem.mpr ⟨hl,hu,hs⟩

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

open OMA.TotientPrimePairs

lemma inv_square_sum {A : ℕ} (ha : 1 ≤ A) :
    ∑ b ∈ Icc 1 A, ((b:ℝ)^2)⁻¹ ≤ 2 := by
  have h : Icc 1 A = insert 1 (Icc 2 A) := by
    ext n
    simp only [mem_Icc,mem_insert]
    omega
  rw [h,sum_insert (by simp)]
  have ht := sum_inv_sq_Icc_le (Y:=2) (X:=A) (by decide)
  norm_num [sq,one_div] at ht ⊢
  linarith

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma primeStep_sum {Z Y : ℕ} (hz : Z ≤ Y) {f : ℕ → ℝ}
    (hf : ∀ p, Z < p → p ≤ Y → ¬ p.Prime → f p = f (p-1)) :
    (∑ p ∈ primeSlice Z Y, (f p - f (p-1))) = f Y - f Z := by
  induction Y,hz using Nat.le_induction with
  | base => simp [primeSlice]
  | succ Y h ih =>
    rw [primeSlice_succ h,ih (fun p hl hu => hf p hl (by omega)),Nat.add_sub_cancel]
    split
    · ring
    rename_i hn
    have he := hf (Y+1) (by omega) le_rfl hn
    rw [Nat.add_sub_cancel] at he
    linarith only [he]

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

open OMA.TotientPrimePairs

def shared (A : Finset ℕ) (E : ℕ → Finset ℕ) (t : ℕ × ℕ) :=
  A.filter (fun a => t ∈ ordPairs (E a))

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

def Valid (S P : Finset ℕ) (A : Labels) := ∀ p ∈ P, ∀ x ∈ S, A p x < p

noncomputable def center (A : Labels) (p : ℕ) (f : ℕ → ℝ) (i x : ℕ) :=
  avgKernel p i (A p x) * f x

end LabelSieve
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace LabelSieve
variable {S P : Finset ℕ} {A B : Labels} {p Z : ℕ}

noncomputable def choices (P : Finset ℕ) : ℝ := ∏ p ∈ P, ((p:ℝ)-1)

end LabelSieve
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace TwoResidues
variable {p : ℕ} [Fact p.Prime]
def units (p : ℕ) [Fact p.Prime] := ((univ : Finset (ZMod p)).erase 0).erase 1

lemma mem_units {x : ZMod p} : x ∈ units p ↔ x ≠ 0 ∧ x ≠ 1 := by
  simp [units,and_comm]

lemma card_units (p : ℕ) [Fact p.Prime] : (units p).card = p-2 := by
  rw [units,card_erase_of_mem (by simp),card_erase_of_mem (mem_univ _),card_univ,ZMod.card]
  omega

def twist (x : ZMod p) := x/(x-1)

lemma twist_mem {x : ZMod p} (hx : x ∈ units p) : twist x ∈ units p := by
  obtain ⟨h0,h1⟩ := mem_units.mp hx
  have hd := sub_ne_zero.mpr h1
  refine mem_units.mpr ⟨div_ne_zero h0 hd,fun he => ?_⟩
  rw [twist,div_eq_iff hd,one_mul] at he
  exact one_ne_zero (sub_eq_self.mp he.symm)

lemma twist_twice {x : ZMod p} (hx : x ∈ units p) : twist (twist x) = x := by
  have h1 := sub_ne_zero.mpr (mem_units.mp hx).2
  have h2 := sub_ne_zero.mpr (mem_units.mp (twist_mem hx)).2
  rw [twist,div_eq_iff h2,twist]
  field_simp
  <;> ring

def output (m h x y : ZMod p) := m*x*y-h*(x-1)*(y-1)
def zeros (m h : ZMod p) :=
  (units p ×ˢ units p).filter fun t => output m h t.1 t.2 = 0

lemma output_zero {m h x y : ZMod p} (hm : m ≠ 0) (hx : x ∈ units p) (hy : y ∈ units p)
    (he : twist x * twist y = h/m) : output m h x y = 0 := by
  have h1 := sub_ne_zero.mpr (mem_units.mp hx).2
  have h2 := sub_ne_zero.mpr (mem_units.mp hy).2
  unfold twist at he
  field_simp at he
  unfold output
  linear_combination he

lemma zero_card {m h : ZMod p} (hm : m ≠ 0) (hh : h ≠ 0) :
    p-3 ≤ (zeros m h).card := by
  let u := h/m
  let S := (units p).erase u
  let f := fun a : ZMod p => (twist a,twist (u/a))
  have hs : S.image f ⊆ zeros m h := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    obtain ⟨hn,ha⟩ := mem_erase.mp ha
    have h0 := (mem_units.mp ha).1
    have hu : u/a ∈ units p := mem_units.mpr
      ⟨div_ne_zero (div_ne_zero hh hm) h0,fun he => hn ((div_eq_one_iff_eq h0).mp he).symm⟩
    refine mem_filter.mpr ⟨mem_product.mpr ⟨twist_mem ha,twist_mem hu⟩,
      output_zero hm (twist_mem ha) (twist_mem hu) ?_⟩
    rw [twist_twice ha,twist_twice hu,mul_div_cancel₀ _ h0]
  have hi : Set.InjOn f S := by
    intro a ha b hb he
    have h : twist a = twist b := congrArg Prod.fst he
    rw [←twist_twice (mem_erase.mp ha).2,←twist_twice (mem_erase.mp hb).2,h]
  refine le_trans ?_ (card_le_card hs)
  rw [card_image_of_injOn hi]
  unfold S
  by_cases he : u ∈ units p
  · rw [card_erase_of_mem he,card_units];omega
  rw [erase_eq_of_notMem he,card_units];omega
end TwoResidues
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

def survivors (m h : ZMod p) := units p ×ˢ units p \ zeros m h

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

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

def eighthSize (R : ℕ) := sizeR (R/8)
lemma eighth_top : Tendsto (fun R : ℕ => R/8) atTop atTop := by
  refine tendsto_atTop.2 fun N => ?_
  filter_upwards [eventually_ge_atTop (8*N)] with R hr
  omega

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

lemma twoFactor_gap {p : ℕ} (hp : 5 ≤ p) : 1 - twoFactor p ≤ 4/(p:ℝ)^2 := by
  have h : (5:ℝ) ≤ p := by exact_mod_cast hp
  have h1 : 0 < (p:ℝ)-1 := by linarith
  have h2 : 0 < (p:ℝ)-2 := by linarith
  rw [sub_le_comm,twoFactor,le_div_iff₀ (by positivity),sub_mul,one_mul,div_mul_eq_mul_div,
    sub_le_comm,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (p:ℝ)),
    mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) p),h, pow_nonneg (sub_nonneg.mpr h) 3, sq_nonneg ((p:ℝ)-5)]

lemma twoProd_gap {S : Finset ℕ} (hs : ∀ p ∈ S, 5 ≤ p) :
    1 - ∏ p ∈ S, twoFactor p ≤ ∑ p ∈ S, 4/(p:ℝ)^2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hn ih =>
    have hb := hs p (mem_insert_self ..)
    have hh : ∀ q ∈ S, 5 ≤ q := fun q hq => hs q (mem_insert_of_mem hq)
    have ht := prod_le_one (f:=twoFactor)
      (fun q hq => (twoFactor_bounds (hh q hq)).1) (fun q hq => (twoFactor_bounds (hh q hq)).2)
    rw [prod_insert hn,sum_insert hn]
    linarith only [ih hh,twoFactor_gap hb,
      mul_nonneg (sub_nonneg.mpr (twoFactor_bounds hb).2) (sub_nonneg.mpr ht)]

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

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

noncomputable def residueError (L U V : ℕ) {D : ℕ} (a : (ZMod D)ˣ) (f : ℕ → ℝ) :=
  |rowAverage f L (primeClass U V a) - rowAverage f L (primeSlice U V) / D.totient|

def apStart (n : ℕ) := eighthSize (n^2)
def apMax (n : ℕ) := sizeR (n^2)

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

open ResidueRow (actual)

end GeneralRow

namespace GeneralRow

end GeneralRow

namespace GeneralRow

end GeneralRow

namespace GeneralRow
open ResidueRow (actual)

end GeneralRow

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace GeneralRow
open ResidueRow (actual)
noncomputable def sifted (C k U V : ℕ) :=
  mass ((primeSlice U V).filter fun q => C.Coprime (gapPrime (k*q)))

end GeneralRow

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace GeneralRow

def slopeNat (k q : ℕ) := carmichael k / (carmichael k).gcd (q-1)

lemma slopeNat_eq {k q : ℕ} (hk : 0 < k) (hq : q.Prime) (hc : ¬ q ∣ k) :
    slopeNat k q * (q-1) = carmichael (k*q) := by
  have hp := Nat.gcd_pos_of_pos_left (q-1) (lam_pos hk)
  rw [slopeNat,carmichael_mul (hq.coprime_iff_not_dvd.mpr hc).symm,lam_prime_all hq]
  apply Nat.eq_of_mul_eq_mul_left hp
  rw [Nat.gcd_mul_lcm,←mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)]

lemma slopeNat_switch {m q r : ℕ} (hm : 0 < m) (hq : q.Prime) (hr : r.Prime)
    (hc : ¬ q ∣ m*r) (hd : ¬ r ∣ m*q) :
    slopeNat (m*r) q * (q-1) = slopeNat (m*q) r * (r-1) := by
  rw [slopeNat_eq (Nat.mul_pos hm hr.pos) hq hc,slopeNat_eq (Nat.mul_pos hm hq.pos) hr hd,
    mul_right_comm m r q]

lemma switched_test {m q r p : ℕ} [Fact p.Prime] (hm : 0 < m)
    (hq : q.Prime) (hr : r.Prime) (hc : ¬ q ∣ m*r) (hd : ¬ r ∣ m*q)
    (hp : ¬p ∣ q-1) :
    (↑(m*r:ℕ) : ZMod p) = ↑(slopeNat (m*r) q) ↔
      (↑(m*(q-1):ℕ) : ZMod p)*r = (slopeNat (m*q) r : ZMod p)*((r:ZMod p)-1) := by
  have hn : (↑(q-1:ℕ):ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff ..).mp hp
  rw [←mul_left_inj' hn,←Nat.cast_mul,←Nat.cast_mul,slopeNat_switch hm hq hr hc hd,
    mul_right_comm m r (q-1),Nat.cast_mul (m*(q-1)) r,Nat.cast_mul (slopeNat (m*q) r),
    Nat.cast_sub hr.one_lt.le,Nat.cast_one]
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

open ResidueRow (actual)

end ShiftedRow

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace ShiftedRow
lemma complement {m q r p : ℕ} [Fact p.Prime] (hm : 0 < m)
    (hq : q.Prime) (hr : r.Prime) (hc : ¬ q ∣ m*r) (hd : ¬ r ∣ m*q)
    (hp : ¬p ∣ q-1) :
    ResidueRow.active p (m*r) ((carmichael (m*r)).gcd (q-1)) +
      bit (m*(q-1)) (m*q) (r:ZMod p) ((carmichael (m*q)).gcd (r-1)) = 1 := by
  have he := GeneralRow.switched_test hm hq hr hc hd hp
  unfold ResidueRow.active ResidueRow.slopeVal bit GeneralRow.slopeVal
  unfold GeneralRow.slopeNat at he
  split_ifs with ha hb hb
  · norm_num
  · exact False.elim (hb (he.mp ha))
  · exact False.elim (ha (he.mpr hb))
  · norm_num

end ShiftedRow

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

lemma rowClash_eq_wide {L X e t Z : ℕ} (h : L=e*t) 
    (ht : t.Coprime Z.factorial) {q : ℕ} (hq : q ∈ Nat.primesLE X)
    (ha : q ∉ rowClash X Z L) :
    L.gcd (q-1) = e.gcd (q-1) := by
  have hc : t.Coprime (q-1) := by
    by_contra hh
    obtain ⟨p,hp,hd,he⟩ := Nat.Prime.not_coprime_iff_dvd.mp hh
    have hdL : p ∣ L := hd.trans (h.symm ▸ dvd_mul_left ..)
    have hb : Z < p := lt_of_not_ge fun hu =>
      hp.not_dvd_one (ht.gcd_eq_one ▸ Nat.dvd_gcd hd (hp.dvd_factorial.mpr hu))
    have hqX := (Nat.mem_primesLE.mp hq).1
    have hq2 := (Nat.mem_primesLE.mp hq).2.two_le
    have hpx := Nat.le_of_dvd (by omega : 0 < q-1) he
    exact ha (mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨abovePrimes_spec.mpr
      ⟨by omega,hp,hb⟩,hdL⟩,mem_filter.mpr ⟨hq,he⟩⟩)
  rw [h]
  apply Nat.dvd_antisymm
  · have hc' := (hc.of_dvd_right (Nat.gcd_dvd_right (e*t) (q-1))).symm
    exact Nat.dvd_gcd (hc'.dvd_of_dvd_mul_right (Nat.gcd_dvd_left (e*t) (q-1)))
      (Nat.gcd_dvd_right ..)
  exact Nat.dvd_gcd ((Nat.gcd_dvd_left ..).trans (dvd_mul_right ..)) (Nat.gcd_dvd_right ..)

lemma rowAverage_drop_wide {L X e t Z : ℕ} (h : L=e*t) 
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
  rw [rowClash_eq_wide h ht (hs hq) ha,sub_self,abs_zero]

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

theorem UniformMod.gcd_mix_wide {D L T U V X Z : ℕ} [NeZero D] (ht : UniformMod T)
    (hc : D.Coprime L) (hL : 0 < L) (hx : L ≤ X^5) (hl : T ≤ U)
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
  have he' := ratio_bound (show 1 ≤ X by omega) he0 heX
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
  have h3 := rowAverage_drop_wide he hw hh' hf
  have h4 := rowAverage_drop_wide he hw hh hf
  have h5 : |(rowAverage f L (primeSlice U V) - rowAverage f e (primeSlice U V))/D.totient| ≤
      2*mass (rowClash X Z L) := by
    rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) D.totient)]
    exact (div_le_self (abs_nonneg _) (Nat.one_le_cast.mpr (Nat.totient_pos.mpr (NeZero.pos D)))).trans h4
  rw [sub_div] at h5
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp h3).1,(abs_le.mp h3).2,(abs_le.mp hm).1,
    (abs_le.mp hm).2,(abs_le.mp h5).1,(abs_le.mp h5).2]

lemma jointClash_aggregate (X Z : ℕ) :
    ∑ k ∈ cyclicInputs X, mass (rowClash X Z (joint k)) / k ≤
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
    ((abovePrimes X Z).filter (· ∣ joint k)) (apPrimes X))
    (Nat.cast_nonneg (α:=ℝ) k)).trans ?_
  rw [Finset.sum_div,sum_filter]
  apply sum_le_sum
  intro r hr
  change (if r ∣ joint k then mass (apPrimes X r) / k else 0) ≤
    mass (apPrimes X r) * (if r ∈ (joint k).primeFactors then 1/(k:ℝ) else 0)
  split
  next h =>
    have he : r ∈ (joint k).primeFactors := Nat.mem_primeFactors.mpr
      ⟨(abovePrimes_spec.mp hr).2.1,h,(Nat.mul_pos hl (lam_pos hl)).ne'⟩
    rw [if_pos he,←mul_div_assoc,mul_one]
  split
  · exact mul_nonneg (mass_nonneg _) (by positivity)
  rw [mul_zero]

lemma jointClash_bound {X Z : ℕ} (hz : 0 < Z) {A : ℝ} (ha : 0 ≤ A)
    (h : ProgressionBound X 1 A (fun q => 1 / (q:ℝ))) :
    ∑ k ∈ cyclicInputs X, mass (rowClash X Z (joint k)) / k ≤
      mass (Icc 1 X)*(1+2*A)*A*(1/(Z:ℝ)) := by
  refine (jointClash_aggregate X Z).trans (le_trans ?_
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

lemma Cyclic.down {u v : ℕ} (hc : Cyclic v) (hd : u ∣ v) : Cyclic u :=
  ⟨hc.sq.squarefree_of_dvd hd,hc.cop.of_dvd hd (carmichael_dvd hd)⟩

lemma Cyclic.of_insert {k q : ℕ} (hc : Cyclic (k*q)) (hq : q.Prime) :
    ¬ q ∣ joint k ∧ k.Coprime (q-1) := by
  have hqk := (Nat.coprime_of_squarefree_mul hc.sq).symm
  have hl := hc.cop.of_dvd (dvd_mul_left q k) (carmichael_dvd (dvd_mul_right k q))
  have hk := hc.cop.of_dvd (dvd_mul_right k q) (carmichael_dvd (dvd_mul_left q k))
  rw [lam_prime_all hq] at hk
  exact ⟨hq.coprime_iff_not_dvd.mp (hqk.mul_right hl),hk⟩

lemma Cyclic.insert_prime {k q : ℕ} (hc : Cyclic k) (hq : q.Prime)
    (hd : ¬ q ∣ joint k) (hk : k.Coprime (q-1)) : Cyclic (k*q) := by
  obtain ⟨hu,hv⟩ := Nat.coprime_mul_iff_right.mp (hq.coprime_iff_not_dvd.mpr hd)
  refine ⟨(Nat.squarefree_mul hu.symm).mpr ⟨hc.sq,hq.prime.squarefree⟩,?_⟩
  rw [carmichael_mul hu.symm,lam_prime_all hq]
  apply Nat.Coprime.of_dvd_right (Nat.lcm_dvd_mul ..)
  exact (hc.cop.mul_right hk).mul_left (hv.mul_right ((Nat.coprime_self_sub_right hq.pos).mpr
    (Nat.coprime_one_right _)))

lemma Cyclic.insert_iff {k q : ℕ} (hc : Cyclic k) (hq : q.Prime) :
    Cyclic (k*q) ↔ ¬q ∣ joint k ∧ k.Coprime (q-1) :=
  ⟨fun h => h.of_insert hq,fun h => hc.insert_prime hq h.1 h.2⟩

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

lemma joint_repeat_mass {S : Finset ℕ} {U X : ℕ} (hs : S ⊆ cyclicInputs X) (hu : 0 < U)
    {A : ℝ} (ha : 0 ≤ A) (h : ProgressionBound X 1 A (fun q => 1 / (q:ℝ)))
    {V : ℕ → ℕ} (hv : ∀ k ∈ S, V k ≤ X) :
    (∑ k ∈ S, mass ((primeSlice U (V k)).filter (· ∣ joint k))/k) ≤ mass (Icc 1 X)*(1+2*A)*(1/(U:ℝ)) := by
  have hh (k : ℕ) (hk : k ∈ S) : mass ((primeSlice U (V k)).filter (· ∣ joint k))/k ≤
      ∑ q ∈ abovePrimes X U, if q ∣ joint k then (1/(k:ℝ))/q else 0 := by
    have he : primeSlice U (V k) ⊆ abovePrimes X U := by
      intro q hq
      obtain ⟨hl,ha,hq⟩ := mem_primeSlice.mp hq
      exact abovePrimes_spec.mpr ⟨ha.trans (hv k hk),hq,hl⟩
    refine (div_le_div_of_nonneg_right (mass_mono (filter_subset_filter (· ∣ joint k) he)) (Nat.cast_nonneg _)).trans_eq ?_
    rw [mass,Finset.sum_div,sum_filter]
    apply sum_congr rfl
    intro q _
    rw [div_right_comm]

  refine (sum_le_sum hh).trans ?_
  rw [sum_comm]
  have ht : 0 ≤ mass (Icc 1 X)*(1+2*A) := mul_nonneg (mass_nonneg _) (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (abovePrimes_sum X hu) ht)
  rw [mul_sum]
  apply sum_le_sum
  intro q hq
  have hp := (abovePrimes_spec.mp hq).2.1
  have h0 := hp.pos
  have h1 : 0 < q-1 := by have := hp.two_le;omega
  have hhq : S.filter (q ∣ joint ·) ⊆ costFiber X q := by
    intro k hk
    obtain ⟨hk,hd⟩ := mem_filter.mp hk
    have hl := (cyclic_mem.mp (hs hk)).1.1
    exact mem_filter.mpr ⟨hs hk,Nat.mem_primeFactors.mpr ⟨hp,hd,(Nat.mul_pos hl (lam_pos hl)).ne'⟩⟩
  rw [←sum_filter,←Finset.sum_div]
  refine (div_le_div_of_nonneg_right ((mass_mono hhq).trans
    (costFiber_uniform ha h hp)) (Nat.cast_nonneg _)).trans ?_
  rw [←mul_div_assoc,mul_one,←mul_div_assoc,mul_one,←div_div]
  exact div_le_div_of_nonneg_left (div_nonneg ht (Nat.cast_nonneg _))
    (by positivity) (Nat.cast_le.mpr (Nat.sub_le ..))

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace MarkRows
open ShiftedRow

noncomputable def openRow (p k U V : ℕ) := (primeSlice U V).filter fun q =>
  Cyclic (k*q) ∧ ¬ p ∣ joint (k*q)

noncomputable def fullRow (k U V : ℕ) := (primeSlice U V).filter fun q => Cyclic (k*q)

variable {p k U V q c : ℕ} [Fact p.Prime]

lemma openRow_mem :
    q ∈ openRow p k U V ↔ (U < q ∧ q ≤ V ∧ q.Prime) ∧ Cyclic (k*q) ∧ ¬p ∣ joint (k*q) := by
  rw [openRow,mem_filter,mem_primeSlice]

lemma absent_mul_iff (hp : p.Coprime (joint k)) (hu : p ≤ U) (hq : q ∈ fullRow k U V) :
    ¬ p ∣ joint (k*q) ↔ (q:ZMod p) ≠ 1 := by
  obtain ⟨hq,hk⟩ := mem_filter.mp hq
  obtain ⟨hl,_,hq⟩ := mem_primeSlice.mp hq
  have hpr : p.Prime := Fact.out
  have hh : ¬p ∣ joint k := hpr.coprime_iff_not_dvd.mp hp
  have ha : ¬ p ∣ q := fun h => (hu.trans_lt hl).ne ((Nat.prime_dvd_prime_iff_eq hpr hq).mp h)
  have ht : (q:ZMod p) = 1 ↔ p ∣ q-1 := by
    rw [←Nat.modEq_iff_dvd' hq.one_lt.le,←ZMod.natCast_eq_natCast_iff,Nat.cast_one,eq_comm]
  rw [ne_eq,ht,joint,carmichael_mul (Nat.coprime_of_squarefree_mul hk.sq),lam_prime_all hq]
  constructor
  · exact fun h he => h (dvd_mul_of_dvd_right (he.trans (Nat.dvd_lcm_right ..)) _)
  intro he hd
  rcases hpr.dvd_mul.mp hd with hx|hx
  · exact hh (dvd_mul_of_dvd_left ((hpr.dvd_mul.mp hx).resolve_right ha) _)
  exact hh (dvd_mul_of_dvd_right ((hpr.dvd_mul.mp (hx.trans (Nat.lcm_dvd_mul ..))).resolve_right he) _)

lemma openRow_eq (hp : p.Coprime (joint k)) (hu : p ≤ U) :
    openRow p k U V = (fullRow k U V).filter fun q : ℕ => (q:ZMod p) ≠ 1 := by
  ext q
  by_cases h : q ∈ fullRow k U V
  · have h1 := absent_mul_iff hp hu h
    have h2 := mem_filter.mp h
    rw [openRow,mem_filter,mem_filter,h1]
    exact ⟨fun hh => ⟨h,hh.2.2⟩,fun hh => ⟨h2.1,h2.2,hh.2⟩⟩
  simp only [mem_filter,h,false_and]
  exact iff_false_intro (fun hh => h (mem_filter.mpr ⟨(mem_filter.mp hh).1,(mem_filter.mp hh).2.1⟩))

end MarkRows

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace MarkRows
open ShiftedRow
variable {p k U V q c : ℕ} [Fact p.Prime]

lemma two_le : (2:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
lemma tot_cast : (p.totient:ℝ) = p-1 := by
  rw [Nat.totient_prime (Fact.out : p.Prime),Nat.cast_sub (Fact.out : p.Prime).one_lt.le,Nat.cast_one]

noncomputable def allowance (p m n : ℕ) :=
  (p:ℝ)^2 * (2 * mass (Icc 1 (apMax n)) / (n:ℝ)^m)

lemma active_le (p c k g : ℕ) : |active p c k g| ≤ 1 := by
  unfold active; split <;> norm_num

end MarkRows

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace MarkRows
open ShiftedRow
variable {p k U V q c : ℕ} [Fact p.Prime]

variable {u r X : ℕ}
def marks (U k : ℕ) := k.primeFactors.filter (U < ·)
noncomputable def sample (p X U : ℕ) :=
  (cyclicInputs X).filter fun u => ¬p ∣ joint u ∧ 2 ≤ (marks U u).card
noncomputable def rows (p X U : ℕ) :=
  (cyclicInputs X).filter fun k => ¬p ∣ joint k ∧ (marks U k).Nonempty ∧ U ≤ X/k

lemma marks_mem (hk : 0 < k) :
    r ∈ marks U k ↔ (r.Prime ∧ r ∣ k) ∧ U < r := by
  simp [marks, Nat.mem_primeFactors, hk.ne']

lemma joint_dvd_of {u v : ℕ} (h : u ∣ v) : joint u ∣ joint v :=
  Nat.mul_dvd_mul h (carmichael_dvd h)

lemma marks_insert (hk : Cyclic (k*q)) (hq : q.Prime) (hu : U < q) :
    marks U (k*q) = insert q (marks U k) := by
  have h0 := Nat.pos_of_ne_zero hk.sq.ne_zero
  have hk0 : 0 < k := Nat.pos_of_mul_pos_right h0
  ext r
  rw [marks_mem h0,mem_insert,marks_mem hk0]
  constructor
  · rintro ⟨⟨hr,hd⟩,ht⟩
    rcases hr.dvd_mul.mp hd with hd|hd
    · exact Or.inr ⟨⟨hr,hd⟩,ht⟩
    exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr hq).mp hd)
  rintro (rfl|⟨⟨hr,hd⟩,ht⟩)
  · exact ⟨⟨hq,dvd_mul_left ..⟩,hu⟩
  exact ⟨⟨hr,dvd_mul_of_dvd_left hd _⟩,ht⟩

lemma outside (hk : Cyclic (k*q)) (hq : q.Prime) : ¬ q ∣ k :=
  fun h => (hk.of_insert hq).1 (dvd_mul_of_dvd_left h _)

lemma fresh (hk : Cyclic (k*q)) (hq : q.Prime) : q ∉ marks U k :=
  fun h => outside hk hq (Nat.mem_primeFactors.mp (mem_filter.mp h).1).2.1

lemma rows_mem : k ∈ rows p X U ↔
    ((1 ≤ k ∧ k ≤ X) ∧ Cyclic k) ∧ ¬p ∣ joint k ∧ (marks U k).Nonempty ∧ U ≤ X/k := by
  rw [rows,mem_filter,cyclic_mem]
lemma sample_mem : u ∈ sample p X U ↔
    ((1 ≤ u ∧ u ≤ X) ∧ Cyclic u) ∧ ¬p ∣ joint u ∧ 2 ≤ (marks U u).card := by
  rw [sample,mem_filter,cyclic_mem]
end MarkRows

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace MarkRows
open ShiftedRow
variable {p k U V q c : ℕ} [Fact p.Prime]
variable {u r X m n : ℕ}

lemma forward (hk : k ∈ rows p X U) (hq : q ∈ openRow p k U (X/k)) :
    k*q ∈ sample p X U ∧ q ∈ marks U (k*q) := by
  obtain ⟨⟨⟨hk,_⟩,_⟩,_,hr,_⟩ := rows_mem.mp hk
  obtain ⟨⟨hu,hv,hq⟩,hc,hd⟩ := openRow_mem.mp hq
  rw [sample_mem,marks_insert hc hq hu,card_insert_of_notMem (fresh hc hq)]
  exact ⟨⟨⟨⟨Nat.mul_pos hk hq.pos,by simpa only [mul_comm] using (Nat.le_div_iff_mul_le hk).mp hv⟩,
    hc⟩,hd,Nat.succ_le_succ (card_pos.mpr hr)⟩,mem_insert_self ..⟩

lemma backward_mul (hu : k*q ∈ sample p X U) (hq : q ∈ marks U (k*q)) :
    k ∈ rows p X U ∧ q ∈ openRow p k U (X/k) := by
  obtain ⟨⟨⟨ht,hv⟩,hc⟩,hd,hr⟩ := sample_mem.mp hu
  obtain ⟨⟨hq,_⟩,hl⟩ := (marks_mem ht).mp hq
  have hk := Nat.pos_of_mul_pos_right ht
  have hb : q ≤ X/k := (Nat.le_div_iff_mul_le hk).mpr (by rw [mul_comm]; exact hv)
  rw [marks_insert hc hq hl,card_insert_of_notMem (fresh hc hq)] at hr
  rw [rows_mem,openRow_mem]
  exact ⟨⟨⟨⟨hk,(Nat.le_mul_of_pos_right _ hq.pos).trans hv⟩,hc.down (dvd_mul_right ..)⟩,
    fun h => hd (h.trans (joint_dvd_of (dvd_mul_right ..))),card_pos.mp (by omega),hl.le.trans hb⟩,
    ⟨hl,hb,hq⟩,hc,hd⟩

lemma unmark (hq : q ∈ marks U u) : u/q*q = u :=
  Nat.div_mul_cancel (Nat.mem_primeFactors.mp (mem_filter.mp hq).1).2.1

lemma backward (hu : u ∈ sample p X U) (hq : q ∈ marks U u) :
    u/q ∈ rows p X U ∧ q ∈ openRow p (u/q) U (X/(u/q)) :=
  backward_mul (by rwa [unmark hq]) (by rwa [unmark hq])

lemma row_reindex (p X U : ℕ) [Fact p.Prime] (f : ℕ → ℕ → ℝ) :
    ∑ k ∈ rows p X U, ∑ q ∈ openRow p k U (X/k), f k q =
      ∑ u ∈ sample p X U, ∑ q ∈ marks U u, f (u/q) q := by
  rw [sum_sigma',sum_sigma']
  refine sum_bij' (fun x _ => ⟨x.1*x.2,x.2⟩) (fun x _ => ⟨x.1/x.2,x.2⟩) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hk,hq⟩ := mem_sigma.mp hx
    exact mem_sigma.mpr (forward hk hq)
  · intro x hx
    obtain ⟨hu,hq⟩ := mem_sigma.mp hx
    exact mem_sigma.mpr (backward hu hq)
  · rintro ⟨k,q⟩ hx
    have hq := (openRow_mem.mp (mem_sigma.mp hx).2).1.2.2
    simp only [Nat.mul_div_cancel _ hq.pos]
  · rintro ⟨u,q⟩ hx
    have hq : q ∈ marks U u := (mem_sigma.mp hx).2
    simp only [unmark hq]
  · rintro ⟨k,q⟩ hx
    have hq := (openRow_mem.mp (mem_sigma.mp hx).2).1.2.2
    simp only [Nat.mul_div_cancel _ hq.pos]
end MarkRows

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace MarkRows
open ShiftedRow
variable {p k U V q c : ℕ} [Fact p.Prime]
variable {u r X m n : ℕ}

noncomputable def wt (U k : ℕ) : ℝ :=
  1 / ((marks U k).card + 1 : ℝ) / (marks U k).card
noncomputable def wt' (U u : ℕ) : ℝ :=
  1 / ((marks U u).card : ℝ) / ((marks U u).card - 1 : ℝ)

lemma wt_nonneg (U k : ℕ) : 0 ≤ wt U k := by unfold wt; positivity

lemma wt_le (hk : k ∈ rows p X U) : ∑ _ ∈ marks U k, wt U k ≤ 1 := by
  have h : 0 < ((marks U k).card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr (rows_mem.mp hk).2.2.1)
  rw [sum_const,nsmul_eq_mul,wt,mul_div_cancel₀ _ h.ne']
  exact div_le_self (by norm_num) (by linarith)

lemma other_marks (hu : u ∈ sample p X U) (hq : q ∈ marks U u) :
    marks U (u/q) = (marks U u).erase q ∧ wt U (u/q) = wt' U u := by
  obtain ⟨⟨hl,_,ht⟩,hc,_⟩ := openRow_mem.mp (backward hu hq).2
  have he := marks_insert hc ht hl
  rw [unmark hq] at he
  rw [wt,wt',he,erase_insert (fresh hc ht),card_insert_of_notMem (fresh hc ht),
    Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
  exact ⟨rfl,rfl⟩

noncomputable def pairs (p X U : ℕ) (f : ℕ → ℕ → ℕ → ℝ) :=
  ∑ k ∈ rows p X U, (∑ r ∈ marks U k, wt U k *
    ∑ q ∈ openRow p k U (X/k), f k r q / q) / k

lemma pairs_eq (p X U : ℕ) [Fact p.Prime] (f : ℕ → ℕ → ℕ → ℝ) :
    pairs p X U f = ∑ u ∈ sample p X U, ∑ q ∈ marks U u,
      ∑ r ∈ (marks U u).erase q, wt' U u * f (u/q) r q / u := by
  unfold pairs
  trans ∑ k ∈ rows p X U, ∑ q ∈ openRow p k U (X/k),
    ∑ r ∈ marks U k, wt U k * f k r q / (↑(k*q):ℝ)
  · apply sum_congr rfl
    intro k hk
    rw [sum_comm (s:=openRow p k U (X/k)),Finset.sum_div]
    apply sum_congr rfl
    intro r _
    simp only [Finset.mul_sum,Finset.sum_div,Nat.cast_mul]
    apply sum_congr rfl
    intro q _
    simp only [div_eq_mul_inv,mul_inv_rev]; ring
  rw [row_reindex]
  refine sum_congr rfl fun u hu => sum_congr rfl fun q hq => ?_
  rw [(other_marks hu hq).1,(other_marks hu hq).2,unmark hq]

lemma pair_swap (S : Finset ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ q ∈ S, ∑ r ∈ S.erase q, f q r =
      ∑ q ∈ S, ∑ r ∈ S.erase q, f r q := by
  calc
    _ = ∑ q ∈ S, ((∑ r ∈ S, f q r) - f q q) :=
      sum_congr rfl fun _ h => sum_erase_eq_sub h
    _ = ∑ q ∈ S, ((∑ r ∈ S, f r q) - f q q) := by
      rw [sum_sub_distrib,sum_comm,sum_sub_distrib]
    _ = _ := sum_congr rfl fun _ h => (sum_erase_eq_sub h).symm
end MarkRows

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace MarkRows
open ShiftedRow
variable {p k U V q c : ℕ} [Fact p.Prime]
variable {u r X m n : ℕ}

lemma pairs_normalize (f : ℕ → ℕ → ℕ → ℝ) (g : ℕ → ℝ)
    (h : ∀ k ∈ rows p X U, ∀ q ∈ openRow p k U (X/k), ∀ r ∈ marks U k, f k r q = g (k*q)) :
    pairs p X U f = ∑ u ∈ sample p X U, g u / u := by
  rw [pairs_eq]
  apply sum_congr rfl
  intro u hu
  have hn := (sample_mem.mp hu).2.2
  have he : (2:ℝ) ≤ (marks U u).card := by exact_mod_cast hn
  trans ∑ _ ∈ marks U u, (((marks U u).card:ℝ)-1) * (wt' U u * g u / u)
  · refine sum_congr rfl fun q hq => ?_
    obtain ⟨hk,hq'⟩ := backward hu hq
    trans ∑ _ ∈ (marks U u).erase q, wt' U u * g u / u
    · apply sum_congr rfl
      intro r hr
      rw [h _ hk _ hq' r (by rwa [(other_marks hu hq).1]),unmark hq]
    rw [sum_const,nsmul_eq_mul,card_erase_of_mem hq,Nat.cast_sub (by omega),Nat.cast_one]
  rw [sum_const,nsmul_eq_mul,wt']
  have h0 : (0:ℝ) < (marks U u).card := by linarith
  have h1 : (0:ℝ) < (marks U u).card - (1:ℝ) := by linarith
  have ht : 0 < u := (sample_mem.mp hu).1.1.1
  field_simp

noncomputable def test (p : ℕ) (C : ℕ → ℕ → ℕ) (k r q : ℕ) :=
  bit (C k r) k (q:ZMod p) ((carmichael k).gcd (q-1))
noncomputable def mainTerm (p : ℕ) (C : ℕ → ℕ → ℕ) (k r q : ℕ) :=
  active p (C k r) k ((carmichael k).gcd (q-1))
def selfCoeff (k _ : ℕ) := k
def switched (k r : ℕ) := k/r*(r-1)

end MarkRows

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace MarkRows
open ShiftedRow
variable {p k U V q c : ℕ} [Fact p.Prime]
variable {u r X m n : ℕ}

lemma factor_absent (hd : ¬p ∣ joint u) (hq : q ∈ marks U u) : ¬ p ∣ q-1 := by
  obtain ⟨hq,hv,_⟩ := Nat.mem_primeFactors.mp (mem_filter.mp hq).1
  have ht := carmichael_dvd hv
  rw [lam_prime_all hq] at ht
  exact fun h => hd (dvd_mul_of_dvd_right (h.trans ht) _)

lemma switched_absent (hk : k ∈ rows p X U) (hr : r ∈ marks U k) : ¬p ∣ switched k r := by
  have hd := (rows_mem.mp hk).2.1
  intro h
  rcases (Fact.out : p.Prime).dvd_mul.mp h with h|h
  · exact hd (dvd_mul_of_dvd_left (h.trans (Nat.div_dvd_of_dvd
      (Nat.mem_primeFactors.mp (mem_filter.mp hr).1).2.1)) _)
  exact factor_absent hd hr h

lemma split_marks (hu : u ∈ sample p X U) (hq : q ∈ marks U u) (hr : r ∈ (marks U u).erase q) :
    ∃ m, 0 < m ∧ u/q = m*r ∧ u/r = m*q := by
  have hr' : r ∈ marks U (u/q) := by rwa [(other_marks hu hq).1]
  have h0 : 0 < u/q := (rows_mem.mp (backward hu hq).1).1.1.1
  have ht := (marks_mem h0).mp hr'
  refine ⟨_,Nat.pos_of_mul_pos_right (show 0 < u/q/r*r by rwa [unmark hr']), (unmark hr').symm,?_⟩
  rw [←Nat.mul_div_cancel (u/q/r*q) ht.1.1.pos,mul_right_comm (u/q/r),unmark hr',unmark hq]

lemma active_eq (k g : ℕ) : active p k k g = ResidueRow.active p k g := by
  unfold active GeneralRow.slopeVal ResidueRow.active ResidueRow.slopeVal
  simp only [isUnit_iff_ne_zero,ne_eq,sub_eq_zero]
  split_ifs <;> first | rfl | solve_by_elim [Eq.symm] | grind

end MarkRows

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace MarkRows
open ShiftedRow
variable {p k U V q c : ℕ} [Fact p.Prime]
variable {u r X m n : ℕ}

lemma pairs_le (C : ℕ → ℕ → ℕ) : pairs p X U (mainTerm p C) ≤ mass (sample p X U) := by
  have he := pairs_normalize (p:=p) (X:=X) (U:=U) (fun _ _ _ => 1) (fun _ => 1)
    (fun _ _ _ _ _ _ => rfl)
  rw [mass,←he]
  unfold pairs
  refine sum_le_sum fun k _ => div_le_div_of_nonneg_right (sum_le_sum fun r _ =>
    mul_le_mul_of_nonneg_left (sum_le_sum fun q _ =>
      div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)) (wt_nonneg ..)) (Nat.cast_nonneg _)
  exact (le_abs_self _).trans (active_le ..)

end MarkRows

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace MarkRows
open ShiftedRow
variable {p k U V q c : ℕ} [Fact p.Prime]
variable {u r X m n : ℕ}

lemma allowance_nn (p m n : ℕ) : 0 ≤ allowance p m n := by
  have := mass_nonneg (Icc 1 (apMax n))
  unfold allowance; positivity

lemma correction {B Z e : ℝ} (h5 : 5 ≤ p) (he : 0 ≤ e)
    (h : ((p:ℝ)-3)*B ≤ ((p:ℝ)-2)^2*Z + ((p:ℝ)-1)*e) :
    (p:ℝ)/(p-1) * (B-Z) ≤ twoFactor p * B + e := by
  have h5' : (5:ℝ) ≤ p := by exact_mod_cast h5
  have h1 : (0:ℝ) < p-1 := by linarith
  have h2 : (0:ℝ) < p-2 := by linarith
  have hh : (p:ℝ) ≤ ((p:ℝ)-2)^2 := by nlinarith
  rw [twoFactor]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) p),
    mul_le_mul_of_nonneg_right hh (mul_nonneg h1.le he)]

end MarkRows

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace MarkRows
open ShiftedRow
variable {p k U V q c : ℕ} [Fact p.Prime]
variable {u r X m n : ℕ}

open OMA.TotientPrimePairs
lemma ratio_smooth (hU : 2 ≤ U) :
    smoothRatio (Nat.primesLE U) ≤ Real.exp 6 * (1+Real.log U) := by
  have h := log_nat_nonneg U
  refine le_trans (b:=∏ p ∈ Nat.primesLE U, Real.exp (singlePrimeWeight p)) ?_ ?_
  · refine prod_le_prod (fun p hp => inv_nonneg.mpr (primeEulerFactor_bounds
      (Nat.mem_primesLE.mp hp).2).1.le) ?_
    intro p hp
    refine le_trans ?_ (Real.add_one_le_exp _)
    have hp1 := (Nat.mem_primesLE.mp hp).2.one_lt
    have ht : (1:ℝ) < p := by exact_mod_cast hp1
    have h2 : (0:ℝ) < p-1 := by linarith
    have h3 : (0:ℝ) < p := by linarith
    rw [singlePrimeWeight,Nat.cast_sub hp1.le,Nat.cast_one,primeEulerFactor,
      show (1-(p:ℝ)⁻¹) = ((p:ℝ)-1)/p by field_simp,inv_div]
    field_simp
    linarith
  rw [←Real.exp_sum]
  refine (Real.exp_le_exp.mpr (sum_singlePrimeWeight_le hU)).trans ?_
  rw [add_comm _ (6:ℝ),Real.exp_add,Real.exp_log (by linarith)]

noncomputable def few (X U : ℕ) := (cyclicInputs X).filter fun u => (marks U u).card < 2

lemma no_mark_smooth (hk : k ∈ cyclicInputs X) (he : marks U k = ∅) :
    k ∈ smoothPart X (Nat.primesLE U) := by
  refine smoothPart_spec.mpr ⟨(cyclic_mem.mp hk).1,?_⟩
  intro r hr
  apply Nat.mem_primesLE.mpr
  refine ⟨le_of_not_gt fun h => ?_,Nat.prime_of_mem_primeFactors hr⟩
  have hh : r ∈ marks U k := mem_filter.mpr ⟨hr,h⟩
  simp [he] at hh

lemma few_subset (X U : ℕ) :
    few X U ⊆ smoothPart X (Nat.primesLE U) ∪ (Nat.primesLE X).biUnion fun q =>
      (smoothPart X (Nat.primesLE U)).image (q*·) := by
  intro u hu
  obtain ⟨hu,hb⟩ := mem_filter.mp hu
  by_cases he : marks U u = ∅
  · exact mem_union_left _ (no_mark_smooth hu he)
  obtain ⟨q,hq⟩ := nonempty_iff_ne_empty.mpr he
  obtain ⟨⟨h0,hx⟩,hc⟩ := cyclic_mem.mp hu
  obtain ⟨⟨ht,hd⟩,hl⟩ := (marks_mem h0).mp hq
  have h1 : Cyclic (u/q*q) := by rwa [unmark hq]
  have he' := marks_insert h1 ht hl
  rw [unmark hq] at he'
  rw [he',card_insert_of_notMem (fresh h1 ht)] at hb
  have hk : u/q ∈ cyclicInputs X := cyclic_mem.mpr
    ⟨⟨Nat.pos_of_mul_pos_right (show 0 < u/q*q by rwa [unmark hq]),(Nat.div_le_self ..).trans hx⟩,
      h1.down (dvd_mul_right ..)⟩
  exact mem_union_right _ (mem_biUnion.mpr ⟨q,Nat.mem_primesLE.mpr
    ⟨(Nat.le_of_dvd h0 hd).trans hx,ht⟩,mem_image.mpr
      ⟨u/q,no_mark_smooth hk (card_eq_zero.mp (by omega)),Nat.mul_div_cancel' hd⟩⟩)

lemma few_mass (hx : 0 < X) (hu : 2 ≤ U) : mass (few X U) ≤
    Real.exp 6 * (1+Real.log U) * (1+mass (Nat.primesLE X)) := by
  let S := smoothPart X (Nat.primesLE U)
  have hh : mass S ≤ Real.exp 6 * (1+Real.log U) := by
    rw [mass]
    simp only [one_div]
    exact (smooth_bounds hx _ (fun _ h => (Nat.mem_primesLE.mp h).2)).1.trans (ratio_smooth hu)
  refine (mass_mono (few_subset X U)).trans ((mass_union_le ..).trans
    ((add_le_add le_rfl (mass_biUnion_le ..)).trans ?_))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hh (add_nonneg zero_le_one (mass_nonneg _)))
  rw [mul_add,mul_one,show mass (Nat.primesLE X) = ∑ q ∈ Nat.primesLE X, 1/(q:ℝ) from rfl,mul_sum]
  apply add_le_add le_rfl
  apply sum_le_sum
  intro q hq
  rw [mass_scaling _ (Nat.mem_primesLE.mp hq).2.pos,mul_one_div]
end MarkRows

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace MarkRows
open ShiftedRow
variable {p k U V q c : ℕ} [Fact p.Prime]
variable {u r X m n : ℕ}

lemma apStart_log : ∀ᶠ n : ℕ in atTop, Real.log (apStart n) ≤ (2:ℝ)^(n^2) := by
  filter_upwards [squareNat_top.eventually (eighth_top.eventually log_size_upper)] with n hn
  refine le_trans hn (pow_le_pow_right₀ (by norm_num) ?_)
  omega

lemma few_small (m : ℕ) : ∀ᶠ n : ℕ in atTop,
    mass (few (apMax n) (apStart n)) ≤ mass (Icc 1 (apMax n))/(n:ℝ)^m := by
  filter_upwards [apStart_log,squareNat_top.eventually prime_mass_scale,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (26 * Real.exp 6)),
    two_dominates_pow (m+3),eventually_ge_atTop 1] with n hu hp h0 ht hn
  have h1 : (1:ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hx : 0 < apMax n := lt_of_lt_of_le (by decide) (sizeR_two _)
  have hm : 1+mass (Nat.primesLE (apMax n)) ≤ 13*(n:ℝ)^2 := by
    rw [Nat.cast_pow] at hp
    change 1+(∑ p ∈ Nat.primesLE (sizeR (n^2)), 1 / (p:ℝ)) ≤ _
    linarith [one_le_pow₀ h1 (n:=2)]
  have hh : 1+Real.log (apStart n) ≤ 2*2^(n^2) := by
    linarith only [hu,one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n:=n^2)]
  rw [le_div_iff₀ (by positivity)]
  refine le_trans (b:=Real.exp 6 * (2*2^(n^2)) * (13*(n:ℝ)^2) * (n:ℝ)^m)
    (mul_le_mul_of_nonneg_right ((few_mass hx (sizeR_two _)).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le) hm (add_nonneg zero_le_one (mass_nonneg _))
      (by positivity))) (by positivity)) ?_
  refine le_trans (b:=(2:ℝ)^(n^2) * (n:ℝ)^(m+3)) ?_ ?_
  · rw [pow_add]
    linarith only [mul_le_mul_of_nonneg_right (show 26 * Real.exp 6 ≤ (n:ℝ) from h0)
      (show 0 ≤ (2:ℝ)^(n^2) * (n:ℝ)^m * (n:ℝ)^2 by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_left (show (n:ℝ)^(m+3) ≤ ((2:ℝ)^n)^2 by
    linarith only [ht,pow_nonneg (Nat.cast_nonneg (α:=ℝ) n) (m+3)]) (by positivity)) ?_
  rw [←pow_mul,←pow_add]
  exact le_trans (pow_le_pow_right₀ (by norm_num) (show n^2 + n*2 ≤ 4*(n^2+1) by nlinarith))
    ((log_size_low _).trans (mass_sides hx).1)
end MarkRows

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace JointSieve
open MarkRows ShiftedRow
variable {X Y Z T U V k q p r d D M : ℕ}

lemma gap_cop (hc : Cyclic k) : (gapPrime k).Coprime (joint k) := by
  refine Nat.Coprime.mul_right ?_ hc.gap_coprime
  apply Nat.coprime_of_dvd
  intro r hr hd hl
  have hh : r ∣ carmichael k := by
    have he : gapPrime k + carmichael k = k := Nat.sub_add_cancel
      (lam_le_self (Nat.pos_of_ne_zero hc.sq.ne_zero))
    exact (Nat.dvd_add_iff_right hd).mpr (by rwa [he])
  exact hr.not_dvd_one (hc.cop.gcd_eq_one ▸ Nat.dvd_gcd hl hh)

def screen (Y D : ℕ) := (Nat.primesLE Y).filter fun r => ¬ r ∣ D
def pad (Y D : ℕ) := ∏ r ∈ screen Y D, r
def lifted (Y D k : ℕ) := joint k * pad Y D
def support (Y u : ℕ) := (Nat.primesLE Y).filter (· ∣ joint u)
def readSet (Y D k g : ℕ) := (screen Y D).filter fun r => r ∣ joint k ∨ r ∣ g

lemma pad_pos (Y D : ℕ) : 0 < pad Y D := by
  exact prod_pos fun _ h => (Nat.mem_primesLE.mp (mem_filter.mp h).1).2.pos

lemma pad_cop (Y D : ℕ) : D.Coprime (pad Y D) := by
  apply Nat.Coprime.symm
  exact Nat.coprime_prod_left_iff.mpr fun r h =>
    (Nat.mem_primesLE.mp (mem_filter.mp h).1).2.coprime_iff_not_dvd.mpr (mem_filter.mp h).2

lemma lift_cop (hc : D.Coprime (joint k)) (Y : ℕ) : D.Coprime (lifted Y D k) :=
  hc.mul_right (pad_cop ..)

lemma lift_dvd (Y D k : ℕ) : joint k ∣ lifted Y D k := dvd_mul_right ..

lemma lift_clash (hy : Y ≤ Z) (D k X : ℕ) :
    rowClash X Z (lifted Y D k) = rowClash X Z (joint k) := by
  unfold rowClash
  congr 1
  apply filter_congr
  intro r hr
  obtain ⟨_,hr,hl⟩ := abovePrimes_spec.mp hr
  refine ⟨fun h => (hr.dvd_mul.mp h).resolve_right ?_,fun h => h.trans (lift_dvd ..)⟩
  intro hd
  obtain ⟨s,hs,hh⟩ := (hr.prime.dvd_finsetProd_iff (fun s => s)).mp hd
  obtain ⟨hh',hs⟩ := Nat.mem_primesLE.mp (mem_filter.mp hs).1
  exact (hy.trans_lt hl).not_ge (((Nat.prime_dvd_prime_iff_eq hr hs).mp hh).le.trans hh')

lemma lift_gcd {v : ℕ} (hd : v ∣ joint k) (Y D n : ℕ) :
    v.gcd ((lifted Y D k).gcd n) = v.gcd n := by
  rw [←Nat.gcd_assoc,Nat.gcd_eq_left (hd.trans (lift_dvd ..))]
end JointSieve

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace JointSieve
open MarkRows ShiftedRow
variable {X Y Z T U V k q p r d D M : ℕ}

lemma pad_le (Y D : ℕ) : pad Y D ≤ 4^Y := by
  refine le_trans ?_ (primorial_le_four_pow Y)
  rw [primorial_eq_prod_primesLE]
  exact Nat.le_of_dvd (prod_pos fun _ h => (Nat.mem_primesLE.mp h).2.pos)
    (prod_dvd_prod_of_subset _ _ (fun r => r) (filter_subset ..))

lemma lift_le (hy : 4^Y ≤ X) (hk : k ∈ cyclicInputs X) : lifted Y D k ≤ X^5 := by
  obtain ⟨⟨hl,hx⟩,_⟩ := cyclic_mem.mp hk
  refine le_trans (Nat.mul_le_mul (Nat.mul_le_mul hx ((lam_le_self hl).trans hx))
    ((pad_le Y D).trans hy)) ?_
  rw [←sq,←pow_succ]
  exact Nat.pow_le_pow_right (hl.trans hx) (by decide)

lemma joint_prime (hr : r.Prime) (hq : q.Prime) (hl : r < q) (hc : Cyclic (k*q)) :
    r ∣ joint (k*q) ↔ r ∣ joint k ∨ r ∣ q-1 := by
  have hh : ¬r ∣ q := fun h => hl.ne ((Nat.prime_dvd_prime_iff_eq hr hq).mp h)
  rw [joint,carmichael_mul (Nat.coprime_of_squarefree_mul hc.sq),lam_prime_all hq]
  constructor
  · intro h
    rcases hr.dvd_mul.mp h with h|h
    · exact Or.inl (dvd_mul_of_dvd_left ((hr.dvd_mul.mp h).resolve_right hh) _)
    exact (hr.dvd_mul.mp (h.trans (Nat.lcm_dvd_mul ..))).imp_left (fun h => dvd_mul_of_dvd_right h _)
  rintro (h|h)
  · rcases hr.dvd_mul.mp h with h|h
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _
    exact dvd_mul_of_dvd_right (h.trans (Nat.dvd_lcm_left ..)) _
  exact dvd_mul_of_dvd_right (h.trans (Nat.dvd_lcm_right ..)) _

lemma read_eq (hq : q.Prime) (hy : Y < q) (hc : Cyclic (k*q)) (hd : D.Coprime (joint (k*q))) :
    readSet Y D k ((lifted Y D k).gcd (q-1)) = support Y (k*q) := by
  ext r
  simp only [readSet,screen,support,mem_filter]
  by_cases hr : r ∈ Nat.primesLE Y
  · obtain ⟨hl,ht⟩ := Nat.mem_primesLE.mp hr
    rw [joint_prime ht hq (hl.trans_lt hy) hc]
    constructor
    · rintro ⟨⟨_,_⟩,h⟩
      exact ⟨hr,h.imp_right (fun h => h.trans (Nat.gcd_dvd_right ..))⟩
    rintro ⟨_,h⟩
    have he : ¬r ∣ D := fun h' => ht.not_dvd_one (hd.gcd_eq_one ▸ Nat.dvd_gcd h'
      ((joint_prime ht hq (hl.trans_lt hy) hc).mpr h))
    have hv : r ∣ pad Y D := dvd_prod_of_mem (fun r => r) (mem_filter.mpr ⟨hr,he⟩)
    exact ⟨⟨hr,he⟩,h.imp_right (Nat.dvd_gcd (dvd_mul_of_dvd_right hv _))⟩
  simp [hr]

lemma k_coprime (Y D k v : ℕ) :
    k.Coprime ((lifted Y D k).gcd v) ↔ k.Coprime v := by
  rw [Nat.Coprime,Nat.Coprime,lift_gcd (dvd_mul_right k (carmichael k))]
end JointSieve

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace JointSieve
open MarkRows ShiftedRow
variable {X Y Z T U V k q p r d D M : ℕ}

variable {L : ℕ} [NeZero D]
noncomputable def traceSum (L U V : ℕ) (F : ZMod D → ℕ → ℝ) :=
  ∑ q ∈ primeSlice U V, F q (L.gcd (q-1))/q

lemma traceSum_eq (hu : D ≤ U) (F : ZMod D → ℕ → ℝ) :
    traceSum L U V F =
      ∑ a : (ZMod D)ˣ, rowAverage (F a.val) L (primeClass U V a) := by
  simp only [rowAverage,primeClass,sum_filter]
  rw [sum_comm,traceSum]
  apply sum_congr rfl
  intro q hq
  obtain ⟨hl,_,hq⟩ := mem_primeSlice.mp hq
  have ht := hq.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (NeZero.pos D) (hu.trans_lt hl))
  obtain ⟨x,hx⟩ := (ZMod.isUnit_iff_coprime q D).mpr ht
  rw [sum_eq_single x]
  · rw [if_pos hx.symm,hx]
  · intro y _ hy
    exact if_neg fun he => hy (Units.ext (he.symm.trans hx.symm))
  · simp

lemma zero_trace {E : ℝ} (he : 0 ≤ E) (hu : D ≤ U)
    (hr : ∀ (a : (ZMod D)ˣ) (f : ℕ → ℝ), (∀ g, |f g| ≤ 1) → residueError L U V a f ≤ E)
    (F : ZMod D → ℕ → ℝ) (hf : ∀ x g, |F x g| ≤ 1)
    (hz : ∀ q ∈ primeSlice U V, ∑ x : (ZMod D)ˣ, F x.val (L.gcd (q-1)) = 0) :
    |traceSum L U V F| ≤ D * E := by
  have hh : ∑ a : (ZMod D)ˣ, rowAverage (F a.val) L (primeSlice U V)/D.totient = 0 := by
    rw [←Finset.sum_div]
    unfold rowAverage
    rw [sum_comm]
    suffices ∑ q ∈ primeSlice U V, ∑ a : (ZMod D)ˣ, F a.val (L.gcd (q-1)) / q = 0 by
      rw [this,zero_div]
    apply sum_eq_zero
    intro q hq
    rw [←Finset.sum_div,hz q hq,zero_div]
  rw [traceSum_eq hu,←sub_zero (∑ a : (ZMod D)ˣ, _),←hh,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun a _ => hr a _ (hf a.val)).trans ?_)
  rw [sum_const,nsmul_eq_mul,card_univ,ZMod.card_units_eq_totient]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.totient_le _)) he

lemma trace_bound {E B : ℝ} (he : 0 ≤ E) (hu : D ≤ U) (hb : 0 < B)
    (hr : ∀ (a : (ZMod D)ˣ) (f : ℕ → ℝ), (∀ g, |f g| ≤ 1) → residueError L U V a f ≤ E)
    (F : ZMod D → ℕ → ℝ) (hf : ∀ x g, |F x g| ≤ B)
    (hz : ∀ q ∈ primeSlice U V, ∑ x : (ZMod D)ˣ, F x.val (L.gcd (q-1)) = 0) :
    |traceSum L U V F| ≤ B * (D * E) := by
  have hh := zero_trace he hu hr (fun x g => F x g / B) (fun x g => by
    rw [abs_div,abs_of_pos hb,div_le_iff₀ hb,one_mul];exact hf x g) (fun q hq => by
      rw [←Finset.sum_div,hz q hq,zero_div])
  have he' : traceSum L U V (fun x g => F x g / B) = traceSum L U V F / B := by
    rw [traceSum,traceSum,Finset.sum_div]
    exact sum_congr rfl fun q _ => div_right_comm ..
  rw [he',abs_div,abs_of_pos hb,div_le_iff₀ hb,mul_comm _ B] at hh
  exact hh
end JointSieve

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace JointSieve
open MarkRows ShiftedRow
variable {X Y Z T U V k q p r d D M : ℕ}

structure Rule (X U Y M : ℕ) (E : ℕ → ℝ) : Prop where
  ym : Y ≤ M
  mu : M ≤ U
  nn : ∀ k, 0 ≤ E k
  bound : ∀ k ∈ cyclicInputs X, ∀ V : ℕ, U ≤ V → V ≤ X →
    ∀ D : ℕ, ∀ [NeZero D], D ≤ M → D.Coprime (joint k) →
    ∀ (a : (ZMod D)ˣ) (f : ℕ → ℝ), (∀ g, |f g| ≤ 1) →
      residueError (lifted Y D k) U V a f ≤ E k

noncomputable def budget (X U : ℕ) (E : ℕ → ℝ) (k : ℕ) :=
  E k + mass ((primeSlice U (X/k)).filter (· ∣ joint k))

noncomputable def total (X U : ℕ) (E : ℕ → ℝ) :=
  ∑ k ∈ cyclicInputs X, budget X U E k / k

variable {E : ℕ → ℝ}
lemma Rule.budget_nn (h : Rule X U Y M E) (k : ℕ) : 0 ≤ budget X U E k :=
  add_nonneg (h.nn k) (mass_nonneg _)
lemma Rule.total_nn (h : Rule X U Y M E) : 0 ≤ total X U E :=
  sum_nonneg fun k _ => div_nonneg (h.budget_nn k) (Nat.cast_nonneg _)

noncomputable def noise (X Z : ℕ) (c : ℝ) (k : ℕ) :=
  4 * mass (rowClash X Z (joint k)) + c

lemma make_rule (ht : UniformMod T)
    (hl : T ≤ U) (hu : 2 ≤ U) (hy : 4^Y ≤ X) (hY : Y ≤ M) (hM : M ≤ Z) (hZ : Z ≤ U)
    {B : ℝ} (hb0 : 0 ≤ B) (hb : 2*((∑' n : ℕ, primeErr n) + (T:ℝ)^40) ≤ B*Real.log U)
    (hT : 0 < T)
    {A t : ℝ} (ha : 0 ≤ A) (h : ProgressionBound X 1 A (fun q => 1 / (q:ℝ)))
    (ht0 : 0 ≤ t) (hz : t*Real.log Z ≤ 1/8) :
    Rule X U Y M (noise X Z (mixCost X T Z A B t)) := by
  have hx : 0 < X := lt_of_lt_of_le (by positivity) hy
  refine ⟨hY,hM.trans hZ,fun k => add_nonneg (mul_nonneg (by norm_num) (mass_nonneg _))
    (mixCost_nn hx ha hb0),?_⟩
  intro k hk V hv hV D _ hd hc a f hf
  have hk0 := (cyclic_mem.mp hk).1.1
  have he := ht.gcd_mix_wide (lift_cop hc Y)
    (Nat.mul_pos (Nat.mul_pos hk0 (lam_pos hk0)) (pad_pos ..)) (lift_le hy hk)
    hl hu hv hV hb0 hb hT (hd.trans hM) ha h ht0 hz a hf
  rwa [lift_clash (hY.trans hM)] at he

lemma total_bound {A c : ℝ} (ha : 0 ≤ A) (hc : 0 ≤ c) (hu : 0 < U) (hz : 0 < Z)
    (h : ProgressionBound X 1 A (fun q => 1 / (q:ℝ))) :
    total X U (noise X Z c) ≤ mass (Icc 1 X) *
      (4*(1+2*A)*A*(1/(Z:ℝ)) + c + (1+2*A)*(1/(U:ℝ))) := by
  have hh : cyclicInputs X ⊆ Icc 1 X := fun k hk => mem_Icc.mpr (cyclic_mem.mp hk).1
  have h1 := jointClash_bound hz ha h
  have h2 := mul_le_mul_of_nonneg_left (mass_mono hh) hc
  have h3 := joint_repeat_mass (S:=cyclicInputs X) (Subset.refl _) hu ha h
    (V:=fun k => X/k) (fun _ _ => Nat.div_le_self ..)
  rw [show mass (cyclicInputs X) = ∑ k ∈ cyclicInputs X, 1/(k:ℝ) from rfl,mul_sum] at h2
  simp only [←mul_div_assoc,mul_one] at h2
  simp only [total,budget,noise,add_div,mul_div_assoc (4:ℝ),sum_add_distrib,←mul_sum]
  linarith only [h1,h2,h3]
end JointSieve

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace JointSieve
open MarkRows ShiftedRow
variable {X Y Z T U V k q p r d D M : ℕ}

variable {E : ℕ → ℝ} {B : ℝ} [NeZero D]
lemma Rule.row (h : Rule X U Y M E) (hk : k ∈ cyclicInputs X) (hv : U ≤ X/k)
    (hd : D ≤ M) (hc : D.Coprime (joint k)) (hb : 0 < B)
    (F : ZMod D → ℕ → ℝ) (hf : ∀ x g, |F x g| ≤ B)
    (hz : ∀ q ∈ primeSlice U (X/k), ∑ x : (ZMod D)ˣ,
      F x.val ((lifted Y D k).gcd (q-1)) = 0) :
    |∑ q ∈ fullRow k U (X/k), F q ((lifted Y D k).gcd (q-1)) / q| ≤
      B * (D * budget X U E k) := by
  let L := lifted Y D k
  let G := fun x g => if k.Coprime g then F x g else 0
  have hg (x g) : |G x g| ≤ B := by unfold G; split; exact hf x g; rw [abs_zero]; exact hb.le
  have ht (q) (hq : q ∈ primeSlice U (X/k)) :
      ∑ x : (ZMod D)ˣ, G x.val (L.gcd (q-1)) = 0 := by
    unfold G
    split_ifs
    · exact hz q hq
    simp
  have ha := trace_bound (h.nn k) (hd.trans h.mu) hb
    (h.bound k hk _ hv (Nat.div_le_self ..) D hd hc) G hg ht
  let S := primeSlice U (X/k)
  have he : |(∑ q ∈ fullRow k U (X/k), F q (L.gcd (q-1)) / q) - traceSum L U (X/k) G| ≤
      B * mass (S.filter (· ∣ joint k)) := by
    rw [fullRow,sum_filter,traceSum,←sum_sub_distrib,mass,sum_filter,mul_sum]
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum ?_)
    intro q hq
    rw [(cyclic_mem.mp hk).2.insert_iff (mem_primeSlice.mp hq).2.2]
    by_cases hh : q ∣ joint k
    · simp only [hh,not_true_eq_false,false_and,if_false,zero_sub,abs_neg,abs_div,
        abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) q),if_true,mul_one_div]
      exact div_le_div_of_nonneg_right (hg ..) (Nat.cast_nonneg _)
    simp only [G,L,k_coprime,hh,not_false_eq_true,true_and,if_false,mul_zero]
    split <;> simp
  have h1 : (1:ℝ) ≤ D := Nat.one_le_cast.mpr (NeZero.pos D)
  have h2 := mul_le_mul_of_nonneg_right h1
    (mul_nonneg hb.le (mass_nonneg (S.filter (· ∣ joint k))))
  rw [←sub_add_cancel (∑ q ∈ fullRow k U (X/k), _) (traceSum L U (X/k) G)]
  refine (abs_add_le ..).trans ((add_le_add he ha).trans ?_)
  change B * mass (S.filter (· ∣ joint k)) + _ ≤ B * (D * (E k + mass (S.filter (· ∣ joint k))))
  linarith only [h2]
end JointSieve

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace JointSieve
open MarkRows ShiftedRow
variable {X Y Z T U V k q p r d D M : ℕ}

variable {c : ℕ} [Fact p.Prime] [NeZero d]

noncomputable def delta (c k : ℕ) (x : ZMod p) (g : ℕ) : ℝ :=
  ((p:ℝ)-2) * bit c k x g - active p c k g

noncomputable def delta' (c k : ℕ) (x : ZMod p) (g : ℕ) : ℝ :=
  if x = 1 then 0 else delta c k x g

lemma delta_le (c k : ℕ) (x : ZMod p) (g : ℕ) : |delta c k x g| ≤ p := by
  have h := sub_nonneg.mpr (two_le (p:=p))
  unfold delta
  refine (abs_sub ..).trans ?_
  rw [abs_mul,abs_of_nonneg h]
  linarith only [mul_le_mul_of_nonneg_left (bit_le c k g x) h,active_le p c k g]

lemma delta_zero (hc : ¬p ∣ c) (hk : p.Coprime (carmichael k)) (q : ℕ) :
    ∑ x : (ZMod p)ˣ, delta' c k x.val ((carmichael k).gcd (q-1)) = 0 := by
  let g := (carmichael k).gcd (q-1)
  have hh : delta c k (1:ZMod p) g = -active p c k g := by
    simp [delta,bit,ZMod.natCast_eq_zero_iff,hc]
  trans ∑ x ∈ (univ : Finset (ZMod p)ˣ).erase 1, delta c k x.val g
  · rw [←filter_ne',sum_filter]
    apply sum_congr rfl
    intro x _
    by_cases hx : x = 1
    · simp [hx,delta']
    have hhx : x.val ≠ 1 := fun ht => hx (Units.ext ht)
    rw [delta',if_neg hhx,if_pos hx]
  rw [sum_erase_eq_sub (mem_univ _),Units.val_one,hh]
  simp only [delta,g,sum_sub_distrib,←mul_sum,bit_total hk,sum_const,nsmul_eq_mul,card_univ,
    ZMod.card_units_eq_totient,tot_cast]
  ring

lemma crt_zero (h : p.Coprime d) (A : ZMod p → ℝ) (B : ZMod d → ℝ)
    (ha : ∑ x : (ZMod p)ˣ, A x.val = 0) :
    ∑ z : (ZMod (p*d))ˣ, A ((ZMod.chineseRemainder h) z.val).1 *
      B ((ZMod.chineseRemainder h) z.val).2 = 0 := by
  let e := ((Units.mapEquiv (ZMod.chineseRemainder h).toMulEquiv).trans MulEquiv.prodUnits).toEquiv
  let f := fun w : (ZMod p)ˣ × (ZMod d)ˣ => A w.1.val * B w.2.val
  change ∑ z, f (e z) = 0
  rw [Equiv.sum_comp e f,Fintype.sum_prod_type,sum_comm]
  simp only [f,←sum_mul,ha,zero_mul,sum_const_zero]
end JointSieve

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace JointSieve
open MarkRows ShiftedRow
variable {X Y Z T U V k q p r d D M : ℕ}

variable {c : ℕ} [Fact p.Prime] [NeZero d] {B : ℝ}
noncomputable def withDiv (Y d : ℕ) (W : Finset ℕ → ℝ) (u : ℕ) :=
  if d ∣ gapPrime u then W (support Y u) else 0

noncomputable def crtTest (h : p.Coprime d) (c k Y : ℕ) (W : Finset ℕ → ℝ)
    (z : ZMod (p*d)) (g : ℕ) :=
  delta' c k ((ZMod.chineseRemainder h) z).1 ((carmichael k).gcd g) *
  (GeneralRow.bit k ((ZMod.chineseRemainder h) z).2 ((carmichael k).gcd g) *
    W (readSet Y (p*d) k g))

lemma crtTest_le (h : p.Coprime d) (c k Y : ℕ) {W : Finset ℕ → ℝ}
    (hw : ∀ s, |W s| ≤ B) (z : ZMod (p*d)) (g : ℕ) :
    |crtTest h c k Y W z g| ≤ (p:ℝ)*B := by
  have hb := (abs_nonneg _).trans (hw ∅)
  rw [crtTest,abs_mul,abs_mul]
  apply mul_le_mul _ _ (by positivity) (Nat.cast_nonneg _)
  · unfold delta'; split
    · rw [abs_zero]; positivity
    exact delta_le ..
  exact (mul_le_mul (GeneralRow.bit_le ..) (hw _) (abs_nonneg _) zero_le_one).trans (one_mul _).le

lemma lam_lift (Y D k q : ℕ) :
    (carmichael k).gcd ((lifted Y D k).gcd (q-1)) = (carmichael k).gcd (q-1) :=
  lift_gcd (dvd_mul_left (carmichael k) k) .. 

lemma crtTest_total (h : p.Coprime d) (hc : ¬p ∣ c) (hk : p.Coprime (joint k))
    (W : Finset ℕ → ℝ) (q Y : ℕ) :
    ∑ z : (ZMod (p*d))ˣ, crtTest h c k Y W z.val ((lifted Y (p*d) k).gcd (q-1)) = 0 := by
  simp only [crtTest,lam_lift]
  exact crt_zero h (fun x => delta' c k x ((carmichael k).gcd (q-1)))
    (fun y => GeneralRow.bit k y ((carmichael k).gcd (q-1)) *
      W (readSet Y (p*d) k ((lifted Y (p*d) k).gcd (q-1))))
    (delta_zero hc (hk.of_dvd_right (dvd_mul_left (carmichael k) k)) q)

lemma crtTest_exact (h : p.Coprime d) (hY : Y ≤ U) (hu : p ≤ U)
    (hk : p.Coprime (joint k)) (W : Finset ℕ → ℝ) (c : ℕ) (hq : q ∈ fullRow k U V) :
    crtTest h c k Y W (q:ZMod (p*d)) ((lifted Y (p*d) k).gcd (q-1)) =
      if (q:ZMod p) ≠ 1 then
        delta c k (q:ZMod p) ((carmichael k).gcd (q-1)) * withDiv Y d W (k*q) else 0 := by
  have hp := absent_mul_iff hk hu hq
  obtain ⟨hq,hc⟩ := mem_filter.mp hq
  obtain ⟨hl,_,hq⟩ := mem_primeSlice.mp hq
  have hk0 := Nat.pos_of_mul_pos_right (Nat.pos_of_ne_zero hc.sq.ne_zero)
  rw [crtTest,map_natCast,lam_lift]
  change delta' c k (q:ZMod p) _ * (GeneralRow.bit k (q:ZMod d) _ * _) = _
  rw [GeneralRow.bit_exact hk0 hq (outside hc hq),delta',withDiv]
  by_cases hh : (q:ZMod p) = 1
  · simp [hh]
  rw [if_neg hh,if_pos hh]
  by_cases hd : d ∣ gapPrime (k*q)
  · have he := ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr (hp.mpr hh)).mul_left
      ((gap_cop hc).of_dvd_left hd)
    rw [if_pos hd,if_pos hd,one_mul,read_eq hq (hY.trans_lt hl) hc he]
  rw [if_neg hd,if_neg hd,zero_mul]
end JointSieve

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace JointSieve
open MarkRows ShiftedRow
variable {X Y Z T U V k q p r d D M : ℕ}

variable {E : ℕ → ℝ} {c : ℕ} [Fact p.Prime] [NeZero d] {B : ℝ}
lemma Rule.delta_row (h : Rule X U Y M E) (hk : k ∈ rows p X U)
    (hd : p*d ≤ M) (hpd : p.Coprime d) (hc : ¬p ∣ c)
    {W : Finset ℕ → ℝ} (hb : 0 < B) (hw : ∀ s, |W s| ≤ B) :
    |∑ q ∈ openRow p k U (X/k),
      delta c k (q:ZMod p) ((carmichael k).gcd (q-1)) * withDiv Y d W (k*q) / q| ≤
      ((p:ℝ)*B) * ((p*d:ℕ) * budget X U E k) := by
  have hp := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr (rows_mem.mp hk).2.1
  have hp0 := (Fact.out : p.Prime).pos
  have hu := (Nat.le_mul_of_pos_right p (NeZero.pos d)).trans (hd.trans h.mu)
  by_cases ht : d.Coprime (joint k)
  · have hh := h.row (mem_filter.mp hk).1 (rows_mem.mp hk).2.2.2 hd (hp.mul_left ht)
      (show 0 < (p:ℝ)*B by positivity) (crtTest hpd c k Y W)
      (crtTest_le hpd c k Y hw) (fun q _ => crtTest_total hpd hc hp W q Y)
    refine le_trans (le_of_eq ?_) hh
    rw [openRow_eq hp hu,sum_filter]
    congr 1
    apply sum_congr rfl
    intro q hq
    rw [crtTest_exact hpd (h.ym.trans h.mu) hu hp W c hq]
    split <;> simp
  have he (q) (hq : q ∈ openRow p k U (X/k)) : withDiv Y d W (k*q) = 0 := by
    exact if_neg (fun hh => ht ((gap_cop (openRow_mem.mp hq).2.1).of_dvd hh
      (joint_dvd_of (dvd_mul_right ..))))
  rw [sum_eq_zero (fun q hq => by rw [he q hq,mul_zero,zero_div]),abs_zero]
  have := h.budget_nn k
  positivity

lemma pairs_bound {f : ℕ → ℕ → ℕ → ℝ} (h : Rule X U Y M E)
    (hb : 0 ≤ B)
    (hf : ∀ k ∈ rows p X U, ∀ r ∈ marks U k,
      |∑ q ∈ openRow p k U (X/k), f k r q / q| ≤ B * budget X U E k) :
    |pairs p X U f| ≤ B * total X U E := by
  unfold pairs total
  have ht := sum_le_sum_of_subset_of_nonneg (f:=fun k => budget X U E k / k)
    (show rows p X U ⊆ cyclicInputs X from filter_subset ..)
    (fun k _ _ => div_nonneg (h.budget_nn _) (Nat.cast_nonneg _))
  refine (abs_sum_le_sum_abs ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_left ht hb))
  rw [mul_sum]
  apply sum_le_sum
  intro k hk
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) k),←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine (abs_sum_le_sum_abs ..).trans (le_trans ?_
    (mul_le_of_le_one_left (mul_nonneg hb (h.budget_nn k)) (wt_le hk)))
  rw [sum_mul]
  apply sum_le_sum
  intro r hr
  rw [abs_mul,abs_of_nonneg (wt_nonneg ..)]
  exact mul_le_mul_of_nonneg_left (hf k hk r hr) (wt_nonneg ..)
end JointSieve

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace JointSieve
open MarkRows ShiftedRow
variable {X Y Z T U V k q p r d D M : ℕ}

variable [Fact p.Prime]
noncomputable def weigh (w : ℕ → ℝ) (f : ℕ → ℕ → ℕ → ℝ) (k r q : ℕ) :=
  f k r q * w (k*q)
noncomputable def wsum (s : Finset ℕ) (w : ℕ → ℝ) := ∑ u ∈ s, w u / u
noncomputable def takeDiv (p : ℕ) (w : ℕ → ℝ) (u : ℕ) :=
  if p ∣ gapPrime u then w u else 0

lemma pairs_add_w (w : ℕ → ℝ) (f g : ℕ → ℕ → ℕ → ℝ)
    (h : ∀ u ∈ sample p X U, ∀ q ∈ marks U u, ∀ r ∈ (marks U u).erase q,
       f (u/q) r q + g (u/r) q r = w u) :
    pairs p X U f + pairs p X U g = wsum (sample p X U) w := by
  have he := pairs_normalize (p:=p) (X:=X) (U:=U) (fun k _ q => w (k*q)) w
    (fun _ _ _ _ _ _ => rfl)
  change _ = ∑ u ∈ sample p X U, w u/u
  rw [←he,pairs_eq,pairs_eq,pairs_eq,←sum_add_distrib]
  apply sum_congr rfl
  intro u hu
  rw [pair_swap (marks U u) (fun q r => wt' U u * g (u/q) r q / u),←sum_add_distrib]
  apply sum_congr rfl
  intro q hq
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro r hr
  rw [←add_div,←mul_add,h u hu q hq r hr,unmark hq]

lemma weighted_switch (w : ℕ → ℝ) :
    pairs p X U (weigh w (mainTerm p selfCoeff)) + pairs p X U (weigh w (test p switched)) =
      wsum (sample p X U) w := by
  apply pairs_add_w
  intro u hu q hq r hr
  rw [weigh,weigh,unmark hq,unmark (mem_erase.mp hr).2,←add_mul]
  suffices mainTerm p selfCoeff (u/q) r q + test p switched (u/r) q r = 1 by rw [this,one_mul]
  obtain ⟨m,hm,hk,hl⟩ := split_marks hu hq hr
  have hp := factor_absent (sample_mem.mp hu).2.1 hq
  obtain ⟨⟨_,_,hq'⟩,hc,_⟩ := openRow_mem.mp (backward hu hq).2
  obtain ⟨⟨_,_,hr'⟩,hd,_⟩ := openRow_mem.mp (backward hu (mem_erase.mp hr).2).2
  rw [hk] at hc
  rw [hl] at hd
  rw [hk,hl,mainTerm,test,selfCoeff,switched,Nat.mul_div_cancel _ hq'.pos,active_eq]
  exact complement hm hq' hr' (outside hc hq') (outside hd hr') hp

lemma weighted_test (w : ℕ → ℝ) :
    pairs p X U (weigh w (test p selfCoeff)) =
      wsum (sample p X U) (takeDiv p w) := by
  refine pairs_normalize _ _ ?_
  intro k hk q hq r _
  obtain ⟨⟨_,_,hq⟩,hc,_⟩ := openRow_mem.mp hq
  have he : test p selfCoeff k r q = if p ∣ gapPrime (k*q) then 1 else 0 :=
    GeneralRow.bit_exact (p:=p) (rows_mem.mp hk).1.1.1 hq (outside hc hq)
  rw [weigh,he,takeDiv]
  split <;> simp

lemma weighted_le {w : ℕ → ℝ} (hw : ∀ u, 0 ≤ w u) (C : ℕ → ℕ → ℕ) :
    pairs p X U (weigh w (mainTerm p C)) ≤ wsum (sample p X U) w := by
  have he := pairs_normalize (p:=p) (X:=X) (U:=U) (fun k _ q => w (k*q)) w
    (fun _ _ _ _ _ _ => rfl)
  rw [wsum,←he]
  unfold pairs
  refine sum_le_sum fun k _ => div_le_div_of_nonneg_right (sum_le_sum fun r _ =>
    mul_le_mul_of_nonneg_left (sum_le_sum fun q _ =>
      div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)) (wt_nonneg ..)) (Nat.cast_nonneg _)
  exact mul_le_of_le_one_left (hw _) ((le_abs_self _).trans (active_le ..))
end JointSieve

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace JointSieve
open MarkRows ShiftedRow
variable {X Y Z T U V k q p r d D M : ℕ}

variable {E : ℕ → ℝ} [Fact p.Prime] [NeZero d] {B : ℝ} {W : Finset ℕ → ℝ}
lemma pairs_linear (w : ℕ → ℝ) (C : ℕ → ℕ → ℕ) :
    ((p:ℝ)-2)*pairs p X U (weigh w (test p C)) - pairs p X U (weigh w (mainTerm p C)) =
    pairs p X U (fun k r q =>
      delta (C k r) k (q:ZMod p) ((carmichael k).gcd (q-1)) * w (k*q)) := by
  unfold pairs
  rw [mul_sum,←sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [←mul_div_assoc,←sub_div,mul_sum,←sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun r _ => ?_
  rw [mul_left_comm,←mul_sub,mul_sum,←sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun q _ => ?_
  simp only [delta,weigh,test,mainTerm]; ring

lemma Rule.conditional (h : Rule X U Y M E)
    (hd : p*d ≤ M) (hpd : p.Coprime d)
    (hb : 0 < B) (hw : ∀ s, |W s| ≤ B)
    {C : ℕ → ℕ → ℕ} (hc : ∀ k ∈ rows p X U, ∀ r ∈ marks U k, ¬p ∣ C k r) :
    |((p:ℝ)-2)*pairs p X U (weigh (withDiv Y d W) (test p C)) -
       pairs p X U (weigh (withDiv Y d W) (mainTerm p C))| ≤
      ((M:ℝ)^2 * B) * total X U E := by
  rw [pairs_linear]
  have hp := (Nat.le_mul_of_pos_right p (NeZero.pos d)).trans hd
  refine pairs_bound h (by positivity) ?_
  intro k hk r hr
  refine (h.delta_row hk hd hpd (hc k hk r hr) hb hw).trans ?_
  rw [←mul_assoc, mul_right_comm (p:ℝ),sq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul
    (Nat.cast_le.mpr hp) (Nat.cast_le.mpr hd) (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hb.le)
    (h.budget_nn k)

lemma withDiv_nn (hw : ∀ s, 0 ≤ W s) (Y d u : ℕ) : 0 ≤ withDiv Y d W u := by
  unfold withDiv; split; exact hw _; exact le_rfl

lemma Rule.sandwich (h : Rule X U Y M E)
    (hd : p*d ≤ M) (hpd : p.Coprime d)
    (hb : 0 < B) (hw : ∀ s, |W s| ≤ B) (hw0 : ∀ s, 0 ≤ W s) :
    ((p:ℝ)-2)*wsum (sample p X U) (takeDiv p (withDiv Y d W)) ≤
      wsum (sample p X U) (withDiv Y d W) + ((M:ℝ)^2*B)*total X U E ∧
    ((p:ℝ)-3)*wsum (sample p X U) (withDiv Y d W) ≤
      ((p:ℝ)-2)^2 * wsum (sample p X U) (takeDiv p (withDiv Y d W)) +
        ((p:ℝ)-1)*(((M:ℝ)^2*B)*total X U E) := by
  have h1 := abs_le.mp (h.conditional hd hpd hb hw (C:=selfCoeff)
    (fun k hk _ _ ht => (rows_mem.mp hk).2.1 (dvd_mul_of_dvd_left ht _)))
  rw [weighted_test] at h1
  have ha (C : ℕ → ℕ → ℕ) := weighted_le (p:=p) (X:=X) (U:=U) (withDiv_nn hw0 Y d) C
  refine ⟨by linarith only [h1.2,ha selfCoeff],?_⟩
  have h2 := (abs_le.mp (h.conditional hd hpd hb hw (C:=switched)
    (fun k hk r hr => switched_absent hk hr))).2
  have he := weighted_switch (p:=p) (X:=X) (U:=U) (withDiv Y d W)
  have h4 := mul_le_mul_of_nonneg_left h1.1 (sub_nonneg.mpr (two_le (p:=p)))
  linarith only [h4,h2,ha switched,congrArg (fun z : ℝ => ((p:ℝ)-2)*z) he]
end JointSieve

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace JointSieve
open MarkRows ShiftedRow
variable {X Y Z T U V k q p r d D M : ℕ}

noncomputable def many (X U : ℕ) :=
  (cyclicInputs X).filter fun u => 2 ≤ (marks U u).card
noncomputable def dom (X U d : ℕ) := mass ((many X U).filter fun u => d ∣ gapPrime u)
noncomputable def charge (X U M : ℕ) (E : ℕ → ℝ) := (M:ℝ)^2 * total X U E

variable {E : ℕ → ℝ} [Fact p.Prime]
lemma Rule.charge_nn (h : Rule X U Y M E) : 0 ≤ charge X U M E :=
  mul_nonneg (sq_nonneg _) h.total_nn

lemma sample_many (p X U : ℕ) : sample p X U = (many X U).filter fun u => ¬p ∣ joint u := by
  simp only [sample,many,filter_filter,and_comm]

lemma many_sub (X U : ℕ) : many X U ⊆ cyclicInputs X := filter_subset ..
lemma many_mass (X U : ℕ) : mass (many X U) ≤ mass (Icc 1 X) :=
  mass_mono (fun _ hu => mem_Icc.mpr (cyclic_mem.mp (many_sub X U hu)).1)
lemma div_one (X U : ℕ) : dom X U 1 = mass (many X U) := by simp [dom]

lemma dom_pair (hpd : p.Coprime d) :
    dom X U (p*d) = wsum (sample p X U) (takeDiv p (withDiv Y d (fun _ => 1))) := by
  rw [dom,mass,sum_filter,wsum,sample_many,sum_filter]
  refine sum_congr rfl fun u hu => ?_
  have he : p*d ∣ gapPrime u ↔ p ∣ gapPrime u ∧ d ∣ gapPrime u :=
    ⟨fun h => ⟨(dvd_mul_right ..).trans h,(dvd_mul_left ..).trans h⟩,
      fun h => hpd.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  simp only [he,takeDiv,withDiv]
  by_cases h : p ∣ gapPrime u
  · have hh := (Fact.out : p.Prime).coprime_iff_not_dvd.mp
      ((gap_cop (cyclic_mem.mp (many_sub X U hu)).2).of_dvd_left h)
    simp only [h,hh,not_false_eq_true,if_true,true_and]
    split <;> simp
  simp [h]

lemma dom_le (p Y X U d : ℕ) :
    wsum (sample p X U) (withDiv Y d (fun _ => 1)) ≤ dom X U d := by
  rw [wsum,sample_many,sum_filter,dom,mass,sum_filter]
  apply sum_le_sum
  intro u _
  unfold withDiv
  split_ifs <;> first | exact le_rfl | simp | positivity

lemma Rule.dom_step (h : Rule X U Y M E) (hd : p*d ≤ M) (hpd : p.Coprime d)
    (hd0 : 0 < d) :
    ((p:ℝ)-2)*dom X U (p*d) ≤ dom X U d + charge X U M E := by
  have : NeZero d := ⟨hd0.ne'⟩
  rw [dom_pair (Y:=Y) hpd]
  have hh := (h.sandwich hd hpd (W:=fun _ => 1) (by norm_num : (0:ℝ)<1)
    (fun _ => by norm_num) (fun _ => by norm_num)).1
  rw [mul_one] at hh
  exact hh.trans (add_le_add (dom_le ..) le_rfl)

lemma Rule.dom_next (h : Rule X U Y M E) (hd : p*d ≤ M) (hpd : p.Coprime d)
    (hd0 : 0 < d) (hp : 5 ≤ p) {C : ℝ} (hc : dom X U d ≤ C + charge X U M E) :
    dom X U (p*d) ≤ C/((p:ℝ)-2) + charge X U M E := by
  have h5 : (5:ℝ) ≤ p := by exact_mod_cast hp
  have ht : (0:ℝ) < p-2 := by linarith
  apply le_of_mul_le_mul_left _ ht
  rw [mul_add,mul_div_cancel₀ _ ht.ne']
  linarith only [h.dom_step hd hpd hd0,hc,mul_le_mul_of_nonneg_right h5 h.charge_nn,h.charge_nn]
end JointSieve

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace JointSieve
open MarkRows ShiftedRow
variable {X Y Z T U V k q p r d D M : ℕ}

variable {E : ℕ → ℝ} {B : ℝ} {W : Finset ℕ → ℝ} [Fact p.Prime]
noncomputable def score (p X U : ℕ) (C : ℕ → ℕ → ℕ) (w : ℕ → ℝ) :=
  pairs p X U (fun k r q =>
    delta (C k r) k (q:ZMod p) ((carmichael k).gcd (q-1)) * w (k*q))

lemma score_sub (p X U : ℕ) (C : ℕ → ℕ → ℕ) (w v : ℕ → ℝ) :
    score p X U C (fun u => w u - v u) = score p X U C w - score p X U C v := by
  simp only [score,pairs,mul_sub,sub_div,sum_sub_distrib]

lemma score_le {w : ℕ → ℝ} (C : ℕ → ℕ → ℕ)
    (hw : ∀ u, |w u| ≤ if d ∣ gapPrime u then B else 0) (hb : 0 ≤ B) :
    |score p X U C w| ≤ p * B * dom X U d := by
  let g := fun u => if d ∣ gapPrime u then (p:ℝ)*B else 0
  have he := pairs_normalize (p:=p) (X:=X) (U:=U) (fun k _ q => g (k*q)) g
    (fun _ _ _ _ _ _ => rfl)
  refine le_trans (b:=∑ u ∈ sample p X U, g u / u) ?_ ?_
  · rw [←he]
    unfold score pairs
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum ?_)
    intro k hk
    rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) k)]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum ?_)
    intro r hr
    rw [abs_mul,abs_of_nonneg (wt_nonneg ..)]
    apply mul_le_mul_of_nonneg_left _ (wt_nonneg ..)
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum ?_)
    intro q hq
    rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) q),abs_mul]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    refine (mul_le_mul (delta_le ..) (hw (k*q)) (abs_nonneg _) (Nat.cast_nonneg _)).trans ?_
    by_cases hd : d ∣ gapPrime (k*q) <;> simp [g,hd]
  rw [sample_many,sum_filter,dom,mass,sum_filter,mul_sum]
  apply sum_le_sum
  intro u _
  unfold g
  split_ifs <;> simp only [mul_one_div,mul_zero,zero_div,le_refl] <;> positivity

lemma Rule.score_bound (h : Rule X U Y M E) (hd : p*d ≤ M)
    (hd0 : 0 < d) (hpd : p.Coprime d) (hb : 0 < B) (hw : ∀ s, |W s| ≤ B)
    {C : ℕ → ℕ → ℕ} (hc : ∀ k ∈ rows p X U, ∀ r ∈ marks U k, ¬p ∣ C k r) :
    |score p X U C (withDiv Y d W)| ≤ B * charge X U M E := by
  have : NeZero d := ⟨hd0.ne'⟩
  rw [score,←pairs_linear]
  refine (h.conditional hd hpd hb hw hc).trans_eq ?_
  unfold charge;ring
end JointSieve

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace JointSieve
open MarkRows ShiftedRow
variable {X Y Z T U V k q p r d D M : ℕ}

def Valid (p Y d : ℕ) (S : Finset ℕ) : Prop :=
  ∀ r ∈ S, r.Prime ∧ 5 ≤ r ∧ r ≤ Y ∧ p ≠ r ∧ ¬r ∣ d

noncomputable def omitSet (Y d : ℕ) (S : Finset ℕ) (W : Finset ℕ → ℝ) (u : ℕ) :=
  if ∀ r ∈ S, ¬r ∣ gapPrime u then withDiv Y d W u else 0

variable {S : Finset ℕ} {W : Finset ℕ → ℝ} {B : ℝ}
lemma omit_empty (Y d : ℕ) (W : Finset ℕ → ℝ) :
    omitSet Y d ∅ W = withDiv Y d W := by
  funext u; simp [omitSet]

lemma omit_insert (hr : r.Coprime d) (Y : ℕ) (S : Finset ℕ) (W : Finset ℕ → ℝ) :
    omitSet Y d (insert r S) W =
      fun u => omitSet Y d S W u - omitSet Y (r*d) S W u := by
  funext u
  have he : r*d ∣ gapPrime u ↔ r ∣ gapPrime u ∧ d ∣ gapPrime u :=
    ⟨fun h => ⟨(dvd_mul_right ..).trans h,(dvd_mul_left ..).trans h⟩,
      fun h => hr.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  simp only [omitSet,withDiv,forall_mem_insert,he]
  by_cases h : r ∣ gapPrime u <;> simp [h]

lemma omit_le (hw : ∀ s, |W s| ≤ B) (Y d : ℕ) (S : Finset ℕ) (u : ℕ) :
    |omitSet Y d S W u| ≤ if d ∣ gapPrime u then B else 0 := by
  have hb := (abs_nonneg _).trans (hw ∅)
  unfold omitSet withDiv; split_ifs <;> first | exact hw _ | simp [hb]

lemma Valid.sub (h : Valid p Y d (insert r S)) : Valid p Y d S :=
  fun _ ht => h _ (mem_insert_of_mem ht)

lemma Valid.next (h : Valid p Y d (insert r S)) (hr : r ∉ S) : Valid p Y (r*d) S := by
  intro q hq
  obtain ⟨ht,hl,hu,hp,hd⟩ := h.sub q hq
  refine ⟨ht,hl,hu,hp,fun he => hr ?_⟩
  rwa [←(Nat.prime_dvd_prime_iff_eq ht (h _ (mem_insert_self ..)).1).mp
    ((ht.dvd_mul.mp he).resolve_right hd)]

noncomputable def decay (S : Finset ℕ) := ∏ r ∈ S, (1+2/((r:ℝ)-2))
noncomputable def penalty (j : ℕ) (S : Finset ℕ) (e A : ℝ) :=
  (1+(S.card:ℝ))^j * e + A * decay S / 2^j

lemma penalty_zero (S : Finset ℕ) {A e : ℝ} (ha : 0 ≤ A) (hs : ∀ r ∈ S, 5 ≤ r) :
    A + e ≤ penalty 0 S e A := by
  have h : 1 ≤ decay S := Finset.one_le_prod (fun r hr => by
    have ht : (5:ℝ) ≤ r := by exact_mod_cast hs r hr
    exact le_add_of_nonneg_right (div_nonneg (by norm_num) (by linarith)))
  rw [penalty,pow_zero,one_mul,pow_zero,_root_.div_one,add_comm A]
  exact add_le_add le_rfl (le_mul_of_one_le_right ha h)

lemma penalty_step (hr : r ∉ S) (j : ℕ) {e : ℝ} (he : 0 ≤ e) (A : ℝ) :
    penalty (j+1) S e A + penalty j S e (A/((r:ℝ)-2)) ≤
      penalty (j+1) (insert r S) e A := by
  have h : (1+(S.card:ℝ))^j ≤ (1+(S.card:ℝ)+1)^j :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have h' := mul_le_mul_of_nonneg_right h (show 0 ≤ (1+(S.card:ℝ)+1)*e by positivity)
  simp only [penalty,decay,card_insert_of_notMem hr,prod_insert hr,Nat.cast_add,Nat.cast_one,
    ←add_assoc,pow_succ,div_eq_mul_inv,mul_inv_rev]
  linarith only [h']
end JointSieve

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace JointSieve
open MarkRows ShiftedRow
variable {X Y Z T U V k q p r d D M : ℕ}

variable {E : ℕ → ℝ} {B A : ℝ} {W : Finset ℕ → ℝ} [Fact p.Prime]
  {j : ℕ} {S : Finset ℕ}

lemma Rule.exclude (h : Rule X U Y M E)
    (hy : 1 ≤ Y) (hb : 0 < B) (hw : ∀ s, |W s| ≤ B)
    {C : ℕ → ℕ → ℕ} (hc : ∀ k ∈ rows p X U, ∀ r ∈ marks U k, ¬p ∣ C k r)
    (hd : p*d*Y^j ≤ M) (hd0 : 0 < d) (hpd : p.Coprime d)
    (ha : 0 ≤ A) (hh : dom X U d ≤ A + charge X U M E)
    (hs : Valid p Y d S) :
    |score p X U C (omitSet Y d S W)| ≤
      p * B * penalty j S (charge X U M E) A := by
  induction S using Finset.induction_on generalizing j d A with
  | empty =>
    rw [omit_empty]
    have hd' := (Nat.le_mul_of_pos_right _ (pow_pos hy j)).trans hd
    refine (h.score_bound hd' hd0 hpd hb hw hc).trans ?_
    have he : charge X U M E ≤ penalty j ∅ (charge X U M E) A := by
      simp [penalty,decay]
      positivity
    exact mul_le_mul (le_mul_of_one_le_left hb.le (Nat.one_le_cast.mpr (Fact.out : p.Prime).pos))
      he h.charge_nn (by positivity)

  | @insert r S hr ih =>
    cases j with
    | zero =>
      refine (score_le C (omit_le hw Y d (insert r S)) hb.le).trans ?_
      exact mul_le_mul_of_nonneg_left (hh.trans (penalty_zero _ ha (fun r hr => (hs r hr).2.1))) (by positivity)
    | succ j =>
      obtain ⟨hrp,hr5,hrY,hpr,hrd⟩ := hs r (mem_insert_self ..)
      have hrd' := hrp.coprime_iff_not_dvd.mpr hrd
      have hpr' := (Nat.coprime_primes (Fact.out : p.Prime) hrp).mpr hpr
      have h1 := ih hd hd0 hpd ha hh hs.sub
      have hd' : p*(r*d)*Y^j ≤ M := by
        calc
          _ = p*d*(Y^j*r) := by ring
          _ ≤ p*d*(Y^j*Y) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hrY)
          _ ≤ M := by rwa [←pow_succ]
      have hd'' : r*d ≤ M := le_trans (Nat.le_mul_of_pos_left _ (Fact.out : p.Prime).pos)
        ((Nat.le_mul_of_pos_right _ (pow_pos hy j)).trans hd')
      have h5 : (5:ℝ) ≤ r := by exact_mod_cast hr5
      have hr0 : (0:ℝ) < r-2 := by linarith
      let : Fact r.Prime := ⟨hrp⟩
      have h2 := ih hd' (Nat.mul_pos hrp.pos hd0) (hpr'.mul_right hpd)
        (div_nonneg ha hr0.le) (h.dom_next hd'' hrd' hd0 hr5 hh) (hs.next hr)
      rw [omit_insert hrd',score_sub]
      refine (abs_sub ..).trans ((add_le_add h1 h2).trans ?_)
      rw [←mul_add]
      exact mul_le_mul_of_nonneg_left (penalty_step hr j h.charge_nn _) (by positivity)
end JointSieve

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace JointSieve
open MarkRows ShiftedRow
variable {X Y Z T U V k q p r d D M : ℕ}

variable {j : ℕ} {S : Finset ℕ} {E : ℕ → ℝ} {A B : ℝ}
noncomputable def truncCost (X U Y M j : ℕ) (E : ℕ → ℝ) :=
  (1+(Y:ℝ))^j * charge X U M E +
    mass (Icc 1 X) * (Real.exp 6 * (Y:ℝ)^6) / 2^j

lemma Rule.truncCost_nn (h : Rule X U Y M E) (j : ℕ) :
    0 ≤ truncCost X U Y M j E := by
  have := h.charge_nn
  have := mass_nonneg (Icc 1 X)
  unfold truncCost; positivity

lemma Valid.subset (hs : Valid p Y d S) : S ⊆ Icc 1 Y :=
  fun r hr => mem_Icc.mpr ⟨(hs r hr).1.pos,(hs r hr).2.2.1⟩

lemma Valid.card (hs : Valid p Y d S) : S.card ≤ Y := by
  simpa using card_le_card hs.subset

lemma Valid.decay_bound (hs : Valid p Y d S) (hy : 0 < Y) :
    decay S ≤ Real.exp 6 * (Y:ℝ)^6 := by
  have hm := (mass_mono hs.subset).trans (mass_sides hy).2
  have he : decay S ≤ ∏ r ∈ S, Real.exp (6 * (1/(r:ℝ))) := by
    apply Finset.prod_le_prod
    · intro r hr
      have h5 : (5:ℝ) ≤ r := by exact_mod_cast (hs r hr).2.1
      have ht : (0:ℝ) < r-2 := by linarith
      positivity
    intro r hr
    have h5 : (5:ℝ) ≤ r := by exact_mod_cast (hs r hr).2.1
    have ht : (0:ℝ) < r-2 := by linarith
    have hp : (0:ℝ) < r := by linarith
    refine le_trans ?_ (Real.add_one_le_exp _)
    rw [add_comm,add_le_add_iff_right,mul_one_div,div_le_div_iff₀ ht hp]
    linarith
  rw [←Real.exp_sum,←mul_sum] at he
  refine he.trans ((Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ)≤6))).trans_eq ?_)
  rw [mul_add,mul_one,Real.exp_add,show (6:ℝ)*Real.log Y = Real.log ((Y:ℝ)^6) by
    rw [Real.log_pow];norm_num,Real.exp_log (by positivity)]

lemma Rule.exclude_all (h : Rule X U Y M E) [Fact p.Prime] (hy : p ≤ Y)
    (hm : Y^(j+1) ≤ M) (hb : 0 < B) {W : Finset ℕ → ℝ} (hw : ∀ s, |W s| ≤ B)
    {C : ℕ → ℕ → ℕ} (hc : ∀ k ∈ rows p X U, ∀ r ∈ marks U k, ¬p ∣ C k r)
    (hs : Valid p Y 1 S) :
    |score p X U C (omitSet Y 1 S W)| ≤ Y * B * truncCost X U Y M j E := by
  have hy0 := (Fact.out : p.Prime).pos.trans_le hy
  have hd : p*1*Y^j ≤ M := by
    rw [mul_one,mul_comm]
    exact (Nat.mul_le_mul_left _ hy).trans (by rwa [←pow_succ])
  refine (h.exclude hy0 hb hw hc hd one_pos (Nat.coprime_one_right _) (mass_nonneg (Icc 1 X))
    ((div_one X U).le.trans ((many_mass X U).trans (le_add_of_nonneg_right h.charge_nn)))
    hs).trans ?_
  have he : penalty j S (charge X U M E) (mass (Icc 1 X)) ≤ truncCost X U Y M j E :=
    add_le_add (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (add_le_add le_rfl (Nat.cast_le.mpr hs.card)) j) h.charge_nn)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hs.decay_bound hy0)
        (mass_nonneg _)) (by positivity))
  exact le_trans (mul_le_mul_of_nonneg_left he (by positivity))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hy) hb.le)
      (h.truncCost_nn j))
end JointSieve

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace JointSieve
open MarkRows ShiftedRow
variable {X Y Z T U V k q p r d D M : ℕ}

variable {E : ℕ → ℝ} [Fact p.Prime] {B : ℝ} {W : Finset ℕ → ℝ} {S : Finset ℕ} {j : ℕ}
noncomputable def sift (Y : ℕ) (S : Finset ℕ) (W : Finset ℕ → ℝ) (u : ℕ) :=
  if ∀ r ∈ S, ¬r ∣ gapPrime u then W (support Y u) else 0

lemma sift_nn (hw : ∀ s, 0 ≤ W s) (Y : ℕ) (S : Finset ℕ) (u : ℕ) : 0 ≤ sift Y S W u := by
  unfold sift; split; exact hw _;exact le_rfl

lemma sift_insert (Y p : ℕ) (S : Finset ℕ) (W : Finset ℕ → ℝ) (u : ℕ) :
    sift Y (insert p S) W u = sift Y S W u - takeDiv p (sift Y S W) u := by
  simp only [sift,takeDiv,forall_mem_insert]
  by_cases h : p ∣ gapPrime u <;> simp [h]

lemma Rule.sifted_score (h : Rule X U Y M E) (hy : p ≤ Y) (hm : Y^(j+1) ≤ M)
    (hb : 0 < B) (hw : ∀ s, |W s| ≤ B)
    {C : ℕ → ℕ → ℕ} (hc : ∀ k ∈ rows p X U, ∀ r ∈ marks U k, ¬p ∣ C k r)
    (hs : Valid p Y 1 S) :
    |((p:ℝ)-2) * pairs p X U (weigh (sift Y S W) (test p C)) -
      pairs p X U (weigh (sift Y S W) (mainTerm p C))| ≤
      Y * B * truncCost X U Y M j E := by
  have ht := h.exclude_all hy hm hb hw hc hs
  have he : omitSet Y 1 S W = sift Y S W := by
    funext u; simp [omitSet,withDiv,sift]
  rwa [he,score,←pairs_linear] at ht

lemma Rule.sifted (h : Rule X U Y M E) (h5 : 5 ≤ p) (hy : p ≤ Y) (hm : Y^(j+1) ≤ M)
    (hb : 0 < B) (hw : ∀ s, |W s| ≤ B) (hw0 : ∀ s, 0 ≤ W s) (hs : Valid p Y 1 S) :
    (p:ℝ)/(p-1) * wsum (sample p X U) (sift Y (insert p S) W) ≤
      twoFactor p * wsum (sample p X U) (sift Y S W) + Y * B * truncCost X U Y M j E := by
  have h1 := (abs_le.mp (h.sifted_score hy hm hb hw (C:=selfCoeff)
    (fun k hk _ _ ht => (rows_mem.mp hk).2.1 (dvd_mul_of_dvd_left ht _)) hs)).1
  rw [weighted_test] at h1
  have ha := weighted_le (p:=p) (X:=X) (U:=U) (sift_nn hw0 Y S) switched
  have h2 := (abs_le.mp (h.sifted_score hy hm hb hw (C:=switched)
    (fun k hk r hr => switched_absent hk hr) hs)).2
  have he := weighted_switch (p:=p) (X:=X) (U:=U) (sift Y S W)
  have h4 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr (two_le (p:=p)))
  have hsum : wsum (sample p X U) (sift Y (insert p S) W) =
      wsum (sample p X U) (sift Y S W) - wsum (sample p X U) (takeDiv p (sift Y S W)) := by
    simp only [wsum,sift_insert,sub_div,sum_sub_distrib]
  rw [hsum]
  apply correction h5 (mul_nonneg (by positivity) (h.truncCost_nn j))
  linarith only [h4,h2,ha,congrArg (fun z : ℝ => ((p:ℝ)-2)*z) he]
end JointSieve

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace JointSieve
open MarkRows ShiftedRow
variable {X Y Z T U V k q p r d D M : ℕ}
open OMA.TotientPrimePairs
variable {E : ℕ → ℝ} {S R : Finset ℕ} {j u : ℕ}

def targets (Y : ℕ) := (Nat.primesLE Y).filter (5 ≤ ·)
lemma targets_mem : p ∈ targets Y ↔ (p ≤ Y ∧ p.Prime) ∧ 5 ≤ p := by
  rw [targets,mem_filter,Nat.mem_primesLE]

noncomputable def factor (S R : Finset ℕ) (p : ℕ) :=
  if p ∈ S ∨ p ∈ R then (primeEulerFactor p)⁻¹ else if 5 ≤ p then twoFactor p else 1

noncomputable def product (Y : ℕ) (S R : Finset ℕ) :=
  ∏ p ∈ Nat.primesLE Y, factor S R p
noncomputable def other (Y p : ℕ) (S R : Finset ℕ) :=
  ∏ r ∈ (Nat.primesLE Y).erase p, factor S R r
noncomputable def stage (X U Y : ℕ) (S : Finset ℕ) :=
  wsum (many X U) (sift Y S (product Y S))

lemma factor_bounds (hp : p.Prime) (S R : Finset ℕ) :
    0 ≤ factor S R p ∧ factor S R p ≤ (primeEulerFactor p)⁻¹ := by
  obtain ⟨ha,hb⟩ := primeEulerFactor_bounds hp
  have ht := (one_le_inv₀ ha).mpr hb
  unfold factor
  split
  · exact ⟨zero_le_one.trans ht,le_rfl⟩
  split
  next h => exact ⟨(twoFactor_bounds h).1,(twoFactor_bounds h).2.trans ht⟩
  exact ⟨zero_le_one,ht⟩

lemma factor_val (hp : p.Prime) : (primeEulerFactor p)⁻¹ = (p:ℝ)/(p-1) := by
  have h0 := hp.pos
  rw [primeEulerFactor,show 1-(p:ℝ)⁻¹ = ((p:ℝ)-1)/p by field_simp,inv_div]

lemma product_nn (Y : ℕ) (S R : Finset ℕ) : 0 ≤ product Y S R :=
  prod_nonneg fun _ h => (factor_bounds (Nat.mem_primesLE.mp h).2 ..).1
lemma other_nn (Y p : ℕ) (S R : Finset ℕ) : 0 ≤ other Y p S R :=
  prod_nonneg fun _ h => (factor_bounds (Nat.mem_primesLE.mp (mem_erase.mp h).2).2 ..).1

lemma other_le (hy : 2 ≤ Y) (p : ℕ) (S R : Finset ℕ) :
    |other Y p S R| ≤ Real.exp 6 * (1+Real.log Y) := by
  rw [abs_of_nonneg (other_nn ..)]
  refine le_trans ?_ (ratio_smooth hy)
  refine le_trans (b:=smoothRatio ((Nat.primesLE Y).erase p))
    (Finset.prod_le_prod (fun _ h => (factor_bounds
      (Nat.mem_primesLE.mp (mem_erase.mp h).2).2 ..).1)
      (fun _ h => (factor_bounds (Nat.mem_primesLE.mp (mem_erase.mp h).2).2 ..).2)) ?_
  apply prod_le_prod_of_subset_of_one_le (erase_subset ..)
  · exact fun _ h => (inv_pos.mpr (primeEulerFactor_bounds
      (Nat.mem_primesLE.mp (mem_erase.mp h).2).2).1).le
  intro r hr _
  obtain ⟨ha,hb⟩ := primeEulerFactor_bounds (Nat.mem_primesLE.mp hr).2
  exact (one_le_inv₀ ha).mpr hb

lemma product_eq (hp : p ∈ Nat.primesLE Y) (S R : Finset ℕ) :
    product Y S R = factor S R p * other Y p S R :=
  (mul_prod_erase _ _ hp).symm

lemma product_next (hp : p ∈ Nat.primesLE Y) (S R : Finset ℕ) :
    product Y (insert p S) R = (p:ℝ)/(p-1) * other Y p S R := by
  rw [product_eq hp,factor,if_pos (Or.inl (mem_insert_self ..)),factor_val (Nat.mem_primesLE.mp hp).2]
  congr 1
  exact prod_congr rfl fun r hr => by simp [factor,(mem_erase.mp hr).1]
end JointSieve

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace JointSieve
open MarkRows ShiftedRow
variable {X Y Z T U V k q p r d D M : ℕ}
open OMA.TotientPrimePairs
variable {E : ℕ → ℝ} {S R : Finset ℕ} {j u : ℕ}

lemma stage_diff (hp : p ∈ targets Y) (hs : p ∉ S) (X U : ℕ) :
    stage X U Y (insert p S) - stage X U Y S =
      (p:ℝ)/(p-1) * wsum (sample p X U) (sift Y (insert p S) (other Y p S)) -
      twoFactor p * wsum (sample p X U) (sift Y S (other Y p S)) := by
  obtain ⟨hp,h5⟩ := mem_filter.mp hp
  have ht := (Nat.mem_primesLE.mp hp).2
  rw [stage,stage,wsum,wsum,←sum_sub_distrib,wsum,wsum,mul_sum,mul_sum,←sum_sub_distrib,
    sample_many,sum_filter]
  apply sum_congr rfl
  intro u hu
  simp only [sift,forall_mem_insert,product_next hp,product_eq hp S,factor,support,
    mem_filter,hp,true_and,hs,false_or,h5,if_true,factor_val ht]
  by_cases hd : p ∣ joint u
  · have he : ¬p ∣ gapPrime u := fun h => ht.coprime_iff_not_dvd.mp
      ((gap_cop (cyclic_mem.mp (many_sub X U hu)).2).of_dvd_left h) hd
    simp [hd,he]
  simp only [hd,not_false_eq_true,if_true,if_false]
  split_ifs <;> ring

noncomputable def stepCost (X U Y M j : ℕ) (E : ℕ → ℝ) :=
  Y * (Real.exp 6 * (1+Real.log Y)) * truncCost X U Y M j E

lemma Rule.step (h : Rule X U Y M E) (hm : Y^(j+1) ≤ M)
    (hp : p ∈ targets Y) (hs : p ∉ S) (ht : S ⊆ targets Y) :
    stage X U Y (insert p S) ≤ stage X U Y S + stepCost X U Y M j E := by
  rw [←sub_le_iff_le_add',stage_diff hp hs]
  obtain ⟨⟨hy,hp⟩,h5⟩ := targets_mem.mp hp
  let : Fact p.Prime := ⟨hp⟩
  have he := log_nat_nonneg Y
  have hv : Valid p Y 1 S := by
    intro r hr
    obtain ⟨⟨ha,hb⟩,hc⟩ := targets_mem.mp (ht hr)
    exact ⟨hb,hc,ha,fun h => hs (h.symm ▸ hr),hb.not_dvd_one⟩
  exact sub_le_iff_le_add'.mpr (h.sifted h5 hy hm (by positivity)
    (other_le (hp.two_le.trans hy) p S) (other_nn Y p S) hv)

lemma Rule.stages (h : Rule X U Y M E) (hm : Y^(j+1) ≤ M) (ht : S ⊆ targets Y) :
    stage X U Y S ≤ stage X U Y ∅ + S.card * stepCost X U Y M j E := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have hh : S ⊆ targets Y := (subset_insert ..).trans ht
    rw [card_insert_of_notMem hp,Nat.cast_add,Nat.cast_one]
    linarith only [ih hh,h.step hm (ht (mem_insert_self ..)) hp hh]

lemma Rule.stage_final (h : Rule X U Y M E) (hm : Y^(j+1) ≤ M) :
    stage X U Y (targets Y) ≤ stage X U Y ∅ + Y * stepCost X U Y M j E := by
  refine (h.stages hm (Subset.refl _)).trans (add_le_add le_rfl ?_)
  have ht : targets Y ⊆ Icc 1 Y := fun r hr =>
    mem_Icc.mpr ⟨(targets_mem.mp hr).1.2.pos,(targets_mem.mp hr).1.1⟩
  have he := log_nat_nonneg Y
  have hh := h.truncCost_nn j
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by simpa using card_le_card ht))
    (by unfold stepCost;positivity)
end JointSieve

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace JointSieve
open MarkRows ShiftedRow
variable {X Y Z T U V k q p r d D M : ℕ}
open OMA.TotientPrimePairs
variable {E : ℕ → ℝ} {S R : Finset ℕ} {j u : ℕ}

def absentSmall (Y k : ℕ) :=
  (Nat.primesLE Y).filter fun p => 5 ≤ p ∧ ¬p ∣ joint k

lemma product_start (Y k : ℕ) :
    product Y ∅ (support Y k) = smoothRatio (support Y k) * ∏ p ∈ absentSmall Y k, twoFactor p := by
  rw [smoothRatio,support,prod_filter,absentSmall,prod_filter,←prod_mul_distrib]
  apply prod_congr rfl
  intro p hp
  simp only [factor,mem_filter,hp,true_and,notMem_empty,false_or]
  by_cases ht : p ∣ joint k <;> simp [ht]

lemma support_le (Y k : ℕ) (hk : 0 < k) : smoothRatio (support Y k) ≤ ratio (joint k) := by
  have hs : support Y k ⊆ (joint k).primeFactors := by
    intro p hp
    obtain ⟨hh,hd⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(Nat.mem_primesLE.mp hh).2,hd,(Nat.mul_pos hk (lam_pos hk)).ne'⟩
  apply prod_le_prod_of_subset_of_one_le hs
  · exact fun _ h => (inv_pos.mpr (primeEulerFactor_bounds (Nat.prime_of_mem_primeFactors (hs h))).1).le
  intro r hr _
  obtain ⟨ha,hb⟩ := primeEulerFactor_bounds (Nat.prime_of_mem_primeFactors hr)
  exact (one_le_inv₀ ha).mpr hb

lemma small_tail (hy : 0 < Y) (k : ℕ) :
    1 - ∏ p ∈ twoPrimes k \ absentSmall Y k, twoFactor p ≤ 4/(Y:ℝ) := by
  let S := twoPrimes k \ absentSmall Y k
  have hs : S ⊆ abovePrimes k Y := by
    intro p hp
    obtain ⟨ht,hu⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hw,h5,hd⟩ := mem_filter.mp ht
    obtain ⟨hl,hp⟩ := Nat.mem_primesLE.mp hw
    exact abovePrimes_spec.mpr ⟨hl,hp,lt_of_not_ge fun h =>
      hu (mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨h,hp⟩,h5,hd⟩)⟩
  refine (twoProd_gap (S:=S) (fun _ hp => (mem_filter.mp (Finset.mem_sdiff.mp hp).1).2.1)).trans ?_
  have he := mul_le_mul_of_nonneg_left (abovePrimes_sum k hy) (by norm_num : (0:ℝ)≤4)
  rw [mul_sum,mul_one_div] at he
  refine le_trans ((sum_le_sum_of_subset_of_nonneg hs (fun p _ _ => by positivity)).trans ?_) he
  apply sum_le_sum
  intro p hp
  have h1 := (abovePrimes_spec.mp hp).2.1
  have h2 : 0 < p-1 := Nat.sub_pos_of_lt h1.one_lt
  have h3 := h1.pos
  rw [mul_one_div,sq]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le ..)) (by positivity))

lemma small_compare (hy : 0 < Y) (k : ℕ) :
    ∏ p ∈ absentSmall Y k, twoFactor p ≤ (∏ p ∈ twoPrimes k, twoFactor p) + 4/(Y:ℝ) := by
  let S := twoPrimes k ∩ absentSmall Y k
  let T := twoPrimes k \ absentSmall Y k
  have hs : ∀ p ∈ S, 5 ≤ p := fun p hp => (mem_filter.mp (mem_inter.mp hp).1).2.1
  have ht : 0 ≤ ∏ p ∈ S, twoFactor p :=
    prod_nonneg fun p hp => (twoFactor_bounds (hs p hp)).1
  have hu := prod_le_one (f:=twoFactor) (s:=S) (fun p hp => (twoFactor_bounds (hs p hp)).1)
    (fun p hp => (twoFactor_bounds (hs p hp)).2)
  refine (prod_keep (inter_subset_right (s₁:=twoPrimes k)) (fun p hp => (mem_filter.mp hp).2.1)).trans ?_
  have he : (∏ p ∈ S, twoFactor p) * (∏ p ∈ T, twoFactor p) = ∏ p ∈ twoPrimes k, twoFactor p :=
    prod_inter_mul_prod_sdiff ..
  have hv : 1 - ∏ p ∈ T, twoFactor p ≤ 4/(Y:ℝ) := small_tail hy k
  rw [←he]
  change (∏ p ∈ S, twoFactor p) ≤ _
  linarith only [mul_le_mul_of_nonneg_left hv ht,mul_le_mul_of_nonneg_right hu
    (show (0:ℝ)≤4/(Y:ℝ) by positivity)]
end JointSieve

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace JointSieve
open MarkRows ShiftedRow
variable {X Y Z T U V k q p r d D M : ℕ}
open OMA.TotientPrimePairs
variable {E : ℕ → ℝ} {S R : Finset ℕ} {j u : ℕ}

lemma start_le (hy : 0 < Y) (hk : 0 < k) :
    product Y ∅ (support Y k) / k ≤ twoWeight k + 4/(Y:ℝ) * localWeight k := by
  rw [product_start]
  have hh : 0 ≤ ∏ p ∈ absentSmall Y k, twoFactor p :=
    prod_nonneg fun _ h => (twoFactor_bounds (mem_filter.mp h).2.1).1
  refine (div_le_div_of_nonneg_right (mul_le_mul (support_le Y k hk) (small_compare hy k) hh
    (ratio_pos _).le) (Nat.cast_nonneg (α:=ℝ) k)).trans_eq ?_
  rw [twoWeight,localWeight]
  ring

lemma stage_start (X U : ℕ) (hy : 0 < Y) :
    stage X U Y ∅ ≤ twoTotal X + 4/(Y:ℝ) * fullSum X := by
  simp only [stage,wsum,sift,notMem_empty,IsEmpty.forall_iff,implies_true,ite_true]
  rw [twoTotal,fullSum,mul_sum,←sum_add_distrib]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (many_sub X U)
    (fun k _ _ => add_nonneg (twoWeight_nn k) (mul_nonneg (by positivity) (localWeight_nn k))))
  exact sum_le_sum fun k hk => start_le hy (cyclic_mem.mp (many_sub X U hk)).1.1

noncomputable def survivors (X Y : ℕ) :=
  (cyclicInputs X).filter fun k => ∀ r ∈ Nat.primesLE Y, ¬ r ∣ gapPrime k
noncomputable def normMass (X Y : ℕ) :=
  smoothRatio (Nat.primesLE Y) * mass (survivors X Y)

lemma smooth_nn (Y : ℕ) : 0 ≤ smoothRatio (Nat.primesLE Y) :=
  prod_nonneg fun _ h => inv_nonneg.mpr (primeEulerFactor_bounds (Nat.mem_primesLE.mp h).2).1.le

lemma stage_good {R : ℕ} (hsmall : Nat.primesLE 4 ⊆ smallMods R)
    (hk : FullMod R k) (hs : k ∈ survivors X Y) :
    sift Y (targets Y) (product Y (targets Y)) k = smoothRatio (Nat.primesLE Y) := by
  have ht : ∀ r ∈ targets Y, ¬r ∣ gapPrime k := fun r hr =>
    (mem_filter.mp hs).2 r (mem_filter.mp hr).1
  rw [sift,if_pos ht,product,smoothRatio]
  apply prod_congr rfl
  intro p hp
  have he : p ∈ targets Y ∨ p ∈ support Y k := by
    rcases le_or_gt 5 p with he|he
    · exact Or.inl (mem_filter.mpr ⟨hp,he⟩)
    have hh := hk.2 (hsmall (Nat.mem_primesLE.mpr ⟨by omega,(Nat.mem_primesLE.mp hp).2⟩))
    exact Or.inr (mem_filter.mpr ⟨hp,dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hh) _⟩)
  exact if_pos he
end JointSieve

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace JointSieve
open MarkRows ShiftedRow
variable {X Y Z T U V k q p r d D M : ℕ}
open OMA.TotientPrimePairs
variable {E : ℕ → ℝ} {S R : Finset ℕ} {j u : ℕ}

lemma many_ge (hu : 2 ≤ U) (hk : k ∈ many X U) : 3 ≤ k := by
  obtain ⟨hk,hb⟩ := mem_filter.mp hk
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < (marks U k).card by omega)
  have ht := (cyclic_mem.mp hk).1.1
  obtain ⟨⟨_,hd⟩,hl⟩ := (marks_mem ht).mp hr
  exact (hu.trans_lt hl).trans_le (Nat.le_of_dvd ht hd)

lemma stage_end {R : ℕ} (hr : 1 ≤ R) (hu : 2 ≤ U)
    (hsmall : Nat.primesLE 4 ⊆ smallMods R) (X Y : ℕ) :
    normMass X Y ≤ stage X U Y (targets Y) + smoothRatio (Nat.primesLE Y) *
      (mass (MarkRows.few X U) + mass (fragileCof R X)) := by
  let G := (many X U).filter fun k => FullMod R k ∧ k ∈ survivors X Y
  have hs : survivors X Y ⊆ G ∪ (MarkRows.few X U ∪ fragileCof R X) := by
    intro k hk
    have h0 := (mem_filter.mp hk).1
    rcases lt_or_ge (marks U k).card 2 with hl|hl
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨h0,hl⟩))
    have ht : k ∈ many X U := mem_filter.mpr ⟨h0,hl⟩
    obtain ⟨⟨_,hx⟩,hc⟩ := cyclic_mem.mp h0
    rcases full_or_fragile hr (mem_Icc.mpr ⟨many_ge hu ht,hx⟩) hc with hh|hh
    · exact mem_union_left _ (mem_filter.mpr ⟨ht,hh,hk⟩)
    exact mem_union_right _ (mem_union_right _ hh)
  have hb := (mass_mono hs).trans ((mass_union_le ..).trans
    (add_le_add le_rfl (mass_union_le ..)))
  refine (mul_le_mul_of_nonneg_left hb (smooth_nn _)).trans ?_
  rw [mul_add]
  apply add_le_add _ le_rfl
  rw [mass,mul_sum,stage,wsum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show G ⊆ many X U from filter_subset ..)
    (fun k _ _ => div_nonneg (sift_nn (product_nn Y (targets Y)) _ _ _) (Nat.cast_nonneg _)))
  apply sum_le_sum
  intro k hk
  obtain ⟨_,hf,hs⟩ := mem_filter.mp hk
  rw [stage_good hsmall hf hs,mul_one_div]

lemma small_four : ∀ᶠ R : ℕ in atTop, Nat.primesLE 4 ⊆ smallMods R := by
  filter_upwards [fixed_smallMod Nat.prime_two,fixed_smallMod Nat.prime_three] with R h2 h3 p hp
  have he : p = 2 ∨ p = 3 := by
    have : Nat.primesLE 4 = {2,3} := by decide
    simpa [this] using hp
  rcases he with rfl|rfl <;> assumption

lemma Rule.overall (h : Rule X U Y M E) (hy : 2 ≤ Y) (hm : Y^(j+1) ≤ M)
    {R : ℕ} (hr : 1 ≤ R) (hsmall : Nat.primesLE 4 ⊆ smallMods R) :
    normMass X Y ≤ twoTotal X + 4/(Y:ℝ) * fullSum X + Y * stepCost X U Y M j E +
      Real.exp 6 * (1+Real.log Y) * (mass (MarkRows.few X U) + mass (fragileCof R X)) := by
  refine (stage_end hr (hy.trans (h.ym.trans h.mu)) hsmall X Y).trans ?_
  exact add_le_add ((h.stage_final hm).trans (add_le_add (stage_start X U (by omega)) le_rfl))
    (mul_le_mul_of_nonneg_right (ratio_smooth hy) (add_nonneg (mass_nonneg _) (mass_nonneg _)))
end JointSieve

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace JointSieve
open MarkRows ShiftedRow
variable {X Y Z T U V k q p r d D M : ℕ}
variable {n N : ℕ}

def idx (n : ℕ) := 2^n
def boundY (N : ℕ) := N^8
def level (n : ℕ) := (idx n)^(1000*n)
def depth (n : ℕ) := 100*n
def topMod (n : ℕ) := (level n)^10
noncomputable def tilt (n : ℕ) := 1/(8 * Real.log (topMod n))
lemma idx_top : Tendsto idx atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))
lemma idx_pos (n : ℕ) : 0 < idx n := by unfold idx; positivity
lemma idx_two (hn : 1 ≤ n) : 2 ≤ idx n := by
  exact Nat.le_self_pow (by omega) _
lemma real_idx_two (hn : 1 ≤ n) : (2:ℝ) ≤ idx n := by exact_mod_cast idx_two hn
lemma boundY_ge (N : ℕ) : N ≤ boundY N := Nat.le_self_pow (by decide) _
lemma level_low (hn : 1 ≤ n) : (idx n)^100 ≤ level n :=
  Nat.pow_le_pow_right (idx_pos n) (by omega)
lemma level_idx (hn : 1 ≤ n) : idx n ≤ level n :=
  (Nat.le_self_pow (by decide : 100 ≠ 0) _).trans (level_low hn)
lemma level_two (hn : 1 ≤ n) : 2 ≤ level n := (idx_two hn).trans (level_idx hn)
lemma level_top (n : ℕ) : level n ≤ topMod n := Nat.le_self_pow (by decide) _
lemma top_two (hn : 1 ≤ n) : 2 ≤ topMod n := (level_two hn).trans (level_top n)
lemma level_size (hn : 1 ≤ n) : boundY (idx n)^(depth n+1) ≤ level n := by
  rw [boundY,←pow_mul]
  exact Nat.pow_le_pow_right (idx_pos n) (by unfold depth;omega)
lemma level_y (hn : 1 ≤ n) : boundY (idx n) ≤ level n :=
  (Nat.le_self_pow (Nat.succ_ne_zero _) _).trans (level_size hn)

lemma level_power (hn : 1 ≤ n) :
    (1+(boundY (idx n):ℝ))^(depth n) ≤ level n := by
  have h2 := real_idx_two hn
  have h1 : (1:ℝ) ≤ idx n := by linarith
  rw [boundY,Nat.cast_pow,level,Nat.cast_pow]
  refine le_trans (b:=((idx n:ℝ)^9)^(depth n)) (pow_le_pow_left₀ (by positivity) ?_ _) ?_
  · rw [show (9:ℕ) = 8+1 by rfl,pow_succ _ 8]
    linarith only [one_le_pow₀ h1 (n:=8),mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ (idx n:ℝ)^8 by positivity)]
  rw [←pow_mul]
  exact pow_le_pow_right₀ h1 (by unfold depth; omega)

lemma depth_eq (n : ℕ) : (2:ℝ)^(depth n) = (idx n : ℝ)^100 := by
  rw [idx,Nat.cast_pow,Nat.cast_ofNat,←pow_mul,mul_comm,depth]

end JointSieve

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace JointSieve
open MarkRows ShiftedRow
variable {X Y Z T U V k q p r d D M : ℕ}
variable {n N : ℕ}

lemma idx_dominates {C : ℝ} (hc : 0 < C) (a : ℕ) :
    ∀ᶠ n : ℕ in atTop, C * (n:ℝ)^a ≤ idx n := by
  filter_upwards [(isLittleO_pow_const_const_pow_of_one_lt (R:=ℝ) a (by norm_num : (1:ℝ)<2)).bound
    (by positivity : (0:ℝ)<1/C)] with n hn
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity),abs_of_nonneg (by positivity),
    one_div,inv_mul_eq_div,le_div_iff₀ hc] at hn
  rw [idx,Nat.cast_pow,Nat.cast_ofNat,mul_comm]
  exact hn

lemma top_log (n : ℕ) : Real.log (topMod n) = 10000 * (n:ℝ)^2 * Real.log 2 := by
  simp only [topMod,level,idx,Nat.cast_pow,Real.log_pow,Nat.cast_mul]
  push_cast
  ring

lemma top_log_half (hn : 1 ≤ n) : 1/2 ≤ Real.log (topMod n) := by
  refine le_trans ?_ (Real.log_le_log (by norm_num : (0:ℝ)<2) (by exact_mod_cast top_two hn))
  linarith [Real.log_two_gt_d9]

lemma tilt_spec (hn : 1 ≤ n) :
    0 ≤ tilt n ∧ tilt n * Real.log (topMod n) = 1/8 := by
  have hp : 0 < Real.log (topMod n) := by linarith [top_log_half hn]
  unfold tilt
  exact ⟨by positivity,by field_simp⟩

end JointSieve

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace JointSieve
open MarkRows ShiftedRow
variable {X Y Z T U V k q p r d D M : ℕ}
variable {n N : ℕ}

lemma budget_calc {L A B E T U : ℝ} (hl : 5 ≤ L) (ha : 0 ≤ A) (ha' : A ≤ L)
    (hb : B ≤ L) (he : 0 ≤ E) (he' : E ≤ 1/L^10) (ht : L^10 ≤ T) (hu : T ≤ U) :
    4*(1+2*A)*A*(1/L^10) + (2*(A*B*E) + 2*(1/T^4)*T^2) +
      (1+2*A)*(1/U) ≤ 1/L^6 := by
  have hl0 : 0 < L := by linarith
  have ht0 : 0 < T := lt_of_lt_of_le (by positivity) ht
  have hu0 := ht0.trans_le hu
  have hx : 4*(1+2*A)*A*(1/L^10) ≤ 4*(1+2*L)*L*(1/L^10) := by gcongr
  have hy : A*B*E ≤ L*L*(1/L^10) := by
    exact mul_le_mul ((mul_le_mul_of_nonneg_left hb ha).trans
      (mul_le_mul_of_nonneg_right ha' hl0.le)) he' he (by positivity)
  have hz : (1/T^4)*T^2 ≤ 1/L^10 := by
    have hh : 1 ≤ T := (one_le_pow₀ (by linarith : 1 ≤ L)).trans ht
    rw [show (1/T^4)*T^2 = 1/T^2 by field_simp]
    exact one_div_le_one_div_of_le (by positivity) (ht.trans (by nlinarith))
  have hv : (1+2*A)*(1/U) ≤ (1+2*L)*(1/L^10) := by
    exact mul_le_mul (by linarith) (one_div_le_one_div_of_le (by positivity) (ht.trans hu))
      (by positivity) (by positivity)
  have hh : 4*(1+2*L)*L*(1/L^10) + (2*(L*L*(1/L^10)) + 2*(1/L^10)) +
      (1+2*L)*(1/L^10) ≤ 1/L^6 := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_right (show 25 ≤ L^2 by nlinarith) (sq_nonneg L),
      show 6*L + 3 ≤ 15*L^2 by nlinarith]
  linarith only [hx,hy,hz,hv,hh]
end JointSieve

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace JointSieve
open MarkRows ShiftedRow
variable {X Y Z T U V k q p r d D M : ℕ}
variable {n N : ℕ}

lemma factor_cap : ∀ᶠ n : ℕ in atTop,
    Real.exp 6 * (1 + Real.log (boundY (idx n))) ≤ idx n := by
  filter_upwards [idx_dominates (by positivity : (0:ℝ)<9*Real.exp 6) 1,eventually_ge_atTop 1]
    with n ht hn
  have h1 : (1:ℝ) ≤ n := Nat.one_le_cast.mpr hn
  rw [boundY,Nat.cast_pow,Real.log_pow,idx,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  rw [idx,Nat.cast_pow,Nat.cast_ofNat,pow_one] at ht
  norm_num only [Nat.cast_ofNat]
  have hh : 1 + 8*((n:ℝ)*Real.log 2) ≤ 9*n := by nlinarith [Real.log_two_lt_d9]
  linarith only [ht,mul_le_mul_of_nonneg_left hh (Real.exp_pos 6).le]

lemma trunc_calc {x L H C : ℝ} (hx : 2 ≤ x) (hl : x^100 ≤ L) (he : Real.exp 6 ≤ x)
    (hh : 0 ≤ H) (hc : C ≤ H * (1/L^6)) (hc0 : 0 ≤ C)
    {b : ℝ} (hb : b ≤ L) :
    b * (L^2 * C) + H * (Real.exp 6 * (x^8)^6) / x^100 ≤ H / x^40 := by
  have hx0 : 0 < x := by linarith
  have hl0 : 0 < L := lt_of_lt_of_le (by positivity) hl
  have h1 : b * (L^2*C) ≤ H / x^41 := by
    refine le_trans (mul_le_mul_of_nonneg_right hb (mul_nonneg (sq_nonneg _) hc0)) ?_
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc (by positivity))
      hl0.le) ?_
    rw [show L*(L^2*(H*(1/L^6))) = H/L^3 by field_simp]
    have hx1 : 1 ≤ x := by linarith
    exact div_le_div_of_nonneg_left hh (by positivity)
      (((pow_le_pow_right₀ hx1 (by decide : 41 ≤ 100)).trans hl).trans
        (le_self_pow₀ ((one_le_pow₀ hx1).trans hl) (by decide)))
  have h2 : H * (Real.exp 6 * (x^8)^6) / x^100 ≤ H/x^41 := by
    refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right he (by positivity)) hh) (by positivity)) ?_
    rw [show H*(x*(x^8)^6)/x^100 = H/x^51 by field_simp]
    exact div_le_div_of_nonneg_left hh (by positivity) (pow_le_pow_right₀ (by linarith) (by decide))
  refine (add_le_add h1 h2).trans ?_
  rw [←add_div,pow_succ x 40,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hx (mul_nonneg hh (pow_nonneg hx0.le 40))]

end JointSieve

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace JointSieve
open MarkRows ShiftedRow
variable {X Y Z T U V k q p r d D M : ℕ}
variable {n N : ℕ}

lemma step_calc {x B H G : ℝ} (hx : 1 ≤ x) (hb : B ≤ x)
    (hg0 : 0 ≤ G) (hg : G ≤ H/x^40) :
    x^8 * (x^8 * B * G) ≤ H/x^23 := by
  have hx0 : 0 < x := by linarith
  refine le_trans (b:=x^8 * (x^8 * x * (H/x^40))) ?_ ?_
  · exact mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hb (by positivity))
      hg hg0 (by positivity)) (by positivity)
  field_simp <;> exact le_rfl

lemma harmonic_cap : ∀ᶠ N : ℕ in atTop, mass (Icc 1 (apMax N)) ≤ 2*Real.log (apMax N) := by
  filter_upwards [squareNat_top.eventually (log_size_top.eventually (eventually_ge_atTop 1))]
    with N h
  exact (mass_sides (show 0 < apMax N from lt_of_lt_of_le (by decide) (sizeR_two _))).2.trans
    (by change (1:ℝ) ≤ Real.log (apMax N) at h;linarith)

lemma fragile_at : ∀ᶠ N : ℕ in atTop,
    mass (fragileCof (N^2) (apMax N)) ≤ Real.log (apMax N) / (N:ℝ)^19 := by
  filter_upwards [squareNat_top.eventually fragile_mass,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (Real.exp 5)),
    eventually_ge_atTop 1] with N h he hn
  have hh := h (apMax N) le_rfl
  rw [Nat.cast_pow,←pow_mul] at hh
  refine hh.trans ?_
  change Real.exp 5 / (N:ℝ)^20 * Real.log (apMax N) ≤ _
  have he' : Real.exp 5 ≤ N := he
  field_simp
  linarith only [mul_le_mul_of_nonneg_right he' (log_nat_nonneg (apMax N))]

lemma combine_calc {x B L H F S A K : ℝ} (hx : 1 ≤ x) (hb : B ≤ x) (hl : 0 ≤ L)
    (hh : H ≤ 2*L) (hf : F ≤ 6*L) (hs : S ≤ H/x^23)
    (ha : A ≤ H/x^19) (hk : K ≤ L/x^19) (hn : 0 ≤ A+K) :
    4/x^8 * F + S + B*(A+K) ≤ 30*L/x^8 := by
  have hx0 : 0 < x := by linarith
  have h1 : S ≤ 2*L/x^8 := hs.trans ((div_le_div_of_nonneg_right hh (by positivity)).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ hx (by decide))))
  have h2 : B*(A+K) ≤ 3*L/x^8 := by
    refine le_trans (mul_le_mul hb (add_le_add (ha.trans
      (div_le_div_of_nonneg_right hh (by positivity))) hk) hn hx0.le) ?_
    rw [show x*(2*L/x^19 + L/x^19) = 3*L/x^18 by field_simp; ring]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ hx (by decide))
  refine le_trans (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ 4/x^8)) h1) h2) ?_
  field_simp;linarith
end JointSieve

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace JointSieve
open MarkRows ShiftedRow
variable {X Y Z T U V k q p r d D M : ℕ}
variable {n N : ℕ}

lemma price_tail : ∀ᶠ N : ℕ in atTop, 64*scalePrice (N^2) *
    (30 * Real.log (apMax N) / (N:ℝ)^8) ≤ Real.log (apMax N) := by
  filter_upwards [squareNat_top.eventually (scalePrice_quad 16 (by decide)),
    eventually_ge_atTop 1] with N hh hn
  have h1 : (1:ℝ) ≤ N := Nat.one_le_cast.mpr hn
  have h2 := one_le_pow₀ h1 (n:=2)
  have h3 := pow_le_pow_right₀ h1 (by decide : 4 ≤ 8)
  have h4 := pow_le_pow_left₀ (show 0 ≤ (N:ℝ)^2+1 by positivity)
    (show (N:ℝ)^2+1 ≤ 2*(N:ℝ)^2 by linarith) 2
  push_cast at hh
  have h5 : 64*scalePrice (N^2)*30 ≤ (N:ℝ)^8 := by linarith only [hh,h4,h3,pow_nonneg (Nat.cast_nonneg (α:=ℝ) N) 4]
  rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h5 (log_nat_nonneg (apMax N))]

end JointSieve

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace JointSieve
open MarkRows ShiftedRow
variable {X Y Z T U V k q p r d D M : ℕ}
variable {n N : ℕ}

def slow (n : ℕ) := n^5

lemma slow_top : Tendsto slow atTop atTop :=
  tendsto_atTop_mono (f:=id) (fun n => Nat.le_self_pow (by decide) n) tendsto_id

lemma slow_upper : ∀ᶠ n : ℕ in atTop, slow n ≤ idx n := by
  filter_upwards [idx_dominates (by norm_num : (0:ℝ)<1) 5] with n h
  rw [one_mul] at h
  unfold slow;exact_mod_cast h

lemma slow_next (hn : 10 ≤ n) : slow (n+1) ≤ 2*slow n := by
  have hh := Nat.pow_le_pow_left (show 10*(n+1) ≤ 11*n by omega) 5
  rw [mul_pow,mul_pow] at hh
  unfold slow
  omega

lemma uniform_slow : ∃ᶠ n : ℕ in atTop, UniformMod (2^(slow n)) := by
  refine uniformMod_often ((tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))).comp slow_top) ?_
  filter_upwards [eventually_ge_atTop 10] with n hn
  change 2^(slow n) < 2^(slow (n+1)) ∧ 2^(slow (n+1)) ≤ (2^(slow n))^2
  rw [←pow_mul,mul_comm (slow n)]
  exact ⟨Nat.pow_lt_pow_right (by decide) (Nat.pow_lt_pow_left (Nat.lt_succ_self n) (by decide)),
    Nat.pow_le_pow_right (by decide) (slow_next hn)⟩

lemma slow_padding : ∀ᶠ n : ℕ in atTop, 4^(boundY (idx n)) ≤ apMax (slow n) := by
  filter_upwards [eventually_ge_atTop 4] with n h
  refine le_trans (b:=levelR ((slow n)^2)) ?_ (Nat.le_self_pow (by unfold exponentR;omega) _)
  rw [levelR,show (4:ℕ)=2^2 by decide,←pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  rw [idx,boundY,←pow_mul,mul_comm,←pow_succ]
  apply Nat.pow_le_pow_right (by decide)
  have ht : n^2 ≤ (slow n)^2 := Nat.pow_le_pow_left (Nat.le_self_pow (by decide) _) _
  nlinarith

lemma slow_log_large : ∀ᶠ n : ℕ in atTop,
    1000*(Real.log (topMod n))^2 ≤ Real.log (↑(2^(slow n):ℕ):ℝ) := by
  filter_upwards [eventually_ge_atTop 200000000000] with n h
  have h1 : (200000000000:ℝ) ≤ n := by exact_mod_cast h
  rw [top_log,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,slow,Nat.cast_pow]
  have hl : (Real.log 2)^2 ≤ 1 := by nlinarith [Real.log_two_gt_d9,Real.log_two_lt_d9]
  have hh : 1/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  linarith only [mul_le_mul_of_nonneg_right h1 (pow_nonneg (Nat.cast_nonneg (α:=ℝ) n) 4),
    mul_le_mul_of_nonneg_left hl (pow_nonneg (Nat.cast_nonneg (α:=ℝ) n) 4),
    mul_le_mul_of_nonneg_left hh (pow_nonneg (Nat.cast_nonneg (α:=ℝ) n) 5)]
end JointSieve

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace JointSieve
open MarkRows ShiftedRow
variable {X Y Z T U V k q p r d D M : ℕ}
variable {n N : ℕ}
lemma slow_le_T : ∀ᶠ n : ℕ in atTop, topMod n ≤ 2^(slow n) := by
  filter_upwards [slow_log_large,eventually_ge_atTop 1] with n h hn
  have h0 := top_two hn
  have hh : (topMod n:ℝ) ≤ ↑(2^(slow n):ℕ) :=
    (Real.log_le_log_iff (by positivity) (by positivity)).mp (by nlinarith [top_log_half hn])
  exact_mod_cast hh

lemma slow_exp_small : ∀ᶠ n : ℕ in atTop,
    Real.exp (8 * mass (Nat.primesLE (topMod n)) - tilt n *
      (Real.log (↑(2^(slow n):ℕ):ℝ) - Real.log (topMod n))) ≤ 1 / (topMod n:ℝ) := by
  filter_upwards [slow_log_large,eventually_ge_atTop 1] with n h hn
  have h0 := top_two hn
  have h1 := top_log_half hn
  have ht : 0 < Real.log (topMod n) := by linarith
  have hm := (mass_mono (show Nat.primesLE (topMod n) ⊆ Icc 1 (topMod n) from
    fun _ hp => mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hp).2.pos,(Nat.mem_primesLE.mp hp).1⟩)).trans
    (mass_sides (by omega)).2
  rw [←Real.le_log_iff_exp_le (by positivity),one_div,Real.log_inv,tilt,one_div,inv_mul_eq_div,
    sub_le_comm,le_div_iff₀ (by positivity)]
  nlinarith only [h,h1,mul_le_mul_of_nonneg_right hm ht.le]
lemma slow_cap : ∀ᶠ n : ℕ in atTop,
    apAllowance (slow n) ≤ level n ∧ W (apMax (slow n)) ≤ level n := by
  let w := 14 * Real.exp 14
  let a : ℝ := 100 * bandBase
  have ht := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp slow_top
  filter_upwards [ht.eventually (eventually_ge_atTop w),ht.eventually (eventually_ge_atTop a),
    slow_top.eventually (squareNat_top.eventually W_linear),eventually_ge_atTop 1,slow_upper,slow_top.eventually (eventually_ge_atTop 2)] with n hw ha hh hn hN h2
  have he : (slow n:ℝ)*(slow n:ℝ)^2 ≤ level n := by
    rw [mul_comm,←pow_succ]
    exact_mod_cast (le_trans (Nat.pow_le_pow_right (show 0 < slow n by omega) (by decide : 3 ≤ 100)) ((Nat.pow_le_pow_left hN _).trans (level_low hn)))
  have hw' : w ≤ slow n := hw
  have ha' : a ≤ slow n := ha
  rw [Nat.cast_pow] at hh
  rw [apAllowance,Nat.cast_pow]
  exact ⟨le_trans (mul_le_mul_of_nonneg_right ha' (sq_nonneg _)) he,
    hh.trans (le_trans (mul_le_mul_of_nonneg_right hw' (sq_nonneg _)) he)⟩

end JointSieve

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace JointSieve
open MarkRows ShiftedRow
variable {X Y Z T U V k q p r d D M : ℕ}
variable {n N : ℕ}
noncomputable def slowNoise (n : ℕ) :=
  noise (apMax (slow n)) (topMod n)
    (mixCost (apMax (slow n)) (2^(slow n)) (topMod n)
      (apAllowance (slow n)) (apTolerance (slow n)) (tilt n))

lemma slow_rule : ∀ᶠ n : ℕ in atTop, UniformMod (2^(slow n)) →
    Rule (apMax (slow n)) (apStart (slow n)) (boundY (idx n)) (level n) (slowNoise n) := by
  filter_upwards [slow_le_T,slow_top.eventually apStart_ready,slow_padding,
    slow_top.eventually (squareNat_top.eventually ap_initial),eventually_ge_atTop 1] with n ht hh hy ha hn hu
  obtain ⟨hl,h2,hb⟩ := hh
  exact make_rule hu hl h2 hy (level_y hn) (level_top n) (ht.trans hl)
    (by unfold apTolerance;positivity) hb (by positivity) (apAllowance_nn _) ha
    (tilt_spec hn).1 (tilt_spec hn).2.le

lemma slow_total : ∀ᶠ n : ℕ in atTop,
    total (apMax (slow n)) (apStart (slow n)) (slowNoise n) ≤
      mass (Icc 1 (apMax (slow n))) * (1/(level n:ℝ)^6) := by
  filter_upwards [slow_le_T,slow_top.eventually apStart_ready,slow_exp_small,slow_cap,
    slow_top.eventually (squareNat_top.eventually ap_initial),eventually_ge_atTop 1,
    idx_top.eventually (eventually_ge_atTop 5)] with n ht hh he hc ha hn h5
  have hu := hh.1
  have hx : 0 < apMax (slow n) := lt_of_lt_of_le (by decide) (sizeR_two _)
  have h0 := (idx_two hn).trans (level_idx hn)
  have hz : 0 < topMod n := lt_of_lt_of_le (by decide) (top_two hn)
  have h1 : (5:ℝ) ≤ level n := by exact_mod_cast h5.trans (level_idx hn)
  have h2 : 0 < apStart (slow n) := lt_of_lt_of_le (by decide) hh.2.1
  refine (total_bound (apAllowance_nn _) (mixCost_nn hx (apAllowance_nn _) (by
    unfold apTolerance; positivity)) h2 hz ha).trans (mul_le_mul_of_nonneg_left ?_ (mass_nonneg _))
  have hT : (level n:ℝ)^10 ≤ (2:ℝ)^(slow n) := by exact_mod_cast ht
  have hU : (2:ℝ)^(slow n) ≤ apStart (slow n) := by exact_mod_cast hu
  have hZ : (topMod n:ℝ) = (level n:ℝ)^10 := Nat.cast_pow .. 
  rw [hZ] at he
  have hT' : (↑(2^(slow n):ℕ):ℝ) = 2^(slow n) := by push_cast; rfl
  rw [hT'] at he
  simp only [mixCost,apTolerance,hZ,hT']
  exact budget_calc h1 (apAllowance_nn _) hc.1 hc.2 (Real.exp_pos _).le he hT hU
lemma slow_trunc : ∀ᶠ n : ℕ in atTop, UniformMod (2^(slow n)) →
    truncCost (apMax (slow n)) (apStart (slow n)) (boundY (idx n)) (level n) (depth n)
      (slowNoise n) ≤ mass (Icc 1 (apMax (slow n))) / (idx n:ℝ)^40 := by
  filter_upwards [slow_rule,slow_total,eventually_ge_atTop 1,
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp idx_top).eventually (eventually_ge_atTop (Real.exp 6))]
    with n h ht hn he hu
  rw [truncCost,charge,depth_eq]
  have hb : (boundY (idx n):ℝ) = (idx n:ℝ)^8 := Nat.cast_pow ..
  have hh := trunc_calc (real_idx_two hn) (show (idx n:ℝ)^100 ≤ level n by exact_mod_cast level_low hn)
    he (mass_nonneg _) ht (h hu).total_nn (level_power hn)
  rwa [←hb] at hh
end JointSieve

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace JointSieve
open MarkRows ShiftedRow
variable {X Y Z T U V k q p r d D M : ℕ}
variable {n N : ℕ}

lemma slow_factor_cap : ∀ᶠ n : ℕ in atTop,
    Real.exp 6 * (1 + Real.log (boundY (idx n))) ≤ slow n := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop (9*Real.exp 6)),eventually_ge_atTop 1] with n ht hn
  have h1 : (1:ℝ) ≤ n := Nat.one_le_cast.mpr hn
  rw [boundY,Nat.cast_pow,Real.log_pow,idx,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,
    slow,Nat.cast_pow]
  norm_num only [Nat.cast_ofNat]
  have hh : 1 + 8*((n:ℝ)*Real.log 2) ≤ 9*n := by nlinarith [Real.log_two_lt_d9]
  linarith only [mul_le_mul_of_nonneg_left hh (Real.exp_pos 6).le,
    mul_le_mul_of_nonneg_right (show 9*Real.exp 6 ≤ (n:ℝ) from ht) (Nat.cast_nonneg (α:=ℝ) n),
    pow_le_pow_right₀ h1 (by decide : 2 ≤ 5)]
lemma slow_step : ∀ᶠ n : ℕ in atTop, UniformMod (2^(slow n)) →
    (boundY (idx n):ℝ) * stepCost (apMax (slow n)) (apStart (slow n)) (boundY (idx n)) (level n)
      (depth n) (slowNoise n) ≤ mass (Icc 1 (apMax (slow n))) / (slow n:ℝ)^23 := by
  filter_upwards [slow_rule,slow_trunc,factor_cap,slow_upper,slow_top.eventually (eventually_ge_atTop 1)] with n h ht hb hs hn hu
  have he := step_calc (Nat.one_le_cast.mpr (idx_pos n)) hb ((h hu).truncCost_nn _) (ht hu)
  rw [stepCost,show (boundY (idx n):ℝ) = (idx n:ℝ)^8 from Nat.cast_pow ..]
  rw [show (boundY (idx n):ℝ) = (idx n:ℝ)^8 from Nat.cast_pow ..] at he
  exact he.trans (div_le_div_of_nonneg_left (mass_nonneg _) (by positivity)
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hs) _))

lemma slow_overall : ∀ᶠ n : ℕ in atTop, UniformMod (2^(slow n)) →
    normMass (apMax (slow n)) (boundY (idx n)) ≤ twoTotal (apMax (slow n)) +
      30 * Real.log (apMax (slow n)) / (slow n:ℝ)^8 := by
  filter_upwards [slow_rule,slow_step,slow_factor_cap,eventually_ge_atTop 1,
    slow_top.eventually (squareNat_top.eventually small_four),
    slow_top.eventually (squareNat_top.eventually fullSum_upper),
    slow_top.eventually harmonic_cap,slow_top.eventually (MarkRows.few_small 19),
    slow_top.eventually fragile_at,slow_upper,slow_top.eventually (eventually_ge_atTop 1)] with n h hs hb hn h4 hf hh ha hk hN h1 hu
  have hy := (idx_two hn).trans (boundY_ge _)
  have hr := pow_pos (show 0 < slow n from h1) 2
  have he := (h hu).overall hy (level_size hn) hr h4
  have h' := combine_calc (Nat.one_le_cast.mpr h1) hb (log_nat_nonneg _) hh hf (hs hu)
    ha hk (add_nonneg (mass_nonneg _) (mass_nonneg _))
  have hyd : (slow n:ℝ)^8 ≤ boundY (idx n) := by
    rw [boundY,Nat.cast_pow]
    exact pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hN) _
  have h0 : 0 ≤ fullSum (apMax (slow n)) := sum_nonneg fun _ _ => localWeight_nn _
  have ht := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤4)
    (by positivity) hyd) h0
  unfold apMax at he h' ht ⊢
  linarith only [he,h',ht]

end JointSieve

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace Beyond
open OMA.TotientPrimePairs JointSieve
variable {X Z Y p n u k r : ℕ}

def clear (z u : ℕ) : Prop := ∀ p ∈ Nat.primesLE z, ¬p ∣ u
noncomputable def pool (X z : ℕ) := (Icc 1 (X/2)).filter (clear z)
noncomputable def feed (X z : ℕ) :=
  (cyclicInputs X).filter fun k => 2 ≤ gapPrime k ∧ clear z (gapPrime k)

noncomputable def usual (X z : ℕ) := mass (pool X z)
noncomputable def passed (X z : ℕ) := 1 + mass (feed X z)
noncomputable def portion (X z : ℕ) := min 1 (passed X z / usual X z)
noncomputable def ordinaryRow (X p : ℕ) :=
  (pool X (p-1)).filter fun u => p ∣ u ∧ p < u
noncomputable def gapRow (X p : ℕ) :=
  (feed X (p-1)).filter fun k => p ∣ gapPrime k ∧ p < gapPrime k
noncomputable def shortfall (X p : ℕ) := max 0
  ((portion X (p-1) * mass (ordinaryRow X p) - mass (gapRow X p)) / usual X p)
noncomputable def accumulated (X Y : ℕ) :=
  ∑ p ∈ primeSlice Y (X/2).sqrt, shortfall X p

lemma pool_mem : u ∈ pool X Z ↔ (1 ≤ u ∧ u ≤ X/2) ∧ clear Z u := by
  rw [pool,mem_filter,mem_Icc]
lemma clear_anti (hy : Y ≤ Z) (h : clear Z u) : clear Y u :=
  fun r hr => h r (Nat.primesLE_mono hy hr)

lemma clear_next (hp : p.Prime) :
    clear p u ↔ clear (p-1) u ∧ ¬p ∣ u := by
  constructor
  · intro h
    exact ⟨clear_anti (Nat.sub_le ..) h,h p (Nat.mem_primesLE.mpr ⟨le_rfl,hp⟩)⟩
  rintro ⟨h,hn⟩ r hr
  obtain ⟨hl,hr⟩ := Nat.mem_primesLE.mp hr
  rcases hl.eq_or_lt with rfl|hh
  · exact hn
  exact h _ (Nat.mem_primesLE.mpr ⟨by omega,hr⟩)

lemma clear_same (hp : ¬p.Prime) : clear p = clear (p-1) := by
  funext u;apply propext
  refine ⟨clear_anti (Nat.sub_le ..),fun h r hr => ?_⟩
  obtain ⟨hl,hr⟩ := Nat.mem_primesLE.mp hr
  have he : r ≠ p := fun h => hp (h ▸ hr)
  exact h _ (Nat.mem_primesLE.mpr ⟨by omega,hr⟩)

lemma pool_unit (hx : 2 ≤ X) (Z : ℕ) : 1 ∈ pool X Z :=
  pool_mem.mpr ⟨⟨le_rfl,by omega⟩,fun _ h => (Nat.mem_primesLE.mp h).2.not_dvd_one⟩

lemma usual_one (hx : 2 ≤ X) (Z : ℕ) : 1 ≤ usual X Z := by
  have hh := mass_mono (singleton_subset_iff.mpr (pool_unit hx Z))
  simpa [usual,mass] using hh
lemma usual_pos (hx : 2 ≤ X) (Z : ℕ) : 0 < usual X Z := zero_lt_one.trans_le (usual_one hx Z)
lemma passed_one (X Z : ℕ) : 1 ≤ passed X Z := le_add_of_nonneg_right (mass_nonneg _)
lemma portion_nn (X Z : ℕ) : 0 ≤ portion X Z :=
  le_min zero_le_one (div_nonneg (zero_le_one.trans (passed_one ..)) (mass_nonneg _))
lemma portion_le (X Z : ℕ) : portion X Z ≤ 1 := min_le_left .. 
lemma shortfall_nn (X p : ℕ) : 0 ≤ shortfall X p := le_max_left ..
end Beyond

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace Beyond
open OMA.TotientPrimePairs JointSieve
variable {X Z Y p n u k r : ℕ}

lemma portion_end (hx : 2 ≤ X) : portion X (X/2) = 1 := by
  have he : pool X (X/2) = {1} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr (pool_unit hx _))
    intro u hu
    obtain ⟨⟨hl,hx⟩,hh⟩ := pool_mem.mp hu
    apply mem_singleton.mpr
    by_contra ht
    obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd ht
    exact hh r (Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd hl hd).trans hx,hr⟩) hd
  rw [portion,usual,he,mass,sum_singleton,Nat.cast_one,_root_.div_one,_root_.div_one,
    min_eq_left (passed_one ..)]

lemma ordinary_large (hp : p.Prime) (hl : (X/2).sqrt < p) : ordinaryRow X p = ∅ := by
  apply eq_empty_of_forall_notMem
  intro u hu
  obtain ⟨hu,⟨v,rfl⟩,ht⟩ := mem_filter.mp hu
  obtain ⟨⟨hv,hx⟩,hh⟩ := pool_mem.mp hu
  have hv1 : 1 < v := by
    by_contra! he
    exact ht.not_ge (by simpa using Nat.mul_le_mul_left p he)
  obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd hv1.ne'
  have h : p ≤ q := le_of_not_gt fun h => hh q (Nat.mem_primesLE.mpr ⟨by omega,hq⟩)
    (dvd_mul_of_dvd_right hd _)
  exact hl.not_ge (Nat.le_sqrt.mpr ((Nat.mul_le_mul_left p
    (h.trans (Nat.le_of_dvd (by omega) hd))).trans hx))

lemma shortfall_large (hp : p.Prime) (hl : (X/2).sqrt < p) : shortfall X p = 0 := by
  rw [shortfall,ordinary_large hp hl,show mass ∅ = 0 by simp [mass],mul_zero,zero_sub]
  exact max_eq_left (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mass_nonneg _)) (mass_nonneg _))

lemma portion_same (X : ℕ) (hp : ¬p.Prime) : portion X p = portion X (p-1) := by
  simp only [portion,passed,usual,feed,pool,clear_same hp]

lemma usual_step (X : ℕ) (hp : p.Prime) :
    usual X (p-1) ≤ (primeEulerFactor p)⁻¹ * usual X p := by
  have hs : pool X (p-1) ⊆ pool X p ∪ (pool X (p-1)).image (p*·) := by
    intro u hu
    obtain ⟨⟨hl,hx⟩,hh⟩ := pool_mem.mp hu
    by_cases hd : p ∣ u
    · refine mem_union_right _ (mem_image.mpr ⟨u/p,pool_mem.mpr
        ⟨⟨Nat.div_pos (Nat.le_of_dvd hl hd) hp.pos,(Nat.div_le_self ..).trans hx⟩,?_⟩,
          Nat.mul_div_cancel' hd⟩)
      exact fun r hr h => hh r hr (h.trans (Nat.div_dvd_of_dvd hd))
    exact mem_union_left _ (pool_mem.mpr ⟨⟨hl,hx⟩,(clear_next hp).mpr ⟨hh,hd⟩⟩)
  have he := (mass_mono hs).trans (mass_union_le ..)
  rw [mass_scaling _ hp.pos] at he
  rw [le_inv_mul_iff₀ (primeEulerFactor_bounds hp).1,primeEulerFactor,sub_mul,one_mul,
    inv_mul_eq_div]
  unfold usual
  linarith only [he]

set_option maxHeartbeats 600000 in
lemma usual_lower (hx : 2 ≤ X) (Z : ℕ) :
    Real.log (↑(X/2:ℕ):ℝ) ≤ smoothRatio (Nat.primesLE Z) * usual X Z := by
  induction Z with
  | zero =>
    have he : pool X 0 = Icc 1 (X/2) := by simp [pool,clear]
    simpa [usual,he,smoothRatio] using (mass_sides (show 0 < X/2 by omega)).1
  | succ z ih =>
    rw [Nat.primesLE_succ]
    by_cases hp : (z+1).Prime
    · have hn : z+1 ∉ Nat.primesLE z := fun h => by have := (Nat.mem_primesLE.mp h).1; omega
      have ht := usual_step X hp
      rw [Nat.add_sub_cancel] at ht
      have he := ih.trans (mul_le_mul_of_nonneg_left ht (smooth_nn z))
      rw [if_pos hp,smoothRatio,prod_insert hn,mul_assoc,mul_left_comm]
      exact he
    simp only [if_neg hp]
    have he : usual X (z+1) = usual X z := by simp only [usual,pool,clear_same hp,Nat.add_sub_cancel]
    rwa [he]
end Beyond

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace Beyond
open OMA.TotientPrimePairs JointSieve
variable {X Z Y p n u k r : ℕ}

lemma pool_cover (hp : p.Prime) (X : ℕ) :
    pool X (p-1) ⊆ pool X p ∪ ordinaryRow X p ∪ {p} := by
  intro u hu
  obtain ⟨⟨hl,hx⟩,hc⟩ := pool_mem.mp hu
  by_cases hd : p ∣ u
  · rcases (Nat.le_of_dvd hl hd).eq_or_lt with rfl|hh
    · exact mem_union_right _ (mem_singleton_self _)
    exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hu,hd,hh⟩))
  exact mem_union_left _ (mem_union_left _ (pool_mem.mpr ⟨⟨hl,hx⟩,(clear_next hp).mpr ⟨hc,hd⟩⟩))

lemma ordinary_drop (hp : p.Prime) (X : ℕ) :
    usual X (p-1) ≤ usual X p + mass (ordinaryRow X p) + 1/(p:ℝ) := by
  have hh := (mass_mono (pool_cover hp X)).trans ((mass_union_le ..).trans
    (add_le_add (mass_union_le ..) le_rfl))
  rwa [show mass {p} = 1/(p:ℝ) by simp [mass]] at hh

lemma feed_anti (X : ℕ) (hy : Y ≤ Z) : feed X Z ⊆ feed X Y := by
  intro u hu
  obtain ⟨hu,ht,hh⟩ := mem_filter.mp hu
  exact mem_filter.mpr ⟨hu,ht,clear_anti hy hh⟩

lemma gap_drop (hp : p.Prime) (hk : k ∈ cyclicInputs X) (he : gapPrime k = p) :
    passed X p + mass (gapRow X p) + 1/(k:ℝ) ≤ passed X (p-1) := by
  have ht : k ∈ feed X (p-1) := by
    refine mem_filter.mpr ⟨hk,he ▸ hp.two_le,?_⟩
    rw [he]
    intro q hq hd
    obtain ⟨hl,hq⟩ := Nat.mem_primesLE.mp hq
    have hh := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
    have := hp.pos
    omega
  have hd : Disjoint (feed X p) (gapRow X p) := by
    rw [disjoint_left]
    intro u hu hv
    exact (mem_filter.mp hu).2.2 p (Nat.mem_primesLE.mpr ⟨le_rfl,hp⟩) (mem_filter.mp hv).2.1
  have hn : k ∉ feed X p ∪ gapRow X p := by
    intro h
    rcases mem_union.mp h with h|h
    · exact (mem_filter.mp h).2.2 p (Nat.mem_primesLE.mpr ⟨le_rfl,hp⟩) (dvd_of_eq he.symm)
    exact (mem_filter.mp h).2.2.ne he.symm
  have hs : insert k (feed X p ∪ gapRow X p) ⊆ feed X (p-1) :=
    insert_subset ht (union_subset (feed_anti X (Nat.sub_le ..)) (filter_subset ..))
  have hh := mass_mono hs
  rw [mass,sum_insert hn,sum_union hd] at hh
  rw [mass] at hh
  unfold passed mass
  linarith only [hh]

lemma log_half (hx : 2 ≤ X) :
    Real.log X ≤ Real.log (↑(X/2:ℕ):ℝ) + 2 := by
  have h0 : 0 < X := by omega
  have hh : 0 < X/2 := by omega
  have he : (X:ℝ) ≤ (↑(X/2:ℕ):ℝ) * 4 := by exact_mod_cast (show X ≤ X/2*4 by omega)
  refine (Real.log_le_log (by positivity) he).trans ?_
  rw [Real.log_mul (by positivity) (by norm_num),show (4:ℝ)=2^2 by norm_num,Real.log_pow]
  push_cast
  linarith [Real.log_two_lt_d9]
end Beyond

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace Beyond
open OMA.TotientPrimePairs JointSieve
variable {X Z Y p n u k r : ℕ}

noncomputable def leak (X p : ℕ) :=
  6 * Real.exp 6 * shareLoss (scale p) p / Real.log X

lemma leak_nn (X p : ℕ) : 0 ≤ leak X p := by
  have := shareLoss_nn (scale p) p
  have := log_nat_nonneg X
  unfold leak; positivity

lemma usual_compare (hx : 2 ≤ X) (hl : 4 ≤ Real.log X) (hp : p.Prime) :
    Real.log X ≤ 6 * Real.exp 6 * Real.log p * usual X p := by
  have ht := log_half hx
  have hu := usual_lower hx p
  have h5 : 1/2 ≤ Real.log p := by
    refine le_trans ?_ (Real.log_le_log (by norm_num : (0:ℝ)<2) (by exact_mod_cast hp.two_le))
    linarith [Real.log_two_gt_d9]
  have he : smoothRatio (Nat.primesLE p) ≤ 3 * Real.exp 6 * Real.log p := by
    refine (MarkRows.ratio_smooth hp.two_le).trans ?_
    linarith only [mul_le_mul_of_nonneg_left h5 (Real.exp_pos 6).le]
  linarith only [ht,hu,hl,mul_le_mul_of_nonneg_right he (usual_pos hx p).le]

lemma leak_bound (hx : 2 ≤ X) (hl : 4 ≤ Real.log X) (hp : p.Prime) (hk : k < p^2)
    (he : gapPrime k = p) :
    1/(p:ℝ) - 1/k ≤ leak X p * usual X p := by
  have ht := witness_charge hp hk he
  rw [mangoldtWeight,he,vonMangoldt_apply_prime hp] at ht
  have hp1 := hp.one_lt
  have hd : 0 < p-1 := by omega
  have hh : Real.log p / (p:ℝ) ≤ logShare p := div_le_div_of_nonneg_left
    (log_nat_nonneg _) (by positivity) (Nat.cast_le.mpr (Nat.sub_le ..))
  have hx0 : 0 < Real.log X := by linarith
  have he' : shareLoss (scale p) p ≤ Real.log p * (leak X p * usual X p) := by
    rw [leak,div_mul_eq_mul_div,←mul_div_assoc,le_div_iff₀ hx0]
    linarith only [mul_le_mul_of_nonneg_left (usual_compare hx hl hp) (shareLoss_nn (scale p) p)]
  have hp0 : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp1)
  apply le_of_mul_le_mul_left _ hp0
  rw [mul_sub,mul_one_div,mul_one_div]
  linarith only [hh,ht,he']

lemma portion_step (hx : 2 ≤ X) (hl : 4 ≤ Real.log X) (hp : p.Prime)
    (h : ∃ k ∈ cyclicInputs X, k < p^2 ∧ gapPrime k = p) :
    portion X p - portion X (p-1) ≤ shortfall X p + leak X p := by
  have hz := add_nonneg (shortfall_nn X p) (leak_nn X p)
  by_cases ha : 1 ≤ passed X (p-1) / usual X (p-1)
  · exact le_trans (sub_nonpos.mpr ((portion_le ..).trans (le_min le_rfl ha))) hz
  have h1 : passed X (p-1) = portion X (p-1) * usual X (p-1) := by
    rw [portion,min_eq_right (not_le.mp ha).le,div_mul_cancel₀ _ (usual_pos hx _).ne']
  have h2 := mul_le_mul_of_nonneg_left (ordinary_drop hp X) (portion_nn X (p-1))
  have h3 := (div_le_iff₀ (usual_pos hx p)).mp
    (show (portion X (p-1) * mass (ordinaryRow X p) - mass (gapRow X p)) / usual X p ≤
      shortfall X p from le_max_right ..)
  have h4 := (le_div_iff₀ (usual_pos hx p)).mp (show portion X p ≤ passed X p / usual X p from min_le_right ..)
  obtain ⟨k,hk,hk',he⟩ := h
  apply le_of_mul_le_mul_right _ (usual_pos hx p)
  linarith only [h1,h2,h3,h4,gap_drop hp hk he,leak_bound hx hl hp hk' he,
    mul_le_mul_of_nonneg_right (portion_le X (p-1)) (show 0 ≤ 1/(p:ℝ) by positivity)]
end Beyond

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace Beyond
open OMA.TotientPrimePairs JointSieve
variable {X Z Y p n u k r : ℕ}

lemma accumulated_eq (X Y : ℕ) :
    accumulated X Y = ∑ p ∈ primeSlice Y (X/2), shortfall X p := by
  have hs : primeSlice Y (X/2).sqrt ⊆ primeSlice Y (X/2) := by
    intro p hp
    obtain ⟨hl,hu,hp⟩ := mem_primeSlice.mp hp
    exact mem_primeSlice.mpr ⟨hl,hu.trans (Nat.sqrt_le_self _),hp⟩
  refine sum_subset hs ?_
  intro p hp hn
  obtain ⟨hl,_,hp⟩ := mem_primeSlice.mp hp
  exact shortfall_large hp (lt_of_not_ge fun hh => hn (mem_primeSlice.mpr ⟨hl,hh,hp⟩))

lemma total_step (hx : 2 ≤ X) (hl : 4 ≤ Real.log X) (hy : Y ≤ X/2)
    (h : ∀ p ∈ primeSlice Y (X/2), ∃ k ∈ cyclicInputs X, k < p^2 ∧ gapPrime k = p) :
    1 - portion X Y ≤ accumulated X Y + ∑ p ∈ primeSlice Y (X/2), leak X p := by
  have hh := primeStep_sum hy (f:=portion X) (fun _ _ _ hp => portion_same _ hp)
  rw [portion_end hx] at hh
  rw [←hh,accumulated_eq,←sum_add_distrib]
  exact sum_le_sum fun p hp => portion_step hx hl (mem_primeSlice.mp hp).2.2 (h p hp)

lemma share_leak (X Y : ℕ) :
    ∑ p ∈ primeSlice Y (X/2), leak X p =
      6 * Real.exp 6 * (∑ p ∈ primeSlice Y (X/2), shareLoss (scale p) p) / Real.log X := by
  rw [mul_sum,Finset.sum_div]
  rfl
end Beyond

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace Beyond
open OMA.TotientPrimePairs JointSieve
variable {X Z Y p n u k r : ℕ}

lemma price_any (C : ℝ) :
    ∀ᶠ R : ℕ in atTop, C * scalePrice R ≤ ((R:ℝ)+1)^2 := by
  filter_upwards [scalePrice_quad (⌈C⌉₊+1) (by omega),price_bounds] with R h hp
  exact le_trans (mul_le_mul_of_nonneg_right (show C ≤ 688*((↑(⌈C⌉₊+1:ℕ)):ℝ) by
    push_cast; linarith [Nat.le_ceil C,Nat.cast_nonneg (α:=ℝ) ⌈C⌉₊])
    (zero_le_one.trans hp.1)) h

lemma block_any (C : ℝ) : ∀ᶠ R : ℕ in atTop,
    C * scalePrice R * blockUnit R ≤ Real.log (sizeR R) := by
  filter_upwards [price_any C] with R h
  rw [blockUnit,←mul_div_assoc,div_le_iff₀ (by positivity),mul_comm (Real.log _)]
  exact mul_le_mul_of_nonneg_right h (log_nat_nonneg _)

end Beyond
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace Beyond
open OMA.TotientPrimePairs JointSieve
variable {X Z Y p n u k r : ℕ}

def indexR (n : ℕ) := (slow n)^2
def endX (n : ℕ) := sizeR (indexR n)
def startY (n : ℕ) := boundY (idx n)
lemma indexR_top : Tendsto indexR atTop atTop := squareNat_top.comp slow_top
lemma startY_top : Tendsto startY atTop atTop :=
  tendsto_atTop_mono (fun n => boundY_ge (idx n)) idx_top

lemma startY_le : ∀ᶠ n : ℕ in atTop, startY n ≤ endX n/2 := by
  filter_upwards [slow_padding] with n h
  have he : 2*startY n ≤ 4^(startY n) := by
    suffices 2*startY n ≤ 2^(startY n)*2^(startY n) by rwa [←mul_pow,show 2*2=4 by rfl] at this
    exact Nat.mul_le_mul (Nat.le_self_pow (by
      have : 0 < startY n := (idx_pos n).trans_le (boundY_ge _)
      omega) _) Nat.lt_two_pow_self.le
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr ((mul_comm ..).le.trans (he.trans h))

lemma norm_slow : ∀ᶠ n : ℕ in atTop, UniformMod (2^(slow n)) →
    Real.log (endX n) ≤ 32*scalePrice (indexR n) *
      (Real.log (endX n) - normMass (endX n) (startY n)) := by
  filter_upwards [slow_overall,indexR_top.eventually twoTotal_deficit,indexR_top.eventually price_bounds,
    slow_top.eventually price_tail] with n h hd hp he hu
  have ha := mul_le_mul_of_nonneg_left (h hu) (zero_le_one.trans hp.1)
  unfold endX startY indexR apMax at *
  linarith only [hd,ha,he,log_nat_nonneg (sizeR ((slow n)^2))]

lemma price_unit : ∀ᶠ n : ℕ in atTop, 64*scalePrice (indexR n) *
    (smoothRatio (Nat.primesLE (startY n)) + 2) ≤ Real.log (endX n) := by
  filter_upwards [indexR_top.eventually (price_any 64),indexR_top.eventually price_bounds,
    indexR_top.eventually sound_level,slow_factor_cap,startY_top.eventually (eventually_ge_atTop 2),
    indexR_top.eventually (eventually_ge_atTop 12)] with n hh hp hs hc hy hn
  have h1 : (12:ℝ) ≤ indexR n := by exact_mod_cast hn
  have h2 : (slow n:ℝ) ≤ indexR n := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) (slow n)
  have h3 := (MarkRows.ratio_smooth hy).trans hc
  have h4 := zero_le_one.trans hp.1
  have h5 : ((indexR n:ℝ)+1)^2 ≤ 4*(indexR n:ℝ)^2 := by nlinarith
  have h6 := mul_le_mul (hh.trans h5) (show smoothRatio (Nat.primesLE (startY n))+2 ≤
      3*(indexR n:ℝ) by linarith only [h1,h2,h3]) (by have := smooth_nn (startY n);positivity)
    (by positivity)
  refine h6.trans (le_trans ?_ hs)
  refine le_trans (b:=(indexR n:ℝ)^4) ?_ (pow_le_pow_right₀ (by linarith) (by decide))
  linarith only [mul_le_mul_of_nonneg_right h1 (show 0 ≤ (indexR n:ℝ)^3 by positivity)]
end Beyond

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace Beyond
open OMA.TotientPrimePairs JointSieve
variable {X Z Y p n u k r : ℕ}

lemma fee_passed (X Y : ℕ) :
    smoothRatio (Nat.primesLE Y) * passed X Y ≤
      smoothRatio (Nat.primesLE Y) + normMass X Y := by
  have hh : feed X Y ⊆ survivors X Y := fun k hk =>
    mem_filter.mpr ⟨(mem_filter.mp hk).1,(mem_filter.mp hk).2.2⟩
  rw [passed,mul_add,mul_one]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (mass_mono hh) (smooth_nn _))

lemma portion_calc {P F A B L G : ℝ} (hp : 1 ≤ P) (hf : 0 < F) (ha : 0 < A)
    (hu : L ≤ F*A + 2) (ht : F*B ≤ F+G)
    (hn : L ≤ 32*P*(L-G)) (hx : 64*P*(F+2) ≤ L) :
    1 ≤ 64*P*(1-min 1 (B/A)) := by
  have h1 := mul_le_mul_of_nonneg_left hu (show 0 ≤ 64*P-1 by linarith)
  have h2 := mul_le_mul_of_nonneg_left ht (show 0 ≤ 64*P by linarith)
  refine le_trans (b:=64*P*(1-B/A)) ?_ (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (min_le_right ..) _) (by linarith))
  apply le_of_mul_le_mul_right _ ha
  rw [one_mul,mul_assoc (64*P),sub_mul,one_mul,div_mul_cancel₀ _ ha.ne']
  apply le_of_mul_le_mul_left _ hf
  linarith only [h1,h2,hn,hx]

lemma portion_start : ∀ᶠ n : ℕ in atTop, UniformMod (2^(slow n)) →
    1 ≤ 64*scalePrice (indexR n)*(1-portion (endX n) (startY n)) := by
  filter_upwards [indexR_top.eventually price_bounds,norm_slow,price_unit] with n hp hn hu h
  have hx : 2 ≤ endX n := sizeR_two _
  have hf : 0 < smoothRatio (Nat.primesLE (startY n)) :=
    prod_pos fun r hr => inv_pos.mpr (primeEulerFactor_bounds (Nat.mem_primesLE.mp hr).2).1
  exact portion_calc hp.1 hf (usual_pos hx _) ((log_half hx).trans
      (add_le_add (usual_lower hx _) le_rfl)) (fee_passed ..) (hn h) hu

end Beyond

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace Beyond
open OMA.TotientPrimePairs JointSieve
variable {X Z Y p n u k r : ℕ}

noncomputable def dMass (X Z Y : ℕ) := ∑ p ∈ primeSlice Z Y, mass (ordinaryRow X p)
noncomputable def cMass (X Z Y : ℕ) := ∑ p ∈ primeSlice Z Y, mass (gapRow X p)
noncomputable def feeLoss (X Z Y : ℕ) := ∑ p ∈ primeSlice Z Y, leak X p

lemma feeLoss_nn (X Z Y : ℕ) : 0 ≤ feeLoss X Z Y := sum_nonneg fun _ _ => leak_nn ..

lemma ordinary_sub (X : ℕ) (hp : p.Prime) :
    mass (ordinaryRow X p) ≤ usual X (p-1) - usual X p := by
  have hs : ordinaryRow X p ∪ pool X p ⊆ pool X (p-1) := by
    refine union_subset (filter_subset ..) ?_
    exact fun u hu => pool_mem.mpr ⟨(pool_mem.mp hu).1,clear_anti (Nat.sub_le ..) (pool_mem.mp hu).2⟩
  have hd : Disjoint (ordinaryRow X p) (pool X p) := by
    rw [disjoint_left]
    intro u hu hv
    exact (pool_mem.mp hv).2 p (Nat.mem_primesLE.mpr ⟨le_rfl,hp⟩) (mem_filter.mp hu).2.1
  have he := mass_mono hs
  rw [mass,sum_union hd,mass] at he
  exact le_sub_iff_add_le.mpr he

lemma feeLoss_add (X : ℕ) (h : Z ≤ Y) (ht : Y ≤ u) :
    feeLoss X Z Y + feeLoss X Y u = feeLoss X Z u := by
  have he : primeSlice Z u = primeSlice Z Y ∪ primeSlice Y u := by
    ext p
    simp only [mem_union,mem_primeSlice]
    by_cases hp : p.Prime <;> simp [hp] <;> omega
  have hd : Disjoint (primeSlice Z Y) (primeSlice Y u) := by
    rw [disjoint_left]
    exact fun _ hp hq => (mem_primeSlice.mp hq).1.not_ge (mem_primeSlice.mp hp).2.1
  rw [feeLoss,feeLoss,feeLoss,he,sum_union hd]
end Beyond

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace Beyond
open OMA.TotientPrimePairs JointSieve
variable {X Z Y p n u k r : ℕ}
lemma band_compare (hx : 2 ≤ X) (hl : 4 ≤ Real.log X) (hp : p.Prime) (hy : 2 ≤ Y) (hu' : Y ≤ p^2) :
    Real.log X ≤ 12 * Real.exp 6 * Real.log p * usual X Y := by
  have ht := log_half hx
  have hu := usual_lower hx Y
  have h5 : 1/2 ≤ Real.log p := by
    refine le_trans ?_ (Real.log_le_log (by norm_num : (0:ℝ)<2) (by exact_mod_cast hp.two_le))
    linarith [Real.log_two_gt_d9]
  have h6 := Real.log_le_log (by positivity : (0:ℝ)<Y) (Nat.cast_le.mpr hu')
  rw [Nat.cast_pow,Real.log_pow] at h6
  push_cast at h6
  have he : smoothRatio (Nat.primesLE Y) ≤ 6 * Real.exp 6 * Real.log p := by
    refine (MarkRows.ratio_smooth hy).trans ?_
    linarith only [mul_le_mul_of_nonneg_left h5 (Real.exp_pos 6).le,mul_le_mul_of_nonneg_left h6 (Real.exp_pos 6).le,Real.exp_pos 6]
  linarith only [ht,hu,hl,mul_le_mul_of_nonneg_right he (usual_pos hx Y).le]

lemma band_leak (hx : 2 ≤ X) (hl : 4 ≤ Real.log X) (hp : p.Prime) (hy : 2 ≤ Y) (hu' : Y ≤ p^2) (hk : k < p^2)
    (he : gapPrime k = p) :
    1/(p:ℝ) - 1/k ≤ 2 * leak X p * usual X Y := by
  have ht := witness_charge hp hk he
  rw [mangoldtWeight,he,vonMangoldt_apply_prime hp] at ht
  have hp1 := hp.one_lt
  have hd : 0 < p-1 := by omega
  have hh : Real.log p / (p:ℝ) ≤ logShare p := div_le_div_of_nonneg_left
    (log_nat_nonneg _) (by positivity) (Nat.cast_le.mpr (Nat.sub_le ..))
  have hx0 : 0 < Real.log X := by linarith
  have he' : shareLoss (scale p) p ≤ Real.log p * (2 * leak X p * usual X Y) := by
    rw [leak,←mul_div_assoc,div_mul_eq_mul_div,←mul_div_assoc,le_div_iff₀ hx0]
    linarith only [mul_le_mul_of_nonneg_left (band_compare hx hl hp hy hu') (shareLoss_nn (scale p) p)]
  have hp0 : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp1)
  apply le_of_mul_le_mul_left _ hp0
  rw [mul_sub,mul_one_div,mul_one_div]
  linarith only [hh,ht,he']

def AllHit (X Z Y : ℕ) : Prop :=
  ∀ p ∈ primeSlice Z Y, ∃ k ∈ cyclicInputs X, k < p^2 ∧ gapPrime k = p

lemma AllHit.weaken {A B : ℕ} (h : AllHit X Z Y) (ha : Z ≤ A) (hb : B ≤ Y) :
    AllHit X A B := by
  intro p hp
  obtain ⟨hl,hu,hp⟩ := mem_primeSlice.mp hp
  exact h p (mem_primeSlice.mpr ⟨ha.trans_lt hl,hu.trans hb,hp⟩)

lemma band_step (hx : 2 ≤ X) (hl : 4 ≤ Real.log X) (hz : 2 ≤ Z) (hy : Z ≤ Y)
    (hu : Y ≤ Z^2) (h : AllHit X Z Y) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hp : p ∈ primeSlice Z Y) :
    (passed X p - a * usual X p) - (passed X (p-1) - a * usual X (p-1)) ≤
      (a * mass (ordinaryRow X p) - mass (gapRow X p)) + 2 * leak X p * usual X Y := by
  obtain ⟨k,hk,hk',he⟩ := h p hp
  obtain ⟨ht,_,hp⟩ := mem_primeSlice.mp hp
  have h1 := band_leak hx hl hp (hz.trans hy) (hu.trans (Nat.pow_le_pow_left ht.le _)) hk' he
  have h2 := gap_drop hp hk he
  have h3 := mul_le_mul_of_nonneg_left (ordinary_drop hp X) ha
  linarith only [h1,h2,h3,mul_le_mul_of_nonneg_right ha' (show 0 ≤ 1/(p:ℝ) by positivity)]
end Beyond

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace Beyond
open OMA.TotientPrimePairs JointSieve
variable {X Z Y p n u k r : ℕ}

lemma band_total (hx : 2 ≤ X) (hl : 4 ≤ Real.log X) (hz : 2 ≤ Z) (hy : Z ≤ Y)
    (hu : Y ≤ Z^2) (h : AllHit X Z Y) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    (passed X Y - a * usual X Y) - (passed X Z - a * usual X Z) ≤
      (a * dMass X Z Y - cMass X Z Y) + 2 * feeLoss X Z Y * usual X Y := by
  have hh := sum_le_sum (s:=primeSlice Z Y) fun _ hp => band_step hx hl hz hy hu h ha ha' hp
  have ht := primeStep_sum hy (f:=fun p => passed X p - a * usual X p)
    (fun p _ _ hp => by simp only [passed,feed,usual,pool,clear_same hp])
  rw [ht,sum_add_distrib,sum_sub_distrib,←mul_sum,←sum_mul,←mul_sum] at hh
  exact hh

end Beyond

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace Beyond
open OMA.TotientPrimePairs JointSieve
variable {X Z Y p n u k r : ℕ}

lemma last_band (hx : 2 ≤ X) (hl : 4 ≤ Real.log X)
    (hy : Z ≤ X/2) (hu : X/2 < Z^2) (h : AllHit X Z (X/2)) :
    1 - portion X Z ≤ feeLoss X Z (X/2) := by
  have hh := total_step hx hl hy h
  have hs : (X/2).sqrt < Z := lt_of_not_ge (fun he => hu.not_ge (by
    rw [sq];exact Nat.le_sqrt.mp he))
  have he : accumulated X Z = 0 := sum_eq_zero fun p hp => by
    have ha := mem_primeSlice.mp hp
    exact False.elim (hs.not_ge (ha.1.le.trans ha.2.1))
  rwa [he,zero_add] at hh

noncomputable def tol (B : ℝ) (Z : ℕ) := B / (Real.log Z)^11
lemma tol_nn {B : ℝ} (hb : 0 ≤ B) (Z : ℕ) : 0 ≤ tol B Z :=
  div_nonneg hb (pow_nonneg (log_nat_nonneg _) _)
lemma tol_square {B : ℝ} (hb : 0 ≤ B) (hz : 2 ≤ Z) : 2*tol B (Z^2) ≤ tol B Z := by
  have hl : 0 < Real.log Z := Real.log_pos (by exact_mod_cast (by omega : 1 < Z))
  rw [tol,tol,Nat.cast_pow,Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  field_simp
  linarith

end Beyond

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace Beyond
open OMA.TotientPrimePairs JointSieve
variable {X Z Y p n u k r : ℕ}
lemma feeLoss_tiny : ∀ᶠ R : ℕ in atTop, ∀ Y : ℕ,
    512 * scalePrice R * feeLoss (sizeR R) Y (sizeR R/2) ≤ 1 := by
  obtain ⟨C,hC⟩ := all_shareLoss
  filter_upwards [price_bounds,bias_gap (1536 * Real.exp 6 * C),block_any (6144*86*Real.exp 6),
    log_size_top.eventually (eventually_gt_atTop 0)] with R hp hc hb hl Y
  have hs := hC R _ (show primeSlice Y (sizeR R/2) ⊆ Nat.primesLE (sizeR R/2) from sdiff_subset ..)
  have hp0 := zero_le_one.trans hp.1
  rw [feeLoss,share_leak,←mul_div_assoc,div_le_iff₀ hl,one_mul]
  linarith only [hc,hb,mul_le_mul_of_nonneg_left hs
    (show 0 ≤ scalePrice R * Real.exp 6 by positivity)]

lemma indexR_eq (n : ℕ) : indexR n = n^10 := by rw [indexR,slow,←pow_mul]
set_option maxRecDepth 5000 in
lemma scale_poly {C : ℝ} (hc : 0 < C) :
    ∀ᶠ n : ℕ in atTop, C * scalePrice (indexR n) ≤ (n:ℝ)^11 := by
  let K : ℝ := C * (2*256^2) * boostMod
  have hb := boostMod_pos
  have hk : 0 < K := by unfold K;positivity
  filter_upwards [log_error (by positivity : 0 < 1/K) (Real.log boostMod),eventually_ge_atTop 1]
    with n hh hn
  rw [one_div,inv_mul_eq_div,le_div_iff₀ hk] at hh
  rw [scalePrice,holePrice,indexR_eq,Nat.cast_mul,Nat.cast_pow,Real.log_mul (Nat.cast_ne_zero.mpr hb.ne')
    (pow_ne_zero 10 (Nat.cast_ne_zero.mpr (show n ≠ 0 by omega))),Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  unfold K at hh
  linarith only [mul_le_mul_of_nonneg_right hh (pow_nonneg (Nat.cast_nonneg (α:=ℝ) n) 10)]

lemma startY_log (n : ℕ) : (n:ℝ) ≤ Real.log (startY n) := by
  rw [startY,boundY,idx,Nat.cast_pow,Real.log_pow,Nat.cast_pow,Real.log_pow,Nat.cast_ofNat]
  push_cast
  nlinarith [Nat.cast_nonneg (α:=ℝ) n,Real.log_two_gt_d9]

lemma tol_small {B : ℝ} (hb : 0 < B) : ∀ᶠ n : ℕ in atTop,
    256*scalePrice (indexR n) * (2*Real.exp 4*tol B (startY n)) ≤ 1 := by
  filter_upwards [scale_poly (by positivity : 0 < 512*Real.exp 4*B),eventually_ge_atTop 1]
    with n h hn
  have hh := h.trans (pow_le_pow_left₀ (by positivity) (startY_log n) _)
  have hl : 0 < Real.log (startY n) := (Nat.cast_pos.mpr (show 0 < n from hn)).trans_le (startY_log n)
  rw [tol,←mul_div_assoc,←mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
  linarith only [hh]
end Beyond

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace Beyond
open OMA.TotientPrimePairs JointSieve
variable {X Z Y p n u k r : ℕ}

lemma larger_hit (hf : {n : ℕ | 1 ≤ n ∧ a n = prime n ^ 2}.Finite) :
    ∀ᶠ n : ℕ in atTop, AllHit (endX n) (startY n) (endX n/2) := by
  obtain ⟨M,hM⟩ := witness_if_finite hf
  filter_upwards [startY_top.eventually (eventually_ge_atTop (M+2))] with n hn p hp
  obtain ⟨ha,hb,hp⟩ := mem_primeSlice.mp hp
  obtain ⟨k,hk,he⟩ := hM p (by omega) hp
  exact ⟨k,(mem_filter.mp (covered_hit hp (by omega) hb hk he)).1,hk,he⟩

end Beyond

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace Beyond
open OMA.TotientPrimePairs JointSieve
variable {X Z Y p n u k r : ℕ}

noncomputable def margin (B : ℝ) (R Z : ℕ) := tol B Z + B/(R:ℝ)^3
def Loose (B : ℝ) (R X Z : ℕ) :=
  portion X Z * dMass X Z (Z^2) - cMass X Z (Z^2) ≤ margin B R Z * usual X (Z^2)

lemma margin_nn {B : ℝ} (hb : 0 ≤ B) (R Z : ℕ) : 0 ≤ margin B R Z :=
  add_nonneg (tol_nn hb _) (by positivity)

lemma gain_loose {B : ℝ} {R : ℕ} (hb : 0 ≤ B) (hx : 2 ≤ X) (hl : 4 ≤ Real.log X)
    (hz : 2 ≤ Z) (h : AllHit X Z (Z^2)) (ha : Loose B R X Z) :
    portion X (Z^2) - portion X Z ≤ margin B R Z + 2 * feeLoss X Z (Z^2) := by
  by_cases hy : 1 ≤ passed X Z / usual X Z
  · rw [show portion X Z = 1 from min_eq_left hy]
    exact (sub_nonpos.mpr (portion_le ..)).trans (add_nonneg
      (margin_nn hb ..) (mul_nonneg (by norm_num) (feeLoss_nn ..)))
  have he : portion X Z * usual X Z = passed X Z := by
    rw [portion,min_eq_right (not_le.mp hy).le,div_mul_cancel₀ _ (usual_pos hx Z).ne']
  have ht := band_total hx hl hz (Nat.le_self_pow (by decide : 2 ≠ 0) Z)
    le_rfl h (portion_nn X Z) (portion_le ..)
  have hp := (le_div_iff₀ (usual_pos hx (Z^2))).mp
    (show portion X (Z^2) ≤ passed X (Z^2) / usual X (Z^2) from min_le_right ..)
  apply le_of_mul_le_mul_right _ (usual_pos hx (Z^2))
  unfold Loose at ha
  linarith only [he,ht,hp,ha]

lemma square_remaining {t : ℕ} (h : Real.log X ≤ 2^(t+1) * Real.log Z) :
    Real.log X ≤ 2^t * Real.log (↑(Z^2:ℕ)) := by
  rw [Nat.cast_pow,Real.log_pow]
  push_cast
  rwa [←mul_assoc,←pow_succ]

lemma square_term (hx : 2 ≤ X) (hz : 2 ≤ Z) (h : Real.log X ≤ 2^(0:ℕ)*Real.log Z) :
    X/2 < Z^2 := by
  rw [pow_zero,one_mul] at h
  have he := Nat.cast_le (α:=ℝ) |>.mp (Real.log_le_log_iff (by positivity) (by positivity) |>.mp h)
  have : Z ≤ Z^2 := Nat.le_self_pow (by decide) _
  omega
end Beyond

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace Beyond
open OMA.TotientPrimePairs JointSieve
variable {X Z Y p n u k r : ℕ}

lemma square_tiny {B : ℝ} (hb : 0 < B) :
    ∀ᶠ R : ℕ in atTop, 256*scalePrice R*((↑(5*R:ℕ):ℝ)*(B/(R:ℝ)^3)) ≤ 1 := by
  filter_upwards [price_any (5120*B),eventually_ge_atTop 1] with R h hr
  have hh : (1:ℝ) ≤ R := by exact_mod_cast hr
  push_cast
  rw [←mul_div_assoc,←mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
  have ht : 1280*B*scalePrice R ≤ (R:ℝ)^2 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) R)]

lemma sq_start (n : ℕ) (hn : 1 ≤ n) (hx : Real.log (endX n) ≤ 2^(5*indexR n)) :
    Real.log (endX n) ≤ 2^(5*indexR n)*Real.log (startY n) :=
  hx.trans (le_mul_of_one_le_right (by positivity)
    ((show (1:ℝ) ≤ n by exact_mod_cast hn).trans (startY_log n)))

end Beyond

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace Beyond
open OMA.TotientPrimePairs JointSieve
variable {X Z Y p n u k r : ℕ}

lemma usual_anti (X : ℕ) (h : Z ≤ Y) : usual X Y ≤ usual X Z :=
  mass_mono (fun _ hk => pool_mem.mpr ⟨(pool_mem.mp hk).1,clear_anti h (pool_mem.mp hk).2⟩)

lemma d_over (X : ℕ) (hp : p.Prime) :
    mass (ordinaryRow X p) ≤ (1/p:ℝ) * usual X (p-1) := by
  have hh := (le_inv_mul_iff₀ (primeEulerFactor_bounds hp).1).mp (usual_step X hp)
  rw [primeEulerFactor,sub_mul,one_mul,←one_div] at hh
  linarith only [hh,ordinary_sub X hp]

end Beyond

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace Beyond
open OMA.TotientPrimePairs JointSieve
variable {X Z Y p n u k r : ℕ}

lemma regular_params : ∀ᶠ n : ℕ in atTop, ∀ Z ≥ startY n, 2 ≤ Z ∧ sliceCost ≤ Real.log Z := by
  filter_upwards [startY_top.eventually (eventually_ge_atTop 2),
    startY_top.eventually (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop |>.eventually
      (eventually_ge_atTop sliceCost))] with n h h' Z hz
  exact ⟨h.trans hz,le_trans (show sliceCost ≤ Real.log (startY n) from h')
    (Real.log_le_log (by positivity) (Nat.cast_le.mpr hz))⟩

end Beyond

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace PrimeLS
open OMA.TotientPrimePairs
open scoped ArithmeticFunction.omega
variable {X V N U d p q t i : ℕ} {S : Finset ℕ}

noncomputable def sieve (N : ℕ) (hV : 2 ≤ V) {w : ℕ → ℝ} (hw : ∀ t, 0 ≤ w t)
    (A : ℝ) : SelbergSieve where
  support := range N
  prodPrimes := modulus 1 V
  prodPrimes_squarefree := modulus_sqfree 1 V
  weights := w
  weights_nonneg := hw
  totalMass := (N:ℝ)*A
  nu := residueDensity (fun _ => 1)
  nu_mult := IsMultiplicative.prodPrimeFactors _
  nu_pos_of_prime p hp _ := by
    rw [residueDensity_prime hp]
    have := hp.pos
    positivity
  nu_lt_one_of_prime p hp _ := by
    rw [residueDensity_prime hp]
    apply (div_lt_one (by exact_mod_cast hp.pos)).2
    exact_mod_cast hp.one_lt
  level := (V:ℝ)^128
  one_le_level := one_le_pow₀ (by exact_mod_cast (show 1 ≤ V by omega))

lemma nu_d (hV : 2 ≤ V) {w : ℕ → ℝ} (hw : ∀ t, 0 ≤ w t)
    (A : ℝ) (hd : d ∣ modulus 1 V) : (sieve N hV hw A).nu d = 1/(d:ℝ) := by
  have hs := (modulus_sqfree 1 V).squarefree_of_dvd hd
  change residueDensity (fun _ => 1) d = _
  rw [residueDensity,ArithmeticFunction.prodPrimeFactors_apply hs.ne_zero,
    prod_div_distrib,←Nat.cast_prod,←Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hs]
  simp

lemma main_sieve (N : ℕ) (hV : 2 ≤ V) {w : ℕ → ℝ} (hw : ∀ t, 0 ≤ w t)
    {A : ℝ} (ha : 0 ≤ A) :
    (sieve N hV hw A).totalMass / (sieve N hV hw A).selbergBoundingSum ≤
      2*N*A / Real.log (V:ℝ) := by
  let s := sieve N hV hw A
  have hs : s.prodPrimes.primeFactors = goodPrimes 1 V := good_factors ..
  have hprime : s.prodPrimes.primeFactors ⊆ Nat.primesLE V := by
    rw [hs]; exact filter_subset _ _
  have hnu (p : ℕ) (hp : p ∈ s.prodPrimes.primeFactors) : s.nu p = 1/(p:ℝ) :=
    nu_d hV hw A (Nat.dvd_of_mem_primeFactors hp)
  have hprod := selberg_product_lower s hV rfl hprime (by
    intro p hp
    rw [hnu p hp]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity))
  have hprod' : Real.log V / 2 ≤ s.selbergBoundingSum := by
    have he := one_product (V:=V) (by decide : 0 < 1)
    rw [show ratio 1 = 1 by simp [ratio],div_one,←hs] at he
    refine le_trans (div_le_div_of_nonneg_right he (by norm_num)) ?_
    refine le_trans (le_of_eq ?_) hprod
    congr 1
    exact prod_congr rfl fun p hp => by rw [hnu p hp,primeEulerFactor,one_div]
  have hlog : 0 < Real.log (V:ℝ) := Real.log_pos (by exact_mod_cast hV)
  refine (div_le_div_of_nonneg_left (show 0 ≤ (N:ℝ)*A by positivity)
    (by positivity) hprod').trans ?_
  field_simp
  exact le_rfl
end PrimeLS
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace PrimeLS
open OMA.TotientPrimePairs
open scoped ArithmeticFunction.omega
variable {X V N U d p q t i : ℕ} {S : Finset ℕ}

def Flat (N V : ℕ) (w : ℕ → ℝ) (A : ℝ) :=
  ∀ d : ℕ, 0 < d → |(∑ t ∈ range N, if d ∣ t then w t else 0) - (1/(d:ℝ)) * ((N:ℝ)*A)| ≤
    (V:ℝ)^128 * A

set_option maxRecDepth 5000 in
lemma err_sieve (hV : 2 ≤ V) {w : ℕ → ℝ} (hw : ∀ t, 0 ≤ w t)
    {A : ℝ} (ha : 0 ≤ A) (hf : Flat N V w A) :
    (∑ d ∈ (modulus 1 V).divisors, if (d:ℝ) ≤ (V:ℝ)^128 then
      (3:ℝ)^ω d * |(sieve N hV hw A).rem d| else 0) ≤ (V:ℝ)^640 * A := by
  let Z := (V:ℝ)^128
  have hZ : 1 ≤ Z := one_le_pow₀ (by exact_mod_cast (show 1 ≤ V by omega))
  have hP := modulus_sqfree 1 V
  refine le_trans (b:=(∑ d ∈ (modulus 1 V).divisors, if (d:ℝ) ≤ Z then
    (↑(3:ℕ):ℝ)^ω d else 0) * (Z*A)) ?_ ?_
  · rw [sum_mul]
    apply sum_le_sum
    intro d hd
    rw [BoundingSieve.rem,nu_d _ _ _ (Nat.dvd_of_mem_divisors hd)]
    split
    · rw [Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_left (hf d (Nat.pos_of_mem_divisors hd)) (by positivity)
    · simp
  have hh := Aux.sum_pow_cardDistinctFactors_le_self_mul_log_pow (h:=3) Z hZ hP
  refine (mul_le_mul_of_nonneg_right hh (by positivity)).trans ?_
  have h1 : 0 ≤ 1+Real.log Z := by linarith [Real.log_nonneg hZ]
  have h2 : 1+Real.log Z ≤ Z := by linarith [Real.log_le_sub_one_of_pos (show 0 < Z by positivity)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1 h2 3)
    (by positivity : 0 ≤ Z)) (by positivity : 0 ≤ Z*A)).trans ?_
  unfold Z; exact le_of_eq (by ring)

lemma sieve_upper (hV : 2 ≤ V) {w : ℕ → ℝ} (hw : ∀ t, 0 ≤ w t)
    {A : ℝ} (ha : 0 ≤ A) (hf : Flat N V w A)
    (h : ∀ q ∈ S, q.Prime ∧ V < q ∧ q < N) :
    (∑ q ∈ S, w q) ≤ 2*N*A / Real.log V + (V:ℝ)^640 * A := by
  have hs : S ⊆ (range N).filter fun t => (modulus 1 V).Coprime t :=
    fun q hq => mem_filter.mpr ⟨mem_range.mpr (h q hq).2.2,coprime_big (h q hq).1 (h q hq).2.1⟩
  have he := sum_le_sum_of_subset_of_nonneg (f:=w) hs (fun _ _ _ => hw _)
  rw [sum_filter] at he
  exact he.trans ((SelbergSieve.selberg_bound_simple (sieve N hV hw A)).trans
    (add_le_add (main_sieve N hV hw ha) (err_sieve hV hw ha hf)))
end PrimeLS

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace PrimeLS
open OMA.TotientPrimePairs
open scoped ArithmeticFunction.omega
variable {X V N U d p q t i : ℕ} {S : Finset ℕ}

lemma sum_multiples (N : ℕ) (hd : 0 < d) (w : ℕ → ℝ) :
    (∑ t ∈ range N, if d ∣ t then w t else 0) =
      ∑ j ∈ range ((N+d-1)/d), w (d*j) := by
  rw [←sum_filter]
  symm
  apply sum_bij' (fun j _ => d*j) (fun t _ => t/d)
  · intro j hj
    have he := (Nat.le_div_iff_mul_le hd).mp (mem_range.mp hj)
    rw [Nat.succ_mul,mul_comm j] at he
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),dvd_mul_right ..⟩
  · intro t ht
    obtain ⟨h,h'⟩ := mem_filter.mp ht
    rw [mem_range] at h ⊢
    apply (Nat.le_div_iff_mul_le hd).mpr
    rw [Nat.succ_mul,mul_comm,Nat.mul_div_cancel' h']
    omega
  · exact fun j _ => Nat.mul_div_cancel_left _ hd
  · exact fun t ht => Nat.mul_div_cancel' (mem_filter.mp ht).2
  · exact fun _ _ => rfl

lemma sum_period {T : ℕ} (ht : 0 < T) {f : ℕ → ℝ}
    (hp : ∀ t, f (T+t) = f t) (h0 : ∑ t ∈ range T, f t = 0)
    {B : ℝ} (hb : 0 ≤ B) (h : ∀ t, |f t| ≤ B) (N : ℕ) :
    |∑ t ∈ range N, f t| ≤ T*B := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    rcases lt_or_ge N T with he|he
    · refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (s:=range N) (fun t _ => h t)).trans ?_)
      rw [sum_const,card_range,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr he.le) hb
    have := ih (N-T) (by omega)
    rwa [←Nat.add_sub_of_le he,sum_range_add,h0,zero_add,show (fun t => f (T+t)) = f by funext t;exact hp t]

lemma sum_const_part (N : ℕ) (hd : 0 < d) {A : ℝ} (ha : 0 ≤ A) :
    |(∑ t ∈ range N, if d ∣ t then A else 0) - (1/(d:ℝ))*((N:ℝ)*A)| ≤ A := by
  have h := modEq_card_roundoff N d 0 hd
  simp only [Nat.modEq_zero_iff_dvd] at h
  rw [←sum_filter,sum_const,nsmul_eq_mul,←mul_assoc,one_div,inv_mul_eq_div,←sub_mul,abs_mul,abs_of_nonneg ha]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right h ha

lemma range_zmod {T : ℕ} [NeZero T] (f : ZMod T → ℝ) :
    ∑ t ∈ range T, f t = ∑ x, f x := by
  apply sum_bij' (fun (t : ℕ) _ => (t:ZMod T)) (fun x _ => x.val)
  · exact fun _ _ => mem_univ _
  · exact fun x _ => mem_range.mpr (ZMod.val_lt x)
  · exact fun t ht => by rw [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp ht)]
  · exact fun x _ => ZMod.natCast_zmod_val x
  · exact fun _ _ => rfl

lemma range_crt {a b : ℕ} [NeZero a] [NeZero b] (h : a.Coprime b)
    (f : ZMod a → ℝ) (g : ZMod b → ℝ) :
    ∑ t ∈ range (a*b), f t * g t = (∑ x, f x)*(∑ y, g y) := by
  let e := ZMod.chineseRemainder h
  let F := fun z : ZMod a × ZMod b => f z.1 * g z.2
  have he := (range_zmod (F ∘ e)).trans (Equiv.sum_comp e.toEquiv F)
  have ht : (∑ z, F z) = (∑ x, f x)*(∑ y, g y) := by
    rw [Fintype.sum_prod_type,sum_mul]
    exact sum_congr rfl fun x _ => (mul_sum univ g (f x)).symm
  refine Eq.trans ?_ (he.trans ht)
  apply sum_congr rfl
  intro t _
  simp only [Function.comp_apply,map_natCast,F,Prod.fst_natCast,Prod.snd_natCast]
end PrimeLS
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace PrimeLS
open OMA.TotientPrimePairs
open scoped ArithmeticFunction.omega
variable {X V N U d p q t i : ℕ} {S : Finset ℕ}

structure Minor (V : ℕ) (A : ℝ) (f : ℕ → ℝ) : Prop where
  bounded : ∀ t, |f t| ≤ 2*(V:ℝ)*A
  cancel : ∀ d, ∃ T : ℕ, 0 < T ∧ T ≤ V^2 ∧
    (∀ t, f (d*(T+t)) = f (d*t)) ∧ ∑ t ∈ range T, f (d*t) = 0

lemma Minor.sum {A : ℝ} (ha : 0 ≤ A) {f : ℕ → ℝ} (h : Minor V A f) (hd : 0 < d)
    (N : ℕ) :
    |∑ t ∈ range N, if d ∣ t then f t else 0| ≤ 2*(V:ℝ)^3*A := by
  obtain ⟨T,ht,ht',hp,h0⟩ := h.cancel d
  rw [sum_multiples _ hd]
  refine (sum_period ht (f:=fun t => f (d*t)) hp h0 (by positivity : 0 ≤ 2*(V:ℝ)*A)
    (fun _ => h.bounded _) _).trans ?_
  have ht'' : (T:ℝ) ≤ (V:ℝ)^2 := by exact_mod_cast ht'
  linarith only [mul_le_mul_of_nonneg_right ht'' (by positivity : 0 ≤ (V:ℝ)*A)]

lemma reduce_minor {ι : Type*} (E : Finset ι) (f : ι → ℕ → ℝ)
    {A : ℝ} (ha : 0 ≤ A) (h : ∀ i ∈ E, Minor V A (f i)) (hd : 0 < d) (N : ℕ) :
    |∑ t ∈ range N, if d ∣ t then ∑ i ∈ E, f i t else 0| ≤ E.card*(2*(V:ℝ)^3*A) := by
  simp only [ite_sum_zero]
  rw [sum_comm]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun i hi => (h i hi).sum ha hd N)).trans ?_)
  rw [sum_const,nsmul_eq_mul]

lemma minor_flat {ι : Type*} {E : Finset ι} (hV : 2 ≤ V) (he : E.card ≤ V^2)
    {f : ι → ℕ → ℝ} {A : ℝ} (ha : 0 ≤ A) (h : ∀ i ∈ E, Minor V A (f i))
    {w : ℕ → ℝ} (hw : ∀ t, w t = A + ∑ i ∈ E, f i t) (N : ℕ) : Flat N V w A := by
  intro d hd
  have h1 := sum_const_part N hd ha
  have h2 := reduce_minor E f ha h hd N
  have h3 : (E.card:ℝ) ≤ (V:ℝ)^2 := by exact_mod_cast he
  have h4 : (2:ℝ) ≤ V := by exact_mod_cast hV
  have h5 := pow_le_pow_right₀ (show (1:ℝ) ≤ V by linarith) (by decide : 7 ≤ 128)
  have h6 : 1 + (V:ℝ)^5 * 2 ≤ (V:ℝ)^128 := by
    apply le_trans _ h5
    have ht : (1:ℝ) ≤ (V:ℝ)^5 := one_le_pow₀ (by linarith)
    linarith only [ht,mul_le_mul_of_nonneg_right (show (4:ℝ) ≤ (V:ℝ)^2 by nlinarith)
      (by positivity : 0 ≤ (V:ℝ)^5)]
  simp_rw [hw,ite_add_zero,sum_add_distrib]
  rw [add_sub_right_comm]
  refine (abs_add_le ..).trans ((add_le_add h1 h2).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right h6 ha,
    mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ (V:ℝ)^3*A)]
end PrimeLS

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace PrimeLS
open OMA.TotientPrimePairs
open scoped ArithmeticFunction.omega
variable {X V N U d p q t i : ℕ} {S : Finset ℕ}

structure Test (p : ℕ) (f : ZMod p → ℝ) (v : ℝ) : Prop where
  prime : p.Prime
  vanish : f 0 = 0
  nn : 0 ≤ v
  center : ∑ t ∈ range p, f t = 0
  moment : ∑ t ∈ range p, (f t)^2 = ((p:ℝ)-1)*v

lemma Test.centered {f : ZMod p → ℝ} {v : ℝ} (h : Test p f v) [NeZero p] :
    ∑ x, f x = 0 := (range_zmod f).symm.trans h.center

lemma Test.squares {f : ZMod p → ℝ} {v : ℝ} (h : Test p f v) [NeZero p] :
    ∑ x, (f x)^2 = ((p:ℝ)-1)*v := (range_zmod (fun x => (f x)^2)).symm.trans h.moment

lemma Test.bound {f : ZMod p → ℝ} {v : ℝ} (h : Test p f v) (x : ZMod p) :
    (f x)^2 ≤ (p:ℝ)*v := by
  letI : NeZero p := ⟨h.prime.ne_zero⟩
  have he := single_le_sum (s:=univ) (f:=fun x => (f x)^2) (fun _ _ => sq_nonneg _) (mem_univ x)
  exact he.trans ((h.squares).le.trans (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) h.nn))

lemma dilation [Fact p.Prime] {f : ZMod p → ℝ} (h0 : f 0 = 0)
    (h : ∑ x, f x = 0) (a : ZMod p) : ∑ x, f (a*x) = 0 := by
  by_cases he : a = 0
  · simp [he,h0]
  exact (Equiv.sum_comp (Equiv.mulLeft₀ a he) f).trans h

noncomputable def diagonal (f : ZMod p → ℝ) (v : ℝ) (x : ZMod p) : ℝ :=
  (f x)^2 + (if x = 0 then v else 0) - v

lemma Test.diag0 {f : ZMod p → ℝ} {v : ℝ} (h : Test p f v) : diagonal f v 0 = 0 := by
  simp [diagonal,h.vanish]

lemma Test.diag_mean [NeZero p] {f : ZMod p → ℝ} {v : ℝ} (h : Test p f v) :
    ∑ x, diagonal f v x = 0 := by
  unfold diagonal
  rw [sum_sub_distrib,sum_add_distrib,h.squares,sum_ite_eq',if_pos (mem_univ _),
    sum_const,nsmul_eq_mul,card_univ,ZMod.card]
  ring

lemma Test.diag_abs {f : ZMod p → ℝ} {v : ℝ} (h : Test p f v) (x : ZMod p) :
    |diagonal f v x| ≤ (p:ℝ)*v := by
  by_cases hx : x = 0
  · rw [hx,h.diag0,abs_zero];exact mul_nonneg (Nat.cast_nonneg _) h.nn
  rw [diagonal,if_neg hx,add_zero,abs_le]
  have hh := le_mul_of_one_le_left h.nn (Nat.one_le_cast.mpr h.prime.pos : (1:ℝ) ≤ p)
  constructor <;> linarith [h.nn,h.bound x,sq_nonneg (f x)]
end PrimeLS

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace PrimeLS
open OMA.TotientPrimePairs
open scoped ArithmeticFunction.omega
variable {X V N U d p q t i : ℕ} {S : Finset ℕ}

variable {f : ZMod p → ℝ} {g : ZMod q → ℝ} {v w A : ℝ}

lemma Test.diag_minor (h : Test p f v) (hp : p ≤ V) (hv : v ≤ A) :
    Minor V A (fun t => diagonal f v t) := by
  letI : Fact p.Prime := ⟨h.prime⟩
  refine ⟨fun t => (h.diag_abs t).trans ?_,?_⟩
  · exact mul_le_mul ((Nat.cast_le.mpr hp).trans (by linarith [Nat.cast_nonneg (α:=ℝ) V]))
      hv h.nn (by positivity)
  intro d
  refine ⟨p,h.prime.pos,hp.trans (Nat.le_self_pow (by decide) _),?_,?_⟩
  · intro t
    simp
  · simpa only [Nat.cast_mul] using (range_zmod
      (fun x : ZMod p => diagonal f v ((d:ZMod p)*x))).trans
        (dilation h.diag0 h.diag_mean d)

lemma Test.pair_minor (h : Test p f v) (h' : Test q g w) (hn : p ≠ q)
    (hp : p ≤ V) (hq : q ≤ V) (hv : v ≤ A) (hw : w ≤ A) :
    Minor V A (fun t => f t * g t) := by
  letI : Fact p.Prime := ⟨h.prime⟩
  letI : Fact q.Prime := ⟨h'.prime⟩
  constructor
  · intro t
    have he := (h.bound t).trans (mul_le_mul (Nat.cast_le.mpr hp) hv h.nn (by positivity))
    have he' := (h'.bound t).trans (mul_le_mul (Nat.cast_le.mpr hq) hw h'.nn (by positivity))
    rw [abs_le]
    constructor <;> linarith only [he,he',sq_nonneg (f t - g t),sq_nonneg (f t + g t),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) V) (h.nn.trans hv)]
  intro d
  refine ⟨p*q,Nat.mul_pos h.prime.pos h'.prime.pos,by rw [sq];exact Nat.mul_le_mul hp hq,?_,?_⟩
  · intro t
    simp
  · have ht := range_crt ((Nat.coprime_primes h.prime h'.prime).mpr hn)
      (fun x => f (d*x)) (fun y => g (d*y))
    rw [dilation h.vanish h.centered,zero_mul] at ht
    simpa only [Nat.cast_mul] using ht
end PrimeLS

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace PrimeLS
open OMA.TotientPrimePairs
open scoped ArithmeticFunction.omega
variable {X V N U d p q t i : ℕ} {S : Finset ℕ}

variable {f : (p : ℕ) → ZMod p → ℝ} {v : ℕ → ℝ}

def Family (S : Finset ℕ) (V : ℕ) (f : (p : ℕ) → ZMod p → ℝ) (v : ℕ → ℝ) : Prop :=
  ∀ p ∈ S, p ≤ V ∧ Test p (f p) (v p)

noncomputable def term (f : (p : ℕ) → ZMod p → ℝ) (v : ℕ → ℝ) (a : ℕ × ℕ) (t : ℕ) :=
  if a.1 = a.2 then diagonal (f a.1) (v a.1) t else f a.1 t * f a.2 t

lemma Family.mono (h : Family S V f v) (hu : V ≤ U) : Family S U f v :=
  fun p hp => ⟨(h p hp).1.trans hu,(h p hp).2⟩

lemma Family.nn (h : Family S V f v) : 0 ≤ ∑ p ∈ S, v p :=
  sum_nonneg fun p hp => (h p hp).2.nn

lemma Family.le (h : Family S V f v) (hp : p ∈ S) : v p ≤ ∑ q ∈ S, v q :=
  single_le_sum (f:=v) (fun q hq => (h q hq).2.nn) hp

lemma Family.term_minor (h : Family S V f v) (a : ℕ × ℕ) (ha : a ∈ S ×ˢ S) :
    Minor V (∑ p ∈ S, v p) (term f v a) := by
  rcases a with ⟨p,q⟩
  obtain ⟨hp,hq⟩ := mem_product.mp ha
  obtain ⟨hp',ht⟩ := h p hp
  obtain ⟨hq',ht'⟩ := h q hq
  by_cases he : p = q
  unfold term
  · subst q
    simpa only [term,if_true] using ht.diag_minor hp' (h.le hp)
  unfold term
  simpa only [term,if_neg he] using ht.pair_minor ht' he hp' hq' (h.le hp) (h.le hq)

lemma Family.card (h : Family S V f v) : (S ×ˢ S).card ≤ V^2 := by
  have hs : S ⊆ Icc 1 V := fun p hp => mem_Icc.mpr ⟨(h p hp).2.prime.pos,(h p hp).1⟩
  have hc := card_le_card hs
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hc
  rw [card_product,sq];exact Nat.mul_le_mul hc hc

noncomputable def weight (S : Finset ℕ) (f : (p : ℕ) → ZMod p → ℝ) (v : ℕ → ℝ) (t : ℕ) :=
  (∑ p ∈ S, f p t)^2 + ∑ p ∈ S, if (t:ZMod p) = 0 then v p else 0

lemma weight_expand (S : Finset ℕ) (f : (p : ℕ) → ZMod p → ℝ) (v : ℕ → ℝ) (t : ℕ) :
    weight S f v t = (∑ p ∈ S, v p) + ∑ a ∈ S ×ˢ S, term f v a t := by
  have ht (p q : ℕ) : term f v (p,q) t = f p t * f q t +
      if p=q then ((if (t:ZMod p) = 0 then v p else 0) - v p) else 0 := by
    by_cases he : p=q
    · subst q; simp only [term,if_true,diagonal,sq];ring
    simp [term,he]
  rw [weight,sq,sum_mul_sum,sum_product]
  simp_rw [ht,sum_add_distrib,sum_ite_eq]
  rw [sum_ite_of_true (p:=fun x => x ∈ S) (by exact fun _ h => h),sum_sub_distrib]
  ring
end PrimeLS

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace PrimeLS
open OMA.TotientPrimePairs
open scoped ArithmeticFunction.omega
variable {X V N U d p q t i : ℕ} {S : Finset ℕ}

variable {f : (p : ℕ) → ZMod p → ℝ} {v : ℕ → ℝ}

lemma Family.weight_le (h : Family S V f v) (t : ℕ) :
    (∑ p ∈ S, f p t)^2 ≤ weight S f v t := by
  apply le_add_of_nonneg_right
  exact sum_nonneg fun p hp => by split <;> first | exact (h p hp).2.nn | exact le_rfl

lemma Family.flat (h : Family S V f v) (hv : 2 ≤ V) (N : ℕ) :
    Flat N V (weight S f v) (∑ p ∈ S, v p) :=
  minor_flat hv h.card h.nn h.term_minor (weight_expand S f v) N

lemma Family.sieve (h : Family S V f v) (hv : 2 ≤ V)
    {T : Finset ℕ} (ht : ∀ q ∈ T, q.Prime ∧ V < q ∧ q < N) :
    (∑ q ∈ T, (∑ p ∈ S, f p q)^2) ≤
      2*N*(∑ p ∈ S, v p) / Real.log V + (V:ℝ)^640 * (∑ p ∈ S, v p) :=
  (sum_le_sum fun _ _ => h.weight_le _).trans (sieve_upper hv
    (fun t => (sq_nonneg _).trans (h.weight_le t)) h.nn (h.flat hv N) ht)

set_option maxRecDepth 5000 in
lemma Family.band (h : Family S (2^i) f v) (hi : 0 < i)
    {T : Finset ℕ} (ht : ∀ q ∈ T, q.Prime ∧ bandBase^i ≤ q ∧ q < bandBase^(i+1)) :
    ((i:ℝ)+1)*(∑ q ∈ T, (∑ p ∈ S, f p q)^2) ≤
      9 * (↑(bandBase^(i+1):ℕ):ℝ) * ∑ p ∈ S, v p := by
  let A := ∑ p ∈ S, v p
  have ha : 0 ≤ A := h.nn
  let N := bandBase^(i+1)
  let V := 2^i
  have hv : 2 ≤ V := Nat.le_self_pow hi.ne' _
  have hv' : 0 < Real.log V := Real.log_pos (by exact_mod_cast hv)
  have he : V < bandBase^i :=
    Nat.pow_lt_pow_left (show 2 < bandBase by unfold bandBase; decide) hi.ne'
  have hu := h.sieve hv (N:=N) (T:=T) (fun q hq =>
    ⟨(ht q hq).1,he.trans_le (ht q hq).2.1,(ht q hq).2.2⟩)
  have hl : (i+1:ℝ) ≤ 4 * Real.log V := by
    rw [show V = 2^i by rfl,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
    nlinarith [Real.log_two_gt_d9,show (1:ℝ) ≤ i by exact_mod_cast hi]
  have hh := mul_le_mul_of_nonneg_right hl (by positivity :
    0 ≤ 2 * (N:ℝ) * A / Real.log V)
  rw [mul_assoc 4,mul_div_cancel₀ _ hv'.ne'] at hh
  have herr : (i+1:ℝ) * (V:ℝ)^640 ≤ N := band_err i
  apply (mul_le_mul_of_nonneg_left hu (by positivity : (0:ℝ) ≤ i+1)).trans
  change ((i:ℝ)+1)*(2*N*A/Real.log V + (V:ℝ)^640*A) ≤ 9*N*A
  linarith only [hh,mul_le_mul_of_nonneg_right herr ha]

end PrimeLS

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace PrimeLS
open OMA.TotientPrimePairs
open scoped ArithmeticFunction.omega
variable {X V N U d p q t i : ℕ} {S : Finset ℕ}

variable {f : (p : ℕ) → ZMod p → ℝ} {v : ℕ → ℝ}

set_option maxRecDepth 5000 in
lemma large_band (hv : 2 ≤ V) (hu : V^2000 < q) (he : Nat.log bandBase q = i) :
    0 < i ∧ V ≤ 2^i ∧ bandBase^i ≤ q ∧ q < bandBase^(i+1) := by
  subst i
  have hb : 1 < bandBase := base_ge
  have ht : bandBase^1 ≤ q := by
    rw [pow_one,bandBase]
    exact le_trans (Nat.pow_le_pow_left hv _) ((Nat.pow_le_pow_right (show 0 < V by omega)
      (by decide : 1000 ≤ 2000)).trans hu.le)
  have hi := Nat.le_log_of_pow_le hb ht
  have hh := Nat.lt_pow_succ_log_self hb q
  refine ⟨hi,?_,Nat.pow_log_le_self _ (by omega),hh⟩
  by_contra! h
  have h' := Nat.pow_le_pow_left h.le 2000
  rw [←pow_mul] at h'
  have he' : bandBase^(Nat.log bandBase q + 1) ≤ V^2000 := by
    refine le_trans ?_ h'
    rw [show bandBase = 2^1000 by rfl,←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (show 1000*(Nat.log bandBase q+1) ≤ Nat.log bandBase q*2000 by omega)
  exact (hu.trans hh).not_ge he'

set_option maxRecDepth 5000 in
lemma Family.block (h : Family S V f v) (hv : 2 ≤ V) {T : Finset ℕ}
    (ht : ∀ q ∈ T, q.Prime ∧ V^2000 < q ∧ Nat.log bandBase q = i) :
    (∑ q ∈ T, (∑ p ∈ S, f p q)^2 / q) ≤
      9 * bandBase * (∑ p ∈ S, v p) * (↑(i+1:ℕ):ℝ)⁻¹ := by
  have ha := h.nn
  have hb := base_ge
  have hb0 : (0:ℝ) < bandBase := Nat.cast_pos.mpr (by omega)
  rcases T.eq_empty_or_nonempty with he|⟨a,ha'⟩
  · rw [he,sum_empty];positivity
  have hc (q) (hq : q ∈ T) := large_band hv (ht q hq).2.1 (ht q hq).2.2
  have hs := (h.mono (hc a ha').2.1).band (hc a ha').1 (T:=T)
    (fun q hq => ⟨(ht q hq).1,(hc q hq).2.2⟩)
  refine le_trans (b:=∑ q ∈ T, (∑ p ∈ S, f p q)^2/(bandBase:ℝ)^i)
    (sum_le_sum (fun q hq => div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (by exact_mod_cast (hc q hq).2.2.1))) ?_
  rw [←sum_div,Nat.cast_add_one]
  rw [Nat.cast_pow,pow_succ] at hs
  field_simp
  linarith only [hs]
end PrimeLS

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace PrimeLS
open OMA.TotientPrimePairs
open scoped ArithmeticFunction.omega
variable {X V N U d p q t i : ℕ} {S : Finset ℕ}

variable {f : (p : ℕ) → ZMod p → ℝ} {v : ℕ → ℝ}
noncomputable def cost (X : ℕ) :=
  9*(bandBase:ℝ) * (1 + Real.log ((Nat.log bandBase X+1:ℕ):ℝ))
def Marks (V X : ℕ) (T : Finset ℕ) := ∀ q ∈ T, q.Prime ∧ V^2000 < q ∧ q ≤ X

set_option maxRecDepth 5000 in
theorem Family.dual (h : Family S V f v) (hv : 2 ≤ V)
    {T : Finset ℕ} (ht : Marks V X T) :
    (∑ q ∈ T, (∑ p ∈ S, f p q)^2 / q) ≤ cost X * ∑ p ∈ S, v p := by
  let I := Icc 1 (Nat.log bandBase X+1)
  let j := fun q => Nat.log bandBase q+1
  have hm (q : ℕ) (hq : q ∈ T) : j q ∈ I :=
    mem_Icc.mpr ⟨Nat.succ_pos _,Nat.succ_le_succ (Nat.log_mono_right (ht q hq).2.2)⟩
  have hh := sum_fiberwise_of_maps_to (g:=j) hm (fun q => (∑ p ∈ S, f p q)^2 / q)
  rw [←hh,cost,mul_right_comm]
  have ha := h.nn
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (inv_interval (Nat.log bandBase X+1)) (by positivity))
  rw [mul_sum]
  refine sum_le_sum (s:=I) ?_
  rintro (_|i) hi
  · have := (mem_Icc.mp hi).1; omega
  apply h.block hv
  intro q hq
  obtain ⟨hq,he⟩ := mem_filter.mp hq
  exact ⟨(ht q hq).1,(ht q hq).2.1,Nat.succ.inj he⟩

lemma cost_nn (X : ℕ) : 0 ≤ cost X :=
  mul_nonneg (by positivity) (add_nonneg zero_le_one (log_nat_nonneg _))

lemma Marks.nonzero {T : Finset ℕ} (ht : Marks V X T) (hp : p.Prime)
    (hv : p ≤ V) {q : ℕ} (hq : q ∈ T) : (q:ZMod p) ≠ 0 := by
  have hq' := ht q hq
  have hlt := (hv.trans (Nat.le_self_pow (by decide : 2000 ≠ 0) V)).trans_lt hq'.2.1
  intro h0
  exact hlt.ne ((Nat.prime_dvd_prime_iff_eq hp hq'.1).mp ((ZMod.natCast_eq_zero_iff ..).mp h0))
end PrimeLS

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace PrimeLS
open OMA.TotientPrimePairs
open scoped ArithmeticFunction.omega
variable {X V N U d p q t i : ℕ} {S : Finset ℕ}

variable {T : Finset ℕ}
noncomputable def atClass (T : Finset ℕ) (p : ℕ) (x : ZMod p) :=
  ∑ q ∈ T, if (q:ZMod p) = x then 1/(q:ℝ) else 0

noncomputable def delta (T : Finset ℕ) (p : ℕ) (x : ZMod p) :=
  if x = 0 then 0 else ((p:ℝ)-1)*atClass T p x - mass T

noncomputable def energy (T : Finset ℕ) (p : ℕ) :=
  ∑ q ∈ T, delta T p q / q

lemma atClass_sum (T : Finset ℕ) (p : ℕ) [NeZero p] :
    ∑ x, atClass T p x = mass T := by
  unfold atClass
  rw [sum_comm]
  simp [mass]

lemma atClass_pair (T : Finset ℕ) (p : ℕ) [NeZero p] (g : ZMod p → ℝ) :
    ∑ x, g x * atClass T p x = ∑ q ∈ T, g q / q := by
  unfold atClass
  simp_rw [mul_sum]
  rw [sum_comm]
  simp [mul_ite,div_eq_mul_inv]

lemma atClass_zero (ht : Marks V X T) (hp : p.Prime) (hv : p ≤ V) :
    atClass T p 0 = 0 :=
  sum_eq_zero fun _ hq => if_neg (ht.nonzero hp hv hq)

lemma delta_zero (T : Finset ℕ) (p : ℕ) : delta T p 0 = 0 := if_pos rfl

lemma delta_sum [NeZero p] (ht : Marks V X T) (hp : p.Prime) (hv : p ≤ V) :
    ∑ x, delta T p x = 0 := by
  have he (x : ZMod p) : delta T p x =
      ((p:ℝ)-1)*atClass T p x - mass T + (if x = 0 then mass T else 0) := by
    by_cases hx : x = 0
    · subst x; simp [delta,atClass_zero ht hp hv]
    simp [delta,hx]
  simp_rw [he]
  rw [sum_add_distrib,sum_sub_distrib,←mul_sum,atClass_sum,sum_const,nsmul_eq_mul,
    card_univ,ZMod.card,sum_ite_eq',if_pos (mem_univ _)]
  ring

lemma delta_square [NeZero p] (ht : Marks V X T) (hp : p.Prime) (hv : p ≤ V) :
    ∑ x, (delta T p x)^2 = ((p:ℝ)-1) * energy T p := by
  have he (x : ZMod p) : (delta T p x)^2 =
      ((p:ℝ)-1)*(delta T p x * atClass T p x) - delta T p x * mass T := by
    unfold delta;split <;> ring
  simp_rw [he]
  rw [sum_sub_distrib,←mul_sum,←sum_mul,delta_sum ht hp hv,zero_mul,sub_zero,atClass_pair]
  rfl
end PrimeLS

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace PrimeLS
open OMA.TotientPrimePairs
open scoped ArithmeticFunction.omega
variable {X V N U d p q t i : ℕ} {S : Finset ℕ}

variable {T : Finset ℕ}

lemma energy_test (ht : Marks V X T) (hp : p.Prime) (hv : p ≤ V) :
    Test p (delta T p) (energy T p) := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  have hs := delta_square ht hp hv
  refine ⟨hp,delta_zero ..,?_,(range_zmod _).trans (delta_sum ht hp hv),
    (range_zmod (fun x => (delta T p x)^2)).trans hs⟩
  have hh : 0 < (p:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hp.one_lt)
  apply nonneg_of_mul_nonneg_right _ hh
  rw [←hs]
  exact sum_nonneg fun _ _ => sq_nonneg _

lemma energy_family (ht : Marks V X T) (hs : S ⊆ Nat.primesLE V) :
    Family S V (delta T) (energy T) := by
  intro p hp
  obtain ⟨hv,hp⟩ := Nat.mem_primesLE.mp (hs hp)
  exact ⟨hv,energy_test ht hp hv⟩

lemma energy_sum (T S : Finset ℕ) :
    ∑ q ∈ T, (∑ p ∈ S, delta T p q) / q = ∑ p ∈ S, energy T p := by
  unfold energy
  simp_rw [sum_div]
  rw [sum_comm]

lemma cost_pos (X : ℕ) : 0 < cost X :=
  mul_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr (by have := base_ge;omega)))
    (add_pos_of_pos_of_nonneg zero_lt_one (log_nat_nonneg _))

lemma consume (T : Finset ℕ) (f : ℕ → ℝ) (C : ℝ) :
    2*C*(∑ q ∈ T, f q/q) ≤ (∑ q ∈ T, (f q)^2/q) + C^2 * mass T := by
  rw [mass,mul_sum,mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro q _
  rw [←mul_div_assoc,←mul_div_assoc,←add_div]
  exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (C-f q)]) (by positivity)

theorem large_sieve (hv : 2 ≤ V) (ht : Marks V X T) (hs : S ⊆ Nat.primesLE V) :
    (∑ p ∈ S, energy T p) ≤ cost X * mass T := by
  have h1 := (energy_family ht hs).dual hv ht
  have h2 := consume T (fun q => ∑ p ∈ S, delta T p q) (cost X)
  rw [energy_sum] at h2
  apply le_of_mul_le_mul_left _ (cost_pos X)
  linarith only [h1,h2]
end PrimeLS

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace PrimeLS
open OMA.TotientPrimePairs
open scoped ArithmeticFunction.omega
variable {X V N U d p q t i : ℕ} {S : Finset ℕ}

variable {α β : Type*} [Fintype β] {E : Finset α} {proj : α → β}

lemma proj_square (h : Set.InjOn proj E) (f : β → ℝ) :
    (∑ a ∈ E, (f (proj a))^2) ≤ ∑ x, (f x)^2 := by
  rw [←sum_image (f:=fun x => (f x)^2) h]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)

lemma ab_abs (a b : ℝ) : |a*b| ≤ a^2 + b^2 := by
  rw [abs_le]
  constructor <;> linarith [sq_nonneg a,sq_nonneg b,sq_nonneg (a+b),sq_nonneg (a-b)]

lemma proj_sum (h : Set.InjOn proj E) (hc : Fintype.card β ≤ E.card + 3)
    {f : β → ℝ} (hf : ∑ x, f x = 0) (b : ℝ) :
    |∑ a ∈ E, b*f (proj a)| ≤ 3*b^2 + ∑ x, (f x)^2 := by
  let D := univ \ E.image proj
  have hd : D.card ≤ 3 := by
    unfold D;rw [card_sdiff_of_subset (subset_univ _),card_univ,card_image_of_injOn h];omega
  have ht : (∑ x ∈ D, b*f x) + (∑ a ∈ E, b*f (proj a)) = 0 := by
    have he := sum_sdiff (f:=fun x => b*f x) (subset_univ (E.image proj))
    rw [sum_image h,←mul_sum univ f b,hf,mul_zero] at he
    exact he
  rw [show (∑ a ∈ E, b*f (proj a)) = -(∑ x ∈ D, b*f x) by linarith,abs_neg]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun _ _ => ab_abs b _).trans ?_)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (sq_nonneg _))
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _))
end PrimeLS

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace PrimeLS
open OMA.TotientPrimePairs
open scoped ArithmeticFunction.omega
variable {X V N U d p q t i : ℕ} {S : Finset ℕ}

variable {α : Type*} [Fintype α] {E : Finset (α × α)}

lemma proj_cross (h : Set.InjOn (@Prod.fst α α) E) (h' : Set.InjOn (@Prod.snd α α) E) (f g : α → ℝ) :
    |∑ a ∈ E, f a.1 * g a.2| ≤ (∑ x, (f x)^2) + ∑ y, (g y)^2 := by
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun a _ => ab_abs (f a.1) (g a.2))).trans ?_)
  rw [sum_add_distrib]
  exact add_le_add (proj_square h f) (proj_square h' g)

lemma proj_weights (h : Set.InjOn (@Prod.fst α α) E) (h' : Set.InjOn (@Prod.snd α α) E)
    (hc : Fintype.card α ≤ E.card + 3)
    {f g : α → ℝ} (hf : ∑ x, f x = 0) (hg : ∑ x, g x = 0) (a b : ℝ) :
    |(∑ z ∈ E, (a + f z.1)*(b + g z.2)) - E.card * (a*b)| ≤
      2*((∑ x, (f x)^2)+(∑ y, (g y)^2)) + 3*(a^2+b^2) := by
  have ht (z : α × α) : (a+f z.1)*(b+g z.2) =
      a*b + (b*f z.1+a*g z.2) + f z.1*g z.2 := by ring
  simp_rw [ht,sum_add_distrib,sum_const,nsmul_eq_mul]
  rw [add_assoc,add_sub_cancel_left]
  refine (abs_add_le ..).trans ((add_le_add (abs_add_le ..) le_rfl).trans ?_)
  linarith only [proj_sum h hc hf b,proj_sum h' hc hg a,proj_cross h h' f g]

lemma proj_offset (h : Set.InjOn (@Prod.fst α α) E) (hc : Fintype.card α ≤ E.card + 3)
    (a b : ℝ) :
    |E.card*(a*b) - ((Fintype.card α:ℝ)-1)*(a*b)| ≤ 3*(a^2+b^2) := by
  have hu := card_le_univ (E.image Prod.fst)
  rw [card_image_of_injOn h] at hu
  rw [←sub_mul,abs_mul]
  apply mul_le_mul _ (ab_abs a b) (abs_nonneg _) (by norm_num)
  rw [abs_le]
  have h1 := Nat.cast_le (α:=ℝ) |>.mpr hc
  push_cast at h1
  constructor <;> linarith [Nat.cast_le (α:=ℝ) |>.mpr hu]
end PrimeLS

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace PrimeLS
open OMA.TotientPrimePairs
open scoped ArithmeticFunction.omega
variable {X V N U d p q t i : ℕ} {S : Finset ℕ}

variable {T R : Finset ℕ} {E : Finset (ZMod p × ZMod p)}

structure Matching (p : ℕ) (E : Finset (ZMod p × ZMod p)) : Prop where
  left : Set.InjOn (@Prod.fst (ZMod p) (ZMod p)) E
  right : Set.InjOn (@Prod.snd (ZMod p) (ZMod p)) E
  many : p ≤ E.card + 3
  valid : ∀ z ∈ E, z.1 ≠ 0 ∧ z.2 ≠ 0

noncomputable def jointMass (T R : Finset ℕ) (p : ℕ) (E : Finset (ZMod p × ZMod p)) : ℝ :=
  ∑ z ∈ E, atClass T p z.1 * atClass R p z.2

lemma Matching.expand (h : Matching p E) (T R : Finset ℕ) :
    ((p:ℝ)-1)^2 * jointMass T R p E =
      ∑ z ∈ E, (mass T + delta T p z.1)*(mass R + delta R p z.2) := by
  rw [jointMass,mul_sum]
  apply sum_congr rfl
  intro z hz
  simp only [delta,if_neg (h.valid z hz).1,if_neg (h.valid z hz).2]
  ring

lemma Matching.local_est (h : Matching p E) (hp : p.Prime) (hv : p ≤ V)
    (ht : Marks V X T) (hr : Marks V X R) :
    |((p:ℝ)-1)^2 * jointMass T R p E - ((p:ℝ)-1)*(mass T*mass R)| ≤
      2*((p:ℝ)-1)*(energy T p+energy R p) + 6*((mass T)^2+(mass R)^2) := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  have hc : Fintype.card (ZMod p) ≤ E.card + 3 := by rw [ZMod.card];exact h.many
  have hh := proj_weights h.left h.right hc (delta_sum ht hp hv) (delta_sum hr hp hv)
    (mass T) (mass R)
  rw [delta_square ht hp hv,delta_square hr hp hv] at hh
  have he := proj_offset h.left hc (mass T) (mass R)
  rw [ZMod.card] at he
  rw [h.expand]
  exact (abs_sub_le _ (E.card*(mass T*mass R)) _).trans ((add_le_add hh he).trans
    (le_of_eq (by ring)))

end PrimeLS

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace PrimeLS
open OMA.TotientPrimePairs
open scoped ArithmeticFunction.omega
variable {X V N U d p q t i : ℕ} {S : Finset ℕ}

variable {Z : ℕ} {T R : Finset ℕ} {E : Finset (ZMod p × ZMod p)}
lemma match_calc {P E A B Z : ℝ} (hp : 2 ≤ P) (hz : 0 < Z) (hh : Z ≤ P-1)
    (he : 0 ≤ E) (hb : 0 ≤ B) {J : ℝ}
    (h : |(P-1)^2*J - (P-1)*A| ≤ 2*(P-1)*E + 6*B) :
    |J - A/(P-1)| ≤ (2/Z)*E + 12*B * (1/(P*(P-1))) := by
  have hl : 0 < P-1 := by linarith
  have hp0 : 0 < P := by linarith
  have ht : |J-A/(P-1)| ≤ 2/(P-1)*E + 6*B/(P-1)^2 := by
    apply le_of_mul_le_mul_left _ (pow_pos hl 2)
    rw [←abs_of_pos (pow_pos hl 2),←abs_mul,abs_of_pos (pow_pos hl 2),mul_sub,
      show (P-1)^2*(A/(P-1)) = (P-1)*A by field_simp]
    exact h.trans (le_of_eq (by field_simp))
  refine ht.trans (add_le_add (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left (by norm_num) hz hh) he) ?_)
  field_simp
  nlinarith

lemma Matching.bound (h : Matching p E) (hp : p.Prime) (hv : p ≤ V)
    (hz : 0 < Z) (hzp : Z < p) (ht : Marks V X T) (hr : Marks V X R) :
    |jointMass T R p E - (mass T*mass R)/((p:ℝ)-1)| ≤
      (2/(Z:ℝ))*(energy T p+energy R p) +
        12*((mass T)^2+(mass R)^2) * (1/((p:ℝ)*↑(p-1:ℕ))) := by
  rw [Nat.cast_sub hp.pos,Nat.cast_one]
  exact match_calc (by exact_mod_cast hp.two_le) (by positivity)
    (le_sub_iff_add_le.mpr (by exact_mod_cast hzp)) (add_nonneg (energy_test ht hp hv).nn
      (energy_test hr hp hv).nn) (by positivity) (h.local_est hp hv ht hr)
end PrimeLS

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace PrimeLS
open OMA.TotientPrimePairs
open scoped ArithmeticFunction.omega
variable {X V N U d p q t i : ℕ} {S : Finset ℕ}

variable {Z : ℕ} {T R : Finset ℕ}
noncomputable def pairBound (X Z : ℕ) (a b : ℝ) :=
  (2 * cost X * (a+b) + 12*(a^2+b^2))/(Z:ℝ)

theorem match_sum (hv : 2 ≤ V) (hz : 0 < Z) (ht : Marks V X T) (hr : Marks V X R)
    (hs : S ⊆ abovePrimes V Z)
    (E : (p : ℕ) → Finset (ZMod p × ZMod p)) (he : ∀ p ∈ S, Matching p (E p)) :
    (∑ p ∈ S, |jointMass T R p (E p) - (mass T*mass R)/((p:ℝ)-1)|) ≤
      pairBound X Z (mass T) (mass R) := by
  have hle := hs.trans (show abovePrimes V Z ⊆ Nat.primesLE V from filter_subset ..)
  have h1 := large_sieve hv ht hle
  have h2 := large_sieve hv hr hle
  have h3 := (sum_le_sum_of_subset_of_nonneg (f:=fun (p : ℕ) => 1/((p:ℝ)*↑(p-1:ℕ)))
    hs (fun _ _ _ => by positivity)).trans (abovePrimes_sum V hz)
  refine (sum_le_sum (s:=S) (fun p hp => (he p hp).bound (Nat.mem_primesLE.mp (hle hp)).2
    (Nat.mem_primesLE.mp (hle hp)).1 hz (mem_filter.mp (hs hp)).2 ht hr)).trans ?_
  rw [sum_add_distrib,←mul_sum,←mul_sum,sum_add_distrib]
  refine (add_le_add (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity))
    (mul_le_mul_of_nonneg_left h3 (by positivity))).trans ?_
  unfold pairBound; exact le_of_eq (by ring)

end PrimeLS

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace PrimeLS
open OMA.TotientPrimePairs
open scoped ArithmeticFunction.omega
variable {X V N U d p q t i : ℕ} {S : Finset ℕ}

open TwoResidues
variable {m h : ℕ}

noncomputable def roots (m h p : ℕ) : Finset (ZMod p × ZMod p) :=
  if hp : p.Prime then
    letI : Fact p.Prime := ⟨hp⟩
    zeros (m:ZMod p) (h:ZMod p)
  else ∅

lemma roots_eq [Fact p.Prime] (m h : ℕ) :
    roots m h p = zeros (m:ZMod p) (h:ZMod p) := dif_pos (Fact.out : p.Prime)

lemma unique [Fact p.Prime] {a b x y z : ZMod p}
    (ha : a ≠ 0) (hx : x ≠ 0)
    (hy : output a b x y = 0) (hz : output a b x z = 0) : y = z := by
  unfold output at hy hz
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show a*x*(y-z) = 0 by
    linear_combination (1-z)*hy + (y-1)*hz)).resolve_left
  exact mul_ne_zero ha hx

lemma swap_output [Fact p.Prime] (a b x y : ZMod p) :
    output a b x y = output a b y x := by unfold output;ring

lemma roots_match (hp : p.Prime) (hm : ¬p ∣ m) (hh : ¬p ∣ h) :
    Matching p (roots m h p) := by
  letI : Fact p.Prime := ⟨hp⟩
  rw [roots_eq]
  have hm' : (m:ZMod p) ≠ 0 := fun he => hm ((ZMod.natCast_eq_zero_iff ..).mp he)
  have hh' : (h:ZMod p) ≠ 0 := fun he => hh ((ZMod.natCast_eq_zero_iff ..).mp he)
  have hv (z : ZMod p × ZMod p) (hz : z ∈ zeros (m:ZMod p) (h:ZMod p)) :
      z.1 ≠ 0 ∧ z.2 ≠ 0 := by
    obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp hz).1
    exact ⟨(mem_units.mp hx).1,(mem_units.mp hy).1⟩
  refine ⟨?_,?_,by have := zero_card hm' hh'; omega,hv⟩
  · intro z hz w hw he
    have h1 := (mem_filter.mp hz).2
    have h2 := (mem_filter.mp hw).2
    rw [←he] at h2
    exact Prod.ext he (unique hm' (hv _ hz).1 h1 h2)
  · intro z hz w hw he
    have h1 := (mem_filter.mp hz).2
    have h2 := (mem_filter.mp hw).2
    rw [←he] at h2
    rw [swap_output] at h1 h2
    exact Prod.ext (unique hm' (hv _ hz).2 h1 h2) he

end PrimeLS

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace PrimeLS
open OMA.TotientPrimePairs
open scoped ArithmeticFunction.omega
variable {X V N U d p q t i : ℕ} {S : Finset ℕ}

variable {T R : Finset ℕ}
noncomputable def pairs (T R : Finset ℕ) (P : ℕ → ℕ → Prop) :=
  ∑ q ∈ T, ∑ r ∈ R, if P q r then 1/(q:ℝ) * (1/(r:ℝ)) else 0

lemma joint_expand (T R : Finset ℕ) (p : ℕ) (E : Finset (ZMod p × ZMod p)) :
    jointMass T R p E = pairs T R (fun q r => ((q:ZMod p),(r:ZMod p)) ∈ E) := by
  unfold jointMass atClass pairs
  simp_rw [sum_mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro q hq
  rw [sum_comm]
  apply sum_congr rfl
  intro r hr
  have he (z : ZMod p × ZMod p) :
      (if (q:ZMod p) = z.1 then 1/(q:ℝ) else 0) *
      (if (r:ZMod p) = z.2 then 1/(r:ℝ) else 0) =
       if ((q:ZMod p),(r:ZMod p)) = z then 1/(q:ℝ) * (1/(r:ℝ)) else 0 := by
    rcases z with ⟨x,y⟩
    simp only [Prod.mk.injEq]
    by_cases hx : (q:ZMod p) = x <;> by_cases hy : (r:ZMod p) = y <;> simp [hx,hy]
  simp_rw [he,sum_ite_eq]
  split <;> simp_all

lemma pairs_congr {P Q : ℕ → ℕ → Prop}
    (h : ∀ q ∈ T, ∀ r ∈ R, P q r ↔ Q q r) : pairs T R P = pairs T R Q := by
  apply sum_congr rfl
  intro q hq
  apply sum_congr rfl
  intro r hr
  simp only [h q hq r hr]

lemma roots_iff {m h r : ℕ} (hp : p.Prime) (hm : ¬p ∣ m) (hq : 0 < q) (hr : 0 < r)
    (hu : (q:ZMod p) ≠ 0) (hw : (r:ZMod p) ≠ 0) :
    ((q:ZMod p),(r:ZMod p)) ∈ roots m h p ↔ m*q*r ≡ h*(q-1)*(r-1) [MOD p] := by
  letI : Fact p.Prime := ⟨hp⟩
  have hm' : (m:ZMod p) ≠ 0 := fun he => hm ((ZMod.natCast_eq_zero_iff ..).mp he)
  rw [roots_eq,TwoResidues.zeros,mem_filter,mem_product,TwoResidues.mem_units,TwoResidues.mem_units,
    ←ZMod.natCast_eq_natCast_iff,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,
    Nat.cast_sub hq,Nat.cast_sub hr,Nat.cast_one,TwoResidues.output,sub_eq_zero]
  refine ⟨And.right,fun he => ⟨⟨⟨hu,?_⟩,hw,?_⟩,he⟩⟩
  · intro hq1; dsimp only at hq1; rw [hq1] at he; simp [hm',hw] at he
  · intro hr1; dsimp only at hr1; rw [hr1] at he; simp [hm',hu] at he
end PrimeLS

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace PrimeLS
open OMA.TotientPrimePairs
open scoped ArithmeticFunction.omega
variable {X V N U d p q t i : ℕ} {S : Finset ℕ}

variable {T R : Finset ℕ} {m h Z : ℕ}
noncomputable def twisted (T R : Finset ℕ) (m h p : ℕ) :=
  pairs T R (fun q r => m*q*r ≡ h*(q-1)*(r-1) [MOD p])

lemma joint_twisted (ht : Marks V X T) (hr : Marks V X R)
    (hp : p.Prime) (hv : p ≤ V) (hm : ¬p ∣ m) (h : ℕ) :
    jointMass T R p (roots m h p) = twisted T R m h p := by
  rw [joint_expand]
  exact pairs_congr fun q hq r hrr => roots_iff hp hm (ht q hq).1.pos (hr r hrr).1.pos
    (ht.nonzero hp hv hq) (hr.nonzero hp hv hrr)

end PrimeLS

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace PrimeLS
open OMA.TotientPrimePairs
open scoped ArithmeticFunction.omega
variable {X V N U d p q t i : ℕ} {S : Finset ℕ}

variable {x y a b : ℕ}

lemma mob_ico (hx : 0 < x) (hu : x ≤ X) :
    (∑ b ∈ Icc 1 X, if b ∣ x then (moebius b:ℝ) else 0) = if x=1 then 1 else 0 := by
  have he : (Icc 1 X).filter (· ∣ x) = x.divisors := by
    ext b
    rw [mem_filter,mem_Icc,Nat.mem_divisors]
    exact ⟨fun h => ⟨h.2,hx.ne'⟩,fun h =>
      ⟨⟨Nat.pos_of_dvd_of_pos h.1 hx,(Nat.le_of_dvd hx h.1).trans hu⟩,h.1⟩⟩
  rw [←sum_filter,he]
  simp only [←ArithmeticFunction.intCoe_apply,←ArithmeticFunction.coe_mul_zeta_apply,
    coe_moebius_mul_coe_zeta,ArithmeticFunction.one_apply]

lemma mob_term (hx : 0 < x) (hu : x ≤ X) (a : ℕ) (u : ℝ) :
    (∑ b ∈ Icc 1 X, if a*b ∣ x then (moebius b:ℝ)*u else 0) =
      if a=x then u else 0 := by
  by_cases ha : a ∣ x
  · have hv := Nat.div_pos (Nat.le_of_dvd hx ha) (Nat.pos_of_dvd_of_pos ha hx)
    have he (b : ℕ) : a*b ∣ x ↔ b ∣ x/a := (Nat.dvd_div_iff_mul_dvd ha).symm
    simp_rw [he]
    rw [←sum_filter,←sum_mul,sum_filter,mob_ico hv ((Nat.div_le_self ..).trans hu)]
    have hh : x/a = 1 ↔ a = x := by
      constructor
      · intro h
        have hh := Nat.mul_div_cancel' ha
        rwa [h,mul_one] at hh
      · rintro rfl; exact Nat.div_self hx
    simp only [hh,ite_mul,one_mul,zero_mul]
  have he (b : ℕ) : ¬ a*b ∣ x := fun h => ha ((dvd_mul_right ..).trans h)
  simp [he,show a ≠ x from fun h => ha (h ▸ dvd_refl _)]

lemma mob_value (hx : 0 < x) (hu : x ≤ X) (f : ℕ → ℝ) :
    (∑ a ∈ Icc 1 X, ∑ b ∈ Icc 1 X, if a*b ∣ x then (moebius b:ℝ)*f a else 0) = f x := by
  simp_rw [mob_term hx hu]
  rw [sum_ite_eq',if_pos (mem_Icc.mpr ⟨hx,hu⟩)]
end PrimeLS

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace PrimeLS
open OMA.TotientPrimePairs
open scoped ArithmeticFunction.omega
variable {X V N U d p q t i : ℕ} {S : Finset ℕ}

variable {T R : Finset ℕ}

noncomputable def sectionAt (T : Finset ℕ) (x : ℕ → ℕ) (d : ℕ) :=
  T.filter (fun q => d ∣ x q)

lemma pairs_true (T R : Finset ℕ) : pairs T R (fun _ _ => True) = mass T * mass R := by
  simp only [mass,pairs,if_true,sum_mul_sum]

lemma pairs_nn (T R : Finset ℕ) (P : ℕ → ℕ → Prop) : 0 ≤ pairs T R P :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> positivity

lemma pairs_le (T R : Finset ℕ) (P : ℕ → ℕ → Prop) : pairs T R P ≤ mass T * mass R := by
  rw [←pairs_true]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => by rw [if_pos trivial];split <;> first | exact le_rfl | positivity

lemma pairs_at (T R : Finset ℕ) (x y : ℕ → ℕ) (d : ℕ) (P : ℕ → ℕ → Prop) :
    pairs (sectionAt T x d) (sectionAt R y d) P =
      ∑ q ∈ T, ∑ r ∈ R, if d ∣ Nat.gcd (x q) (y r)
        then (if P q r then 1/(q:ℝ)*(1/(r:ℝ)) else 0) else 0 := by
  simp only [pairs,sectionAt,sum_filter,ite_sum_zero]
  exact sum_congr rfl fun q _ => sum_congr rfl fun r _ => by
    by_cases hq : d ∣ x q <;> by_cases hr : d ∣ y r <;> simp [Nat.dvd_gcd_iff,hq,hr]

lemma four_swap {ι κ : Type*} (A B : Finset ι) (C D : Finset κ) (f : ι → ι → κ → κ → ℝ) :
    (∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, f a b c d)
      = ∑ c ∈ C, ∑ d ∈ D, ∑ a ∈ A, ∑ b ∈ B, f a b c d := by
  simp_rw [←sum_product' A B,←sum_product' C D]
  rw [sum_comm]

lemma pairs_mob (R : Finset ℕ) (x y : ℕ → ℕ)
    (hx : ∀ q ∈ T, 0 < x q ∧ x q ≤ X) (P : ℕ → ℕ → ℕ → Prop) :
    pairs T R (fun q r => P (Nat.gcd (x q) (y r)) q r) =
      ∑ a ∈ Icc 1 X, ∑ b ∈ Icc 1 X, (moebius b:ℝ) *
        pairs (sectionAt T x (a*b)) (sectionAt R y (a*b)) (P a) := by
  simp_rw [pairs_at,mul_sum,mul_ite,mul_zero]
  rw [four_swap]
  apply sum_congr rfl
  intro q hq
  apply sum_congr rfl
  intro r _
  obtain ⟨h1,h2⟩ := hx q hq
  have h0 := Nat.gcd_pos_of_pos_left (y r) h1
  have h3 := (Nat.gcd_le_left (y r) h1).trans h2
  simpa only [mul_ite,mul_zero] using
    (mob_value h0 h3 (fun a => if P a q r then 1/(q:ℝ)*(1/(r:ℝ)) else 0)).symm
end PrimeLS

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace PrimeLS
open OMA.TotientPrimePairs
open scoped ArithmeticFunction.omega
variable {X V N U d p q t i : ℕ} {S : Finset ℕ}

variable {T R : Finset ℕ}

noncomputable def excess (T R : Finset ℕ) (p : ℕ) (P : ℕ → ℕ → Prop) :=
  pairs T R P - mass T * mass R / ((p:ℝ)-1)

lemma pairs_mass_mob (R : Finset ℕ) (x y : ℕ → ℕ)
    (hx : ∀ q ∈ T, 0 < x q ∧ x q ≤ X) :
    mass T * mass R =
      ∑ a ∈ Icc 1 X, ∑ b ∈ Icc 1 X, (moebius b:ℝ) *
        (mass (sectionAt T x (a*b)) * mass (sectionAt R y (a*b))) := by
  simpa only [pairs_true] using (pairs_mob R x y hx (fun _ _ _ => True))

lemma excess_mob (R : Finset ℕ) (x y : ℕ → ℕ)
    (hx : ∀ q ∈ T, 0 < x q ∧ x q ≤ X) (p : ℕ) (P : ℕ → ℕ → ℕ → Prop) :
    excess T R p (fun q r => P (Nat.gcd (x q) (y r)) q r) =
      ∑ a ∈ Icc 1 X, ∑ b ∈ Icc 1 X, (moebius b:ℝ) *
        excess (sectionAt T x (a*b)) (sectionAt R y (a*b)) p (P a) := by
  rw [excess,pairs_mob R x y hx P,pairs_mass_mob R x y hx]
  simp only [excess,sum_div,←sum_sub_distrib,mul_sub,mul_div_assoc]

lemma excess_abs (T R : Finset ℕ) (hp : p.Prime) (P : ℕ → ℕ → Prop) :
    |excess T R p P| ≤ mass T * mass R := by
  have hp' : (1:ℝ) ≤ (p:ℝ)-1 := by linarith [show (2:ℝ) ≤ p by exact_mod_cast hp.two_le]
  have h0 := mul_nonneg (mass_nonneg T) (mass_nonneg R)
  rw [excess,abs_le]
  constructor <;> linarith [div_nonneg h0 (zero_le_one.trans hp'),div_le_self h0 hp',
    pairs_le T R P,pairs_nn T R P]

noncomputable def deviation (T R S : Finset ℕ) (P : ℕ → ℕ → ℕ → Prop) :=
  ∑ p ∈ S, |excess T R p (P p)|

lemma deviation_mob (R S : Finset ℕ) (x y : ℕ → ℕ)
    (hx : ∀ q ∈ T, 0 < x q ∧ x q ≤ X) (P : ℕ → ℕ → ℕ → ℕ → Prop) :
    deviation T R S (fun p q r => P (Nat.gcd (x q) (y r)) p q r) ≤
      ∑ a ∈ Icc 1 X, ∑ b ∈ Icc 1 X,
        deviation (sectionAt T x (a*b)) (sectionAt R y (a*b)) S (P a) := by
  let F (p a b : ℕ) := |excess (sectionAt T x (a*b)) (sectionAt R y (a*b)) p (P a p)|
  refine le_trans (b:=∑ p ∈ S, ∑ a ∈ Icc 1 X, ∑ b ∈ Icc 1 X, F p a b) ?_ ?_
  · apply sum_le_sum
    intro p hp
    rw [excess_mob R x y hx p (fun a => P a p)]
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun a _ => ?_)
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun b _ => ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (mobOne_bound b)
  rw [sum_comm]
  exact sum_le_sum fun a _ => le_of_eq (sum_comm)
end PrimeLS

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace PrimeLS
open OMA.TotientPrimePairs
open scoped ArithmeticFunction.omega
variable {X V N U d p q t i : ℕ} {S : Finset ℕ}

variable {T : Finset ℕ} {x : ℕ → ℕ}

noncomputable def height (X : ℕ) := cost X + 2 * cost X * W X
lemma cost_le_height (hx : 0 < X) : cost X ≤ height X :=
  le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) (cost_nn X)) (W_pos hx).le)
lemma height_pos (hx : 0 < X) : 0 < height X := (cost_pos X).trans_le (cost_le_height hx)

lemma Marks.section (ht : Marks V X T) (x : ℕ → ℕ) (d : ℕ) :
    Marks V X (sectionAt T x d) := fun q hq => ht q (mem_filter.mp hq).1

set_option maxRecDepth 5000 in
lemma ap_height (hx : 0 < X) (hd : 0 < d) (hu : d ≤ X^5) :
    mass (apPrimes X d) ≤ height X / d := by
  have hh := ap_bound (X:=X) hd
  have ht := Nat.totient_pos.mpr hd
  have hr := ratio_bound hx hd hu
  have h1 := ratio_totient hd
  have he : mass (apPrimes X d) ≤ 2 * cost X / d.totient := by
    refine hh.trans ?_
    have h0 := log_nat_nonneg (Nat.log bandBase X + 1)
    unfold cost
    field_simp
    nlinarith [Nat.cast_nonneg (α:=ℝ) bandBase]
  apply (le_div_iff₀ (by positivity : 0 < (d:ℝ))).mpr
  have he' := (le_div_iff₀ (by positivity : 0 < (d.totient:ℝ))).mp he
  have hh' := mul_le_mul he' hr (ratio_pos d).le (mul_nonneg (by norm_num) (cost_nn X))
  rw [mul_assoc (mass _),mul_comm _ (ratio d),h1] at hh'
  exact hh'.trans (le_add_of_nonneg_left (cost_nn _))

lemma section_le (ht : Marks V X T) (hq : ∀ q ∈ T, x q ∣ q-1)
    (hx : 0 < X) (hd : 0 < d) (hu : d ≤ X^5) :
    mass (sectionAt T x d) ≤ height X / d := by
  refine (mass_mono ?_).trans (ap_height hx hd hu)
  intro q h
  obtain ⟨h,h'⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨(ht q h).2.2,(ht q h).1⟩,h'.trans (hq q h)⟩
end PrimeLS

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace PrimeLS
open OMA.TotientPrimePairs
open scoped ArithmeticFunction.omega
variable {X V N U d p q t i : ℕ} {S : Finset ℕ}

variable {Z : ℕ} {T R : Finset ℕ}

lemma pairBound_scale {a b : ℝ} (hx : 0 < X) (hz : 0 < Z) (hd : 0 < d)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : a ≤ height X / d) (hv : b ≤ height X / d) :
    pairBound X Z a b ≤ 28 * (height X)^2 / ((Z:ℝ)*d) := by
  have he : height X / d ≤ height X :=
    div_le_self (height_pos hx).le (by exact_mod_cast hd)
  have h1 := mul_le_mul (hu.trans he) hu ha (height_pos hx).le
  have h2 := mul_le_mul (hv.trans he) hv hb (height_pos hx).le
  have h3 := mul_le_mul (cost_le_height hx) (add_le_add hu hv) (add_nonneg ha hb) (height_pos hx).le
  refine le_trans (b:=(28*height X*(height X/d))/Z) (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
    (le_of_eq (by ring))
  linarith only [h1,h2,h3]

def Tensor (S : Finset ℕ) (P : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∃ m h : ℕ → ℕ, ∀ p ∈ S, (¬p ∣ m p) ∧ (¬p ∣ h p) ∧
    ∀ q r, P p q r ↔ m p*q*r ≡ h p*(q-1)*(r-1) [MOD p]

lemma Tensor.bound {P : ℕ → ℕ → ℕ → Prop} (h : Tensor S P)
    (hv : 2 ≤ V) (hz : 0 < Z) (ht : Marks V X T) (hr : Marks V X R)
    (hs : S ⊆ abovePrimes V Z) :
    deviation T R S P ≤ pairBound X Z (mass T) (mass R) := by
  obtain ⟨m,h,he⟩ := h
  refine le_trans (le_of_eq ?_) (match_sum hv hz ht hr hs (fun p => roots (m p) (h p) p)
    (fun p hp => roots_match (abovePrimes_spec.mp (hs hp)).2.1 (he p hp).1 (he p hp).2.1))
  apply sum_congr rfl
  intro p hp
  obtain ⟨hv,hp',_⟩ := abovePrimes_spec.mp (hs hp)
  rw [joint_twisted ht hr hp' hv (he p hp).1,excess,twisted]
  congr 2
  exact pairs_congr fun q _ r _ => (he p hp).2.2 q r

lemma deviation_trivial (T R : Finset ℕ) (hs : S ⊆ abovePrimes V Z) (P : ℕ → ℕ → ℕ → Prop) :
    deviation T R S P ≤ (V:ℝ)*(mass T*mass R) := by
  have hi : S ⊆ Icc 1 V := fun p hp => mem_Icc.mpr
    ⟨(abovePrimes_spec.mp (hs hp)).2.1.pos,(abovePrimes_spec.mp (hs hp)).1⟩
  have hc := card_le_card hi
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hc
  refine (sum_le_sum (s:=S) (fun p hp => excess_abs T R (abovePrimes_spec.mp (hs hp)).2.1 (P p))).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (mul_nonneg (mass_nonneg _) (mass_nonneg _))
end PrimeLS

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace PrimeLS
open OMA.TotientPrimePairs
open scoped ArithmeticFunction.omega
variable {X V N U d p q t i : ℕ} {S : Finset ℕ}

variable {Z : ℕ}
noncomputable def low (Z a : ℕ) : ℝ := if a ≤ Z^3 then 1/(a:ℝ) else 0
noncomputable def hi (Z a : ℕ) : ℝ := if Z^3 < a then ((a:ℝ)^2)⁻¹ else 0
noncomputable def full (a : ℕ) : ℝ := ((a:ℝ)^2)⁻¹

lemma low_sum (X : ℕ) (hz : 0 < Z) :
    (∑ a ∈ Icc 1 X, low Z a) ≤ 1+3*Real.log Z := by
  unfold low
  rw [←sum_filter]
  refine (mass_mono (show (Icc 1 X).filter (· ≤ Z^3) ⊆ Icc 1 (Z^3)
    from fun a ha => mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp ha).1).1,(mem_filter.mp ha).2⟩)).trans ?_
  simpa only [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] using (mass_sides (pow_pos hz 3)).2

lemma hi_sum (X : ℕ) (hz : 0 < Z) :
    (∑ a ∈ Icc 1 X, hi Z a) ≤ 1/(Z:ℝ)^3 := by
  unfold hi
  rw [←sum_filter]
  have h1 := pow_pos hz 3
  have he := sum_inv_sq_Icc_le (Y:=Z^3+1) (X:=X) (by omega)
  simp only [Nat.cast_add_one,Nat.cast_pow,add_sub_cancel_right,←sq,one_div] at he ⊢
  refine (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)).trans he
  exact fun a ha => mem_Icc.mpr ⟨(mem_filter.mp ha).2,(mem_Icc.mp (mem_filter.mp ha).1).2⟩

lemma low_nn (Z a : ℕ) : 0 ≤ low Z a := by unfold low;split <;> positivity
lemma hi_nn (Z a : ℕ) : 0 ≤ hi Z a := by unfold hi;split <;> positivity
lemma full_nn (a : ℕ) : 0 ≤ full a := by unfold full; positivity

noncomputable def tail (Z a b : ℕ) := hi Z a * full b + full a * hi Z b

lemma tail_sum (hx : 0 < X) (hz : 0 < Z) :
    (∑ a ∈ Icc 1 X, ∑ b ∈ Icc 1 X, tail Z a b) ≤ 4/(Z:ℝ)^3 := by
  have hh := hi_sum X hz
  have hf : (∑ a ∈ Icc 1 X, full a) ≤ 2 := inv_square_sum hx
  have h1 := mul_le_mul hh hf (sum_nonneg (fun a _ => full_nn a)) (by positivity)
  have h2 := mul_le_mul hf hh (sum_nonneg (fun a _ => hi_nn Z a)) (by norm_num)
  simp only [tail,sum_add_distrib,←mul_sum,←sum_mul]
  exact (add_le_add h1 h2).trans (le_of_eq (by ring))
end PrimeLS

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace PrimeLS
open OMA.TotientPrimePairs
open scoped ArithmeticFunction.omega
variable {X V N U d p q t i : ℕ} {S : Finset ℕ}

variable {Z a b : ℕ}
noncomputable def allowance (X Z : ℕ) :=
  (28*(1+3*Real.log Z)^2+4)*(height X)^2/Z

noncomputable def ticket (X Z a b : ℕ) :=
  (28*(height X)^2/(Z:ℝ))*(low Z a*low Z b) + ((Z:ℝ)^2*(height X)^2)*tail Z a b

lemma ticket_sum (hx : 0 < X) (hz : 0 < Z) :
    (∑ a ∈ Icc 1 X, ∑ b ∈ Icc 1 X, ticket X Z a b) ≤ allowance X Z := by
  have hs := pow_le_pow_left₀ (sum_nonneg (s:=Icc 1 X) (fun a _ => low_nn Z a)) (low_sum X hz) 2
  rw [sq (∑ a ∈ Icc 1 X, low Z a)] at hs
  have h1 := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 28*(height X)^2/(Z:ℝ))
  have h2 := mul_le_mul_of_nonneg_left (tail_sum hx hz)
    (by positivity : 0 ≤ (Z:ℝ)^2*(height X)^2)
  unfold ticket
  simp only [sum_add_distrib,←mul_sum,←sum_mul]
  refine (add_le_add h1 h2).trans (le_of_eq ?_)
  unfold allowance
  field_simp

lemma ticket_cases {E : ℝ} (h1 : E ≤ 28 * (height X)^2 / ((Z:ℝ)*(↑(a*b:ℕ):ℝ)))
    (h2 : E ≤ (Z:ℝ)^2 * ((height X / (↑(a*b:ℕ):ℝ))*(height X / (↑(a*b:ℕ):ℝ)))) :
    E ≤ ticket X Z a b := by
  unfold ticket
  by_cases h : a ≤ Z^3 ∧ b ≤ Z^3
  · apply le_add_of_le_of_nonneg _ (mul_nonneg (by positivity) (add_nonneg
      (mul_nonneg (hi_nn ..) (full_nn ..)) (mul_nonneg (full_nn ..) (hi_nn ..))))
    rw [low,low,if_pos h.1,if_pos h.2]
    refine h1.trans (le_of_eq ?_);rw [Nat.cast_mul];ring
  apply le_add_of_nonneg_of_le (mul_nonneg (by positivity) (mul_nonneg (low_nn ..) (low_nn ..)))
  have ht : full a * full b ≤ tail Z a b := by
    unfold tail
    rcases lt_or_ge (Z^3) a with hl|hl
    · rw [show hi Z a = full a by rw [hi,if_pos hl];rfl]
      exact le_add_of_nonneg_right (mul_nonneg (full_nn _) (hi_nn ..))
    · rw [show hi Z b = full b by rw [hi,if_pos (lt_of_not_ge fun hb => h ⟨hl,hb⟩)];rfl]
      exact le_add_of_nonneg_left (mul_nonneg (hi_nn ..) (full_nn _))
  refine h2.trans ((le_of_eq ?_).trans (mul_le_mul_of_nonneg_left ht (by positivity)))
  unfold full; rw [Nat.cast_mul];ring

end PrimeLS

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace PrimeLS
open OMA.TotientPrimePairs
open scoped ArithmeticFunction.omega
variable {X V N U d p q t i : ℕ} {S : Finset ℕ}

variable {Z a b : ℕ} {T R : Finset ℕ} {x y : ℕ → ℕ}
lemma section_dev (hx : 0 < X) (hz : 2 ≤ Z) (hs : S ⊆ abovePrimes (Z^2) Z)
    (ht : Marks (Z^2) X T) (hr : Marks (Z^2) X R)
    (hu : ∀ q ∈ T, x q ∣ q-1) (hv : ∀ r ∈ R, y r ∣ r-1)
    (ha : a ∈ Icc 1 X) (hb : b ∈ Icc 1 X)
    {P : ℕ → ℕ → ℕ → Prop} (hp : Tensor S P) :
    deviation (sectionAt T x (a*b)) (sectionAt R y (a*b)) S P ≤ ticket X Z a b := by
  have hd := Nat.mul_pos (mem_Icc.mp ha).1 (mem_Icc.mp hb).1
  have he : a*b ≤ X^5 := by
    refine (Nat.mul_le_mul (mem_Icc.mp ha).2 (mem_Icc.mp hb).2).trans ?_
    rw [←sq];exact Nat.pow_le_pow_right hx (by decide)
  have h1 := section_le ht hu hx hd he
  have h2 := section_le hr hv hx hd he
  apply ticket_cases
  · have h3 := hp.bound (hz.trans (Nat.le_self_pow (by decide) _)) (by omega)
      (ht.section x (a*b)) (hr.section y (a*b)) hs
    exact h3.trans (pairBound_scale hx (by omega) hd (mass_nonneg _) (mass_nonneg _) h1 h2)
  · refine (deviation_trivial _ _ hs P).trans ?_
    rw [Nat.cast_pow]
    exact mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (mass_nonneg _) ((mass_nonneg _).trans h1))
      (by positivity)

theorem gcd_deviation (hx : 0 < X) (hz : 2 ≤ Z) (hs : S ⊆ abovePrimes (Z^2) Z)
    (ht : Marks (Z^2) X T) (hr : Marks (Z^2) X R)
    (hu : ∀ q ∈ T, x q ∣ q-1) (hv : ∀ r ∈ R, y r ∣ r-1)
    {P : ℕ → ℕ → ℕ → ℕ → Prop} (hp : ∀ a, Tensor S (P a)) :
    deviation T R S (fun p q r => P (Nat.gcd (x q) (y r)) p q r) ≤ allowance X Z := by
  have hh : ∀ q ∈ T, 0 < x q ∧ x q ≤ X := by
    intro q hq
    have h0 := (ht q hq).1.one_lt
    have hl : 0 < q-1 := by omega
    exact ⟨Nat.pos_of_dvd_of_pos (hu q hq) hl,
      (Nat.le_of_dvd hl (hu q hq)).trans ((Nat.sub_le ..).trans (ht q hq).2.2)⟩
  refine (deviation_mob R S x y hh P).trans (le_trans ?_ (ticket_sum hx (by omega)))
  exact sum_le_sum fun a ha => sum_le_sum fun b hb => section_dev hx hz hs ht hr hu hv ha hb (hp a)

end PrimeLS

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace PrimeLS
open OMA.TotientPrimePairs
open scoped ArithmeticFunction.omega
variable {X V N U d p q t i : ℕ} {S : Finset ℕ}

variable {L r m : ℕ}

def link (L q : ℕ) := L.gcd (q-1)
def part (L q : ℕ) := (q-1)/link L q

lemma link_part (L q : ℕ) : link L q * part L q = q-1 :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
lemma part_dvd (L q : ℕ) : part L q ∣ q-1 :=
  ⟨link L q,by rw [mul_comm,link_part]⟩
lemma link_dvd (L q : ℕ) : link L q ∣ L := Nat.gcd_dvd_left ..

lemma lcm_part (hl : 0 < L) (q : ℕ) :
    L.lcm (q-1) = L * part L q := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left (q-1) hl)
  rw [Nat.gcd_mul_lcm,mul_left_comm,show L.gcd (q-1) = link L q by rfl,link_part]

lemma merge (L x y : ℕ) : (L.lcm x).lcm y = (L.lcm x).lcm (L.lcm y) := by
  rw [←Nat.lcm_assoc,Nat.lcm_eq_left (Nat.dvd_lcm_left ..)]

lemma both_parts (hm : 0 < m) (hq : q.Prime) (hr : r.Prime) (hq2 : q ≠ 2) (hr2 : r ≠ 2)
    (hc : m.Coprime q) (hc' : (m*q).Coprime r) :
    carmichael (m*q*r) = carmichael m *
      Nat.lcm (part (carmichael m) q) (part (carmichael m) r) := by
  rw [carmichael_mul hc',carmichael_mul hc,lam_prime hq hq2,lam_prime hr hr2,merge,
    lcm_part (lam_pos hm),lcm_part (lam_pos hm),Nat.lcm_mul_left]

lemma scale_lcm (L q r : ℕ) :
    (link L q * link L r * Nat.gcd (part L q) (part L r)) *
      (L * Nat.lcm (part L q) (part L r)) = L*(q-1)*(r-1) := by
  calc
    _ = L * (link L q * link L r) *
        (Nat.gcd (part L q) (part L r) * Nat.lcm (part L q) (part L r)) := by ring
    _ = L * (link L q * part L q) * (link L r * part L r) := by rw [Nat.gcd_mul_lcm];ring
    _ = _ := by rw [link_part,link_part]
end PrimeLS

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace PrimeLS
open OMA.TotientPrimePairs
open scoped ArithmeticFunction.omega
variable {X V N U d p q t i : ℕ} {S : Finset ℕ}

variable {m L g j a r : ℕ}

def clean (a p : ℕ) := if p ∣ a then 1 else a
def test (m L g j a p q r : ℕ) :=
  (m*g*j*clean a p)*q*r ≡ L*(q-1)*(r-1) [MOD p]

lemma clean_nd (a : ℕ) (hp : p.Prime) : ¬p ∣ clean a p := by
  unfold clean;split
  · exact hp.not_dvd_one
  · assumption

lemma test_family (hs : ∀ p ∈ S, p.Prime ∧ ¬p ∣ m*g*j*L) (a : ℕ) :
    Tensor S (test m L g j a) := by
  refine ⟨fun p => m*g*j*clean a p,fun _ => L,?_⟩
  intro p hp
  obtain ⟨hp,hn⟩ := hs p hp
  exact ⟨fun h => (hp.dvd_mul.mp h).elim (fun he => hn (he.trans (dvd_mul_right ..)))
    (clean_nd a hp),fun h => hn (h.trans (dvd_mul_left ..)),fun _ _ => Iff.rfl⟩

lemma nondiv_gap {k : ℕ} (hk : 0 < k) (hp : ¬p ∣ k) (hd : p ∣ carmichael k) :
    ¬ p ∣ gapPrime k := by
  intro h
  have he : gapPrime k + carmichael k = k := Nat.sub_add_cancel (lam_le_self hk)
  exact hp (he ▸ (Nat.dvd_add h hd) : p ∣ k)

lemma test_no (hp : p.Prime) (hn : ¬ p ∣ m*g*j*L)
    (hq : ¬ p ∣ q) (hr : ¬ p ∣ r) (he : p ∣ q-1) (a : ℕ) :
    ¬ test m L g j a p q r := by
  intro ht
  have hd : p ∣ L*(q-1)*(r-1) := (he.trans (dvd_mul_left ..)).trans (dvd_mul_right ..)
  have hh := Nat.modEq_zero_iff_dvd.mp ((show (m*g*j*clean a p)*q*r ≡ L*(q-1)*(r-1) [MOD p]
    from ht).trans (Nat.modEq_zero_iff_dvd.mpr hd))
  have hh' := ((hp.dvd_mul.mp ((hp.dvd_mul.mp hh).resolve_right hr)).resolve_right hq)
  exact hn (((hp.dvd_mul.mp hh').resolve_right (clean_nd a hp)).trans (dvd_mul_right ..))

lemma gap_mod_iff {k : ℕ} (hk : 0 < k) :
    p ∣ gapPrime k ↔ k ≡ carmichael k [MOD p] := by
  rw [gapPrime,←Nat.modEq_iff_dvd' (lam_le_self hk)]
  exact ⟨fun h => h.symm,fun h => h.symm⟩
end PrimeLS

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace PrimeLS
open OMA.TotientPrimePairs
open scoped ArithmeticFunction.omega
variable {X V N U d p q t i : ℕ} {S : Finset ℕ}

variable {m L g j a r : ℕ}

lemma test_yes (hp : p.Prime) (hn : ¬p ∣ m*g*j*L)
    (hk : 0 < m*q*r) (ha : ¬ p ∣ a)
    (he : (g*j*a)*carmichael (m*q*r) = L*(q-1)*(r-1)) :
    p ∣ gapPrime (m*q*r) ↔ test m L g j a p q r := by
  have hc : p.Coprime (g*j*a) := by
    rw [hp.coprime_iff_not_dvd]
    intro h
    have hg := (hp.dvd_mul.mp h).resolve_right ha
    exact hn (hg.trans ⟨m*L,by ring⟩)
  rw [gap_mod_iff hk,test,clean,if_neg ha,←he,
    show m*g*j*a*q*r = g*j*a*(m*q*r) by ring]
  exact ⟨fun h => h.mul_left _,Nat.ModEq.cancel_left_of_coprime hc⟩

lemma test_iff (hm : 0 < m) (hq : q.Prime) (hr : r.Prime) (hq2 : q ≠ 2) (hr2 : r ≠ 2)
    (hc : m.Coprime q) (hc' : (m*q).Coprime r)
    (hp : p.Prime) (hn : ¬ p ∣ m*link (carmichael m) q*link (carmichael m) r*carmichael m)
    (h1 : ¬p ∣ q) (h2 : ¬p ∣ r) :
    p ∣ gapPrime (m*q*r) ↔ test m (carmichael m) (link (carmichael m) q)
      (link (carmichael m) r) (Nat.gcd (part (carmichael m) q) (part (carmichael m) r)) p q r := by
  have hk := Nat.mul_pos (Nat.mul_pos hm hq.pos) hr.pos
  by_cases ha : p ∣ Nat.gcd (part (carmichael m) q) (part (carmichael m) r)
  · have he := (ha.trans (Nat.gcd_dvd_left ..)).trans (part_dvd ..)
    have hd : p ∣ carmichael (m*q*r) := by
      rw [←lam_prime hq hq2] at he
      exact he.trans (carmichael_dvd ((dvd_mul_left q m).trans (dvd_mul_right ..)))
    have h0 : ¬ p ∣ m*q*r := by
      intro h
      have hh := (hp.dvd_mul.mp ((hp.dvd_mul.mp h).resolve_right h2)).resolve_right h1
      exact hn (((hh.trans (dvd_mul_right ..)).trans (dvd_mul_right ..)).trans (dvd_mul_right ..))
    exact iff_of_false (nondiv_gap hk h0 hd) (test_no hp hn h1 h2 he _)
  exact test_yes hp hn hk ha (by rw [both_parts hm hq hr hq2 hr2 hc hc',scale_lcm])

end PrimeLS

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace PrimeLS
open OMA.TotientPrimePairs
open scoped ArithmeticFunction.omega
variable {X V N U d p q t i : ℕ} {S : Finset ℕ}

variable {T R : Finset ℕ} {m Z g j : ℕ}

def GapTest (m p q r : ℕ) := p ∣ gapPrime (m*q*r)
def Fixed (L g : ℕ) (T : Finset ℕ) : Prop := g ∣ L ∧ ∀ q ∈ T, link L q = g

lemma deviation_congr {P Q : ℕ → ℕ → ℕ → Prop}
    (h : ∀ p ∈ S, ∀ q ∈ T, ∀ r ∈ R, P p q r ↔ Q p q r) :
    deviation T R S P = deviation T R S Q := by
  unfold deviation excess
  exact sum_congr rfl fun p hp => by rw [pairs_congr (h p hp)]

lemma Marks.nd (ht : Marks V X T) (hp : p.Prime) (hv : p ≤ V) (hq : q ∈ T) :
    ¬ p ∣ q :=
  fun he => ht.nonzero hp hv hq ((ZMod.natCast_eq_zero_iff ..).mpr he)

lemma Marks.odd (ht : Marks V X T) (hv : 2 ≤ V) (hq : q ∈ T) : q ≠ 2 :=
  ((hv.trans (Nat.le_self_pow (by decide) _)).trans_lt (ht q hq).2.1).ne'

lemma nd_link (hp : p.Prime) (hn : ¬p ∣ joint m) (hg : g ∣ carmichael m) (hj : j ∣ carmichael m) :
    ¬p ∣ m*g*j*carmichael m := by
  unfold joint at hn
  intro h
  rcases hp.dvd_mul.mp h with h|h
  · rcases hp.dvd_mul.mp h with h|h
    · rcases hp.dvd_mul.mp h with h|h
      · exact hn (h.trans (dvd_mul_right ..))
      exact hn ((h.trans hg).trans (dvd_mul_left ..))
    exact hn ((h.trans hj).trans (dvd_mul_left ..))
  exact hn (h.trans (dvd_mul_left ..))

theorem fixed_deviation (hx : 0 < X) (hz : 2 ≤ Z) (hs : S ⊆ abovePrimes (Z^2) Z)
    (ht : Marks (Z^2) X T) (hr : Marks (Z^2) X R)
    (hm : 0 < m) (hn : ∀ p ∈ S, ¬ p ∣ joint m)
    (hg : Fixed (carmichael m) g T) (hj : Fixed (carmichael m) j R)
    (hc : ∀ q ∈ T, m.Coprime q) (hd : ∀ q ∈ T, ∀ r ∈ R, (m*q).Coprime r) :
    deviation T R S (GapTest m) ≤ allowance X Z := by
  have hv := hz.trans (Nat.le_self_pow (by decide : 2 ≠ 0) Z)
  have h1 (p) (hp : p ∈ S) := (abovePrimes_spec.mp (hs hp)).2.1
  have h2 (p) (hp : p ∈ S) := nd_link (h1 p hp) (hn p hp) hg.1 hj.1
  have h3 (a : ℕ) := test_family (S:=S) (fun p hp => ⟨h1 p hp,h2 p hp⟩) a
  refine le_trans (le_of_eq (deviation_congr ?_)) (gcd_deviation hx hz hs ht hr
    (fun q _ => part_dvd (carmichael m) q) (fun r _ => part_dvd (carmichael m) r) h3)
  intro p hp q hq r hrr
  have hu := (abovePrimes_spec.mp (hs hp)).1
  dsimp only [GapTest]
  rw [←hg.2 _ hq,←hj.2 _ hrr]
  exact test_iff hm (ht _ hq).1 (hr _ hrr).1 (ht.odd hv hq) (hr.odd hv hrr) (hc q hq)
    (hd q hq r hrr) (h1 p hp) (by rw [hg.2 _ hq,hj.2 _ hrr];exact h2 p hp)
    (ht.nd (h1 p hp) hu hq) (hr.nd (h1 p hp) hu hrr)
end PrimeLS

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace PrimeLS
open OMA.TotientPrimePairs
open scoped ArithmeticFunction.omega
variable {X V N U d p q t i : ℕ} {S : Finset ℕ}

variable {T R : Finset ℕ} {m Z L G : ℕ}

def good (T : Finset ℕ) (L G : ℕ) := T.filter (fun q => link L q ≤ G)
def bad (T : Finset ℕ) (L G : ℕ) := T.filter (fun q => G < link L q)
def cell (T : Finset ℕ) (L g : ℕ) := T.filter (fun q => link L q = g)
def cells (L G : ℕ) := L.divisors.filter (· ≤ G)

lemma good_sub (T L G) : good T L G ⊆ T := filter_subset ..
lemma cell_sub (T L g) : cell T L g ⊆ T := filter_subset ..
lemma cells_count (L G : ℕ) : (cells L G).card ≤ G := by
  have hh : cells L G ⊆ Icc 1 G := fun g hg =>
    mem_Icc.mpr ⟨Nat.pos_of_mem_divisors (mem_filter.mp hg).1,(mem_filter.mp hg).2⟩
  have hc := card_le_card hh
  rwa [Nat.card_Icc,Nat.add_sub_cancel] at hc

lemma cell_fixed (T : Finset ℕ) {g : ℕ} (hg : g ∈ cells L G) : Fixed L g (cell T L g) :=
  ⟨Nat.dvd_of_mem_divisors (mem_filter.mp hg).1,fun q hq => (mem_filter.mp hq).2⟩

lemma mass_split (T : Finset ℕ) (L G : ℕ) :
    mass (good T L G) + mass (bad T L G) = mass T := by
  unfold good bad mass
  simp only [←not_le]
  exact sum_filter_add_sum_filter_not ..

lemma split_link (T : Finset ℕ) (hl : 0 < L) (G : ℕ) (f : ℕ → ℝ) :
    ∑ q ∈ good T L G, f q = ∑ g ∈ cells L G, ∑ q ∈ cell T L g, f q := by
  have hm (q) (hq : q ∈ good T L G) : link L q ∈ cells L G :=
    mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨link_dvd ..,hl.ne'⟩,(mem_filter.mp hq).2⟩
  rw [←sum_fiberwise_of_maps_to (g:=link L) hm f]
  apply sum_congr rfl
  intro g hg
  have hh := (mem_filter.mp hg).2
  congr 1
  ext q
  simp only [cell,good,mem_filter]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2 ▸ hh⟩,h.2⟩⟩

lemma split_mass (T : Finset ℕ) (hl : 0 < L) (G : ℕ) :
    mass (good T L G) = ∑ g ∈ cells L G, mass (cell T L g) :=
  split_link T hl G (fun q => 1/q)
end PrimeLS

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace PrimeLS
open OMA.TotientPrimePairs
open scoped ArithmeticFunction.omega
variable {X V N U d p q t i : ℕ} {S : Finset ℕ}

variable {T R : Finset ℕ} {m Z L G : ℕ}

lemma split_pairs (T R : Finset ℕ) (hl : 0 < L) (G : ℕ) (P : ℕ → ℕ → Prop) :
    pairs (good T L G) (good R L G) P =
      ∑ g ∈ cells L G, ∑ j ∈ cells L G, pairs (cell T L g) (cell R L j) P := by
  unfold pairs
  rw [split_link T hl]
  apply sum_congr rfl
  intro g _
  simp_rw [split_link R hl]
  rw [sum_comm]

lemma split_excess (T R : Finset ℕ) (hl : 0 < L) (G p : ℕ) (P : ℕ → ℕ → Prop) :
    excess (good T L G) (good R L G) p P =
      ∑ g ∈ cells L G, ∑ j ∈ cells L G, excess (cell T L g) (cell R L j) p P := by
  rw [excess,split_pairs T R hl,split_mass T hl,split_mass R hl,sum_mul_sum]
  simp only [excess,sum_div,←sum_sub_distrib]

lemma split_dev (T R S : Finset ℕ) (hl : 0 < L) (G : ℕ) (P : ℕ → ℕ → ℕ → Prop) :
    deviation (good T L G) (good R L G) S P ≤
      ∑ g ∈ cells L G, ∑ j ∈ cells L G, deviation (cell T L g) (cell R L j) S P := by
  unfold deviation
  refine le_trans (b:=∑ p ∈ S, ∑ g ∈ cells L G, ∑ j ∈ cells L G,
    |excess (cell T L g) (cell R L j) p (P p)|) ?_ ?_
  · apply sum_le_sum
    intro p hp
    rw [split_excess T R hl]
    exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun _ _ => abs_sum_le_sum_abs ..)
  rw [sum_comm]
  exact sum_le_sum fun a _ => le_of_eq (sum_comm)

lemma allowance_nn (X Z : ℕ) : 0 ≤ allowance X Z := by unfold allowance; positivity
lemma Marks.sub (ht : Marks V X T) (hr : R ⊆ T) : Marks V X R := fun q hq => ht q (hr hq)

theorem good_deviation (hx : 0 < X) (hz : 2 ≤ Z) (hs : S ⊆ abovePrimes (Z^2) Z)
    (ht : Marks (Z^2) X T) (hr : Marks (Z^2) X R)
    (hm : 0 < m) (hn : ∀ p ∈ S, ¬ p ∣ joint m)
    (hc : ∀ q ∈ T, m.Coprime q) (hd : ∀ q ∈ T, ∀ r ∈ R, (m*q).Coprime r) (G : ℕ) :
    deviation (good T (carmichael m) G) (good R (carmichael m) G) S (GapTest m) ≤
      (G:ℝ)^2*allowance X Z := by
  let I := cells (carmichael m) G
  refine (split_dev T R S (lam_pos hm) G (GapTest m)).trans
    (le_trans (b:=∑ _g ∈ I, ∑ _j ∈ I, allowance X Z) ?_ ?_)
  · exact sum_le_sum fun g hg => sum_le_sum fun j hj =>
      fixed_deviation hx hz hs (ht.sub (cell_sub ..)) (hr.sub (cell_sub ..)) hm hn
        (cell_fixed _ hg) (cell_fixed _ hj)
        (fun q hq => hc q (cell_sub _ _ _ hq)) (fun q hq r hrr => hd q (cell_sub _ _ _ hq) r (cell_sub _ _ _ hrr))
  simp only [sum_const,nsmul_eq_mul,←mul_assoc]
  rw [←sq]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (Nat.cast_le.mpr (cells_count ..)) _) (allowance_nn ..)
end PrimeLS

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace PrimeLS
open OMA.TotientPrimePairs
open scoped ArithmeticFunction.omega
variable {X V N U d p q t i : ℕ} {S : Finset ℕ}

variable {T : Finset ℕ} {L G B : ℕ}
lemma Marks.primes (ht : Marks V X T) : T ⊆ Nat.primesLE X :=
  fun q hq => Nat.mem_primesLE.mpr ⟨(ht q hq).2.2,(ht q hq).1⟩

lemma bad_cover (ht : Marks V X T) (hl : 0 < L) (hx : L ≤ X) (G B : ℕ)
    {e k : ℕ} (he : L=e*k) (hk : k.Coprime B.factorial) :
    mass (bad T L G) ≤ mass (rowClash X B L) + rowTail 1 e G X := by
  let D := e.divisors.filter fun d => G < 1*d
  have he0 : 0 < e := Nat.pos_of_dvd_of_pos (he.symm ▸ dvd_mul_right ..) hl
  have hs : bad T L G ⊆ rowClash X B L ∪ D.biUnion (apPrimes X) := by
    intro q hq
    obtain ⟨hq,hg⟩ := mem_filter.mp hq
    by_cases hh : q ∈ rowClash X B L
    · exact mem_union_left _ hh
    have h1 := rowClash_eq he hl hx hk (ht.primes hq) hh
    rw [link,h1] at hg
    exact mem_union_right _ (mem_biUnion.mpr ⟨_,mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left e (q-1),he0.ne'⟩,by rwa [one_mul]⟩,
      mem_filter.mpr ⟨ht.primes hq,Nat.gcd_dvd_right ..⟩⟩)
  refine (mass_mono hs).trans ((mass_union_le ..).trans (add_le_add le_rfl
    ((mass_biUnion_le ..).trans ?_)))
  apply sum_le_sum
  intro d hd
  have hp := Nat.pos_of_mem_divisors (mem_filter.mp hd).1
  have hc : 1 ≤ d.divisors.card := card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,hp.ne'⟩⟩
  exact le_mul_of_one_le_left (mass_nonneg _) (Nat.one_le_cast.mpr hc)

noncomputable def linkCost (X B G : ℕ) (A t : ℝ) := A*W X*
  Real.exp (8*mass (Nat.primesLE B) - t*Real.log G)
lemma bad_bound (ht : Marks V X T) (hl : 0 < L) (hx : L ≤ X) (hg : 0 < G)
    {A t : ℝ} (ha : 0 ≤ A) (h : ProgressionBound X 1 A (fun q => 1 / (q:ℝ)))
    (ht0 : 0 ≤ t) (hb : t*Real.log B ≤ 1/8) :
    mass (bad T L G) ≤ mass (rowClash X B L) + linkCost X B G A t := by
  obtain ⟨e,k,he,hs,hk⟩ := rough_split hl (Nat.factorial_pos B)
  have hd : e ∣ L := he.symm ▸ dvd_mul_right ..
  have he0 := Nat.pos_of_dvd_of_pos hd hl
  have hn : e.primeFactors ⊆ Nat.primesLE B := by
    intro p hp
    have hh := Nat.prime_of_mem_primeFactors hp
    exact Nat.mem_primesLE.mpr ⟨hh.dvd_factorial.mp (Nat.dvd_of_mem_primeFactors (hs hp)),hh⟩
  have h1 := rowTail_upper (by decide : 0 < 1) he0 hg (le_refl X) ha h hn ht0 hb
  have h2 := ratio_bound (hl.trans_le hx) he0
    (((Nat.le_of_dvd hl hd).trans hx).trans (Nat.le_self_pow (by decide) _))
  rw [Nat.cast_one,Real.log_one,sub_zero] at h1
  exact (bad_cover ht hl hx G B he hk).trans (add_le_add le_rfl (h1.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 ha) (Real.exp_pos _).le)))
end PrimeLS

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace PrimeLS
open OMA.TotientPrimePairs
open scoped ArithmeticFunction.omega
variable {X V N U d p q t i : ℕ} {S : Finset ℕ}

variable {T R : Finset ℕ} {m G L Z : ℕ}

lemma Marks.mass_bound (ht : Marks V X T) {A : ℝ}
    (h : ProgressionBound X 1 A (fun q => 1 / (q:ℝ))) : mass T ≤ A := by
  have he := h 1 one_pos (Nat.coprime_one_right _)
  rw [Nat.totient_one,Nat.cast_one,div_one] at he
  exact (mass_mono (show T ⊆ apPrimes X 1 from fun _ hq => mem_filter.mpr ⟨ht.primes hq,one_dvd _⟩)).trans he

noncomputable def fare (S : Finset ℕ) := ∑ p ∈ S, 1/((p:ℝ)-1)

lemma fare_bound (hz : 2 ≤ Z) (hl : sliceCost ≤ Real.log Z) (hs : S ⊆ abovePrimes (Z^2) Z) :
    fare S ≤ 4 := by
  have hh : S ⊆ primeSlice Z (Z^2) := by
    intro p hp
    obtain ⟨h1,h2,h3⟩ := abovePrimes_spec.mp (hs hp)
    exact mem_primeSlice.mpr ⟨h3,h1,h2⟩
  have h1 := primeSlice_mass (show 0 < Z by omega) (Nat.le_self_pow (by decide : 2 ≠ 0) Z)
  rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] at h1
  have he : fare S ≤ 2*mass S := by
    rw [fare,mass,mul_sum]
    apply sum_le_sum
    intro p hp
    have h2 : (2:ℝ) ≤ p := by exact_mod_cast (abovePrimes_spec.mp (hs hp)).2.1.two_le
    have h3 : 0 < (p:ℝ)-1 := by linarith
    have h4 : 0 < (p:ℝ) := by linarith
    field_simp; linarith
  have h0 := sliceCost_pos.trans_le hl
  have hu : mass (primeSlice Z (Z^2)) ≤ 2 := by
    apply le_of_mul_le_mul_right _ h0
    linarith
  linarith [mass_mono hh]

lemma fare_nn (hs : S ⊆ abovePrimes V Z) : 0 ≤ fare S := by
  apply sum_nonneg
  intro p hp
  exact div_nonneg zero_le_one (sub_nonneg.mpr (Nat.one_le_cast.mpr (abovePrimes_spec.mp (hs hp)).2.1.pos))

lemma pairs_mono {T' R' : Finset ℕ} (ht : T ⊆ T') (hr : R ⊆ R') (P : ℕ → ℕ → Prop) :
    pairs T R P ≤ pairs T' R' P := by
  unfold pairs
  refine (sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => sum_nonneg fun _ _ => ?_)).trans
    (sum_le_sum fun _ _ => sum_le_sum_of_subset_of_nonneg hr (fun _ _ _ => ?_)) <;>
    split <;> positivity

lemma discard (T R S : Finset ℕ) (L G : ℕ) (P : ℕ → ℕ → ℕ → Prop) :
    fare S * (mass (good T L G) * mass (good R L G)) ≤
      (∑ p ∈ S, pairs T R (P p)) + deviation (good T L G) (good R L G) S P := by
  rw [fare,sum_mul,deviation,←sum_add_distrib]
  apply sum_le_sum
  intro p _
  have hm := pairs_mono (good_sub T L G) (good_sub R L G) (P p)
  rw [one_div,inv_mul_eq_div,excess]
  linarith only [hm,neg_le_abs (pairs (good T L G) (good R L G) (P p) -
    mass (good T L G) * mass (good R L G) / ((p:ℝ)-1))]
end PrimeLS

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace PrimeLS
open OMA.TotientPrimePairs
open scoped ArithmeticFunction.omega
variable {X V N U d p q t i : ℕ} {S : Finset ℕ}

variable {T R : Finset ℕ} {m Z B G L : ℕ} {A t : ℝ}

lemma discard_mass (ht : mass T ≤ A) (hr : mass R ≤ A) (h1 : mass (bad T L G) ≤ t)
    (h2 : mass (bad R L G) ≤ t) :
    mass T * mass R ≤ mass (good T L G) * mass (good R L G) + 2*A*t := by
  have ha := (mass_nonneg T).trans ht
  have h3 := mul_le_mul h1 hr (mass_nonneg R) ((mass_nonneg _).trans h1)
  have h4 := mul_le_mul ((mass_mono (good_sub T L G)).trans ht) h2 (mass_nonneg _) ha
  have he : mass T * mass R = mass (good T L G) * mass (good R L G)
      + mass (bad T L G) * mass R + mass (good T L G) * mass (bad R L G) := by
    rw [←mass_split T L G,←mass_split R L G];ring
  linarith only [h3,h4,he]

noncomputable def debit (X Z B G m : ℕ) (A t : ℝ) :=
  (G:ℝ)^2*allowance X Z +
    8*A*(mass (rowClash X B (carmichael m)) + linkCost X B G A t)

theorem raw_lower (hz : 2 ≤ Z) (hl : sliceCost ≤ Real.log Z)
    (hs : S ⊆ abovePrimes (Z^2) Z)
    (ht : Marks (Z^2) X T) (hr : Marks (Z^2) X R)
    (hm : 0 < m) (hx : m ≤ X) (hn : ∀ p ∈ S, ¬ p ∣ joint m)
    (hc : ∀ q ∈ T, m.Coprime q) (hd : ∀ q ∈ T, ∀ r ∈ R, (m*q).Coprime r)
    (hg : 0 < G) (ha : 0 ≤ A) (h : ProgressionBound X 1 A (fun q => 1 / (q:ℝ)))
    (ht0 : 0 ≤ t) (hb : t*Real.log B ≤ 1/8) :
    fare S * (mass T * mass R) ≤ (∑ p ∈ S, pairs T R (GapTest m p)) + debit X Z B G m A t := by
  have h1 := bad_bound ht (lam_pos hm) ((lam_le_self hm).trans hx) hg ha h ht0 hb
  have h2 := bad_bound hr (lam_pos hm) ((lam_le_self hm).trans hx) hg ha h ht0 hb
  have h3 := mul_le_mul_of_nonneg_left (discard_mass (ht.mass_bound h) (hr.mass_bound h) h1 h2) (fare_nn hs)
  have h4 := mul_le_mul_of_nonneg_right (fare_bound hz hl hs)
    (mul_nonneg ha ((mass_nonneg _).trans h1))
  have h5 := good_deviation (hm.trans_le hx) hz hs ht hr hm hn hc hd G
  unfold debit
  linarith only [h3,h4,h5,discard T R S (carmichael m) G (GapTest m)]
end PrimeLS

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace PrimeLS
open OMA.TotientPrimePairs
open scoped ArithmeticFunction.omega
variable {X V N U d p q t i : ℕ} {S : Finset ℕ}

variable {T R : Finset ℕ} {m r : ℕ}
structure Admissible (V X m : ℕ) (T R : Finset ℕ) : Prop where
  left : Marks V X T
  right : Marks V X R
  sep : ∀ q ∈ T, ∀ r ∈ R, q ≠ r
  lcyc : ∀ q ∈ T, Cyclic (m*q)
  rcyc : ∀ r ∈ R, Cyclic (m*r)

lemma Admissible.coprime (h : Admissible V X m T R) (hq : q ∈ T) : m.Coprime q :=
  Nat.coprime_of_squarefree_mul (h.lcyc q hq).sq

lemma Admissible.cop2 (h : Admissible V X m T R) (hq : q ∈ T) (hr : r ∈ R) :
    (m*q).Coprime r :=
  (Nat.coprime_of_squarefree_mul (h.rcyc r hr).sq).mul_left
    ((Nat.coprime_primes (h.left _ hq).1 (h.right _ hr).1).mpr (h.sep _ hq _ hr))

lemma Admissible.cyclic (h : Admissible V X m T R) (hq : q ∈ T) (hr : r ∈ R)
    (h1 : ¬ q ∣ r-1) (h2 : ¬ r ∣ q-1) : Cyclic (m*q*r) := by
  have hp := (h.right _ hr).1
  have hc := (h.rcyc r hr).of_insert hp
  apply (h.lcyc q hq).insert_prime hp _ (hc.2.mul_left ((h.left _ hq).1.coprime_iff_not_dvd.mpr h1))
  intro hd
  rcases hp.dvd_mul.mp hd with he|he
  · exact hp.coprime_iff_not_dvd.mp (h.cop2 hq hr).symm he
  rw [carmichael_mul (h.coprime hq),lam_prime_all (h.left _ hq).1] at he
  exact hc.1 (((hp.dvd_mul.mp (he.trans (Nat.lcm_dvd_mul ..))).resolve_right h2).trans (dvd_mul_left ..))

lemma Admissible.proper (h : Admissible V X m T R) (hm : 0 < m)
    (hv : 2 ≤ V) (hp : p ≤ V) (hq : q ∈ T) (hr : r ∈ R) (hc : Cyclic (m*q*r)) :
    p < gapPrime (m*q*r) := by
  have hq' := (h.left _ hq).1.one_lt
  have hr' := (hv.trans (Nat.le_self_pow (by decide) _)).trans_lt (h.right _ hr).2.1
  have hr'' := (hp.trans (Nat.le_self_pow (by decide) _)).trans_lt (h.right _ hr).2.1
  have ht : 2 ≤ m*q := (show 2 ≤ q from hq').trans (Nat.le_mul_of_pos_left _ hm)
  have h0 : 2*r ≤ m*q*r := Nat.mul_le_mul_right r ht
  have ho : Odd (m*q*r) := by
    rw [←Nat.not_even_iff_odd,Nat.even_iff]
    intro hd
    have he := Nat.dvd_of_mod_eq_zero hd
    exact Nat.prime_two.not_dvd_one (hc.cop.gcd_eq_one ▸ Nat.dvd_gcd he (lam_even (by omega)))
  have hn : ¬(m*q*r).Prime := Nat.not_prime_mul (by omega) (by omega)
  have := two_lam_lt (by omega) ho hc.sq hn
  unfold gapPrime;omega
end PrimeLS

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace PrimeLS
open OMA.TotientPrimePairs
open scoped ArithmeticFunction.omega
variable {X V N U d p q t i : ℕ} {S : Finset ℕ}

variable {T R : Finset ℕ} {m r : ℕ}

lemma pairs_swap (T R : Finset ℕ) (P : ℕ → ℕ → Prop) :
    pairs T R P = pairs R T (fun r q => P q r) := by
  unfold pairs
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by split <;> simp [mul_comm]

lemma pair_cover {P Q H F : ℕ → ℕ → Prop} (h : ∀ q ∈ T, ∀ r ∈ R, P q r →
    Q q r ∨ H q r ∨ F q r) :
    pairs T R P ≤ pairs T R Q + pairs T R H + pairs T R F := by
  unfold pairs
  simp only [←sum_add_distrib]
  apply sum_le_sum
  intro q hq
  apply sum_le_sum
  intro r hr
  have ht := h q hq r hr
  have h0 : 0 ≤ 1/(q:ℝ)*(1/(r:ℝ)) := by positivity
  split_ifs <;> first | linarith | tauto

lemma pair_cross (ht : Marks V X T) (hr : Marks V X R) (hv : 0 < V)
    {A : ℝ} (ha : 0 ≤ A) (h : ProgressionBound X 1 A (fun q => 1 / (q:ℝ))) :
    pairs T R (fun q r => q ∣ r-1) ≤ A / (V:ℝ)^2000 := by
  have hs : T ⊆ abovePrimes X (V^2000) := fun q hq =>
    abovePrimes_spec.mpr ⟨(ht q hq).2.2,(ht q hq).1,(ht q hq).2.1⟩
  have hh := (sum_le_sum_of_subset_of_nonneg hs (f:=fun (q : ℕ) => 1/((q:ℝ)*↑(q-1:ℕ)))
    (fun _ _ _ => by positivity)).trans (abovePrimes_sum X (pow_pos hv 2000))
  have he := mul_le_mul_of_nonneg_left hh ha
  rw [Nat.cast_pow,mul_one_div,mul_sum] at he
  refine le_trans ?_ he
  apply sum_le_sum
  intro q hq
  have hp := (ht q hq).1
  have hu : mass (R.filter (fun r => q ∣ r-1)) ≤ A / (q.totient:ℝ) :=
    (mass_mono (filter_subset_filter _ hr.primes)).trans (h q hp.pos (Nat.coprime_one_right _))
  rw [Nat.totient_prime hp] at hu
  have hl := mul_le_mul_of_nonneg_left hu (by positivity : (0:ℝ) ≤ 1/q)
  rw [mass,mul_sum,sum_filter] at hl
  refine le_trans ?_ (hl.trans (le_of_eq (show 1/(q:ℝ)*(A/↑(q-1:ℕ)) = _ by ring)))
  exact le_of_eq (sum_congr rfl (fun r _ => by by_cases h : q ∣ r-1 <;> simp [h]))
end PrimeLS

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace PrimeLS
open OMA.TotientPrimePairs
open scoped ArithmeticFunction.omega
variable {X V N U d p q t i : ℕ} {S : Finset ℕ}

variable {T R : Finset ℕ} {m r Z G B : ℕ}
def Proper (m p q r : ℕ) := Cyclic (m*q*r) ∧ p < gapPrime (m*q*r) ∧ GapTest m p q r

lemma Admissible.compare (h : Admissible V X m T R) (hm : 0 < m) (hv : 2 ≤ V)
    (hp : p ≤ V) {A : ℝ} (ha : 0 ≤ A) (hA : ProgressionBound X 1 A (fun q => 1 / (q:ℝ))) :
    pairs T R (GapTest m p) ≤ pairs T R (Proper m p) + 2*(A/(V:ℝ)^2000) := by
  have h1 := pair_cross h.left h.right (by omega) ha hA
  have h2 := pair_cross h.right h.left (by omega) ha hA
  rw [pairs_swap] at h2
  rw [two_mul,←add_assoc]
  refine le_trans (pair_cover ?_) (add_le_add (add_le_add le_rfl h1) h2)
  intro q hq r hr he
  by_cases hl : q ∣ r-1
  · exact Or.inr (Or.inl hl)
  by_cases hu : r ∣ q-1
  · exact Or.inr (Or.inr hu)
  have hc := h.cyclic hq hr hl hu
  exact Or.inl ⟨hc,h.proper hm hv hp hq hr hc,he⟩

lemma above_card (hs : S ⊆ abovePrimes V Z) : S.card ≤ V := by
  have hi : S ⊆ Icc 1 V := fun p hp => mem_Icc.mpr
    ⟨(abovePrimes_spec.mp (hs hp)).2.1.pos,(abovePrimes_spec.mp (hs hp)).1⟩
  have hc := card_le_card hi
  rwa [Nat.card_Icc,Nat.add_sub_cancel] at hc

set_option maxRecDepth 5000 in
lemma cross_total (hz : 2 ≤ Z) (hs : S ⊆ abovePrimes (Z^2) Z)
    {A : ℝ} (ha : 0 ≤ A) :
    (∑ _p ∈ S, 2*(A/(↑(Z^2:ℕ):ℝ)^2000)) ≤ 2*A/Z := by
  have h0 : 1 ≤ Z := by omega
  have he : S.card * Z ≤ (Z^2)^2000 := by
    refine (Nat.mul_le_mul_right _ (above_card hs)).trans ?_
    rw [←pow_succ,←pow_mul]
    exact Nat.pow_le_pow_right h0 (by decide)
  have he' : (S.card:ℝ)*Z ≤ (↑(Z^2:ℕ):ℝ)^2000 := by exact_mod_cast he
  rw [sum_const,nsmul_eq_mul,←mul_div_assoc,←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right he' ha]

lemma Admissible.total (h : Admissible (Z^2) X m T R) (hm : 0 < m) (hz : 2 ≤ Z)
    (hs : S ⊆ abovePrimes (Z^2) Z) {A : ℝ} (ha : 0 ≤ A)
    (hA : ProgressionBound X 1 A (fun q => 1 / (q:ℝ))) :
    (∑ p ∈ S, pairs T R (GapTest m p)) ≤
      (∑ p ∈ S, pairs T R (Proper m p)) + 2*A/Z := by
  have hh := sum_le_sum (s:=S) fun p hp => h.compare hm
    (hz.trans (Nat.le_self_pow (by decide) _)) (abovePrimes_spec.mp (hs hp)).1 ha hA
  rw [sum_add_distrib] at hh
  exact hh.trans (add_le_add le_rfl (cross_total hz hs ha))
end PrimeLS

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace PrimeLS
open OMA.TotientPrimePairs
open scoped ArithmeticFunction.omega
variable {X V N U d p q t i : ℕ} {S : Finset ℕ}

variable {T R : Finset ℕ} {Z B m G : ℕ} {A t : ℝ}

noncomputable def jointTax (S : Finset ℕ) (m : ℕ) := fare (S.filter fun p => p ∣ joint m)
noncomputable def countProper (T R S : Finset ℕ) (m : ℕ) := ∑ p ∈ S, pairs T R (Proper m p)

lemma Admissible.score (had : Admissible (Z^2) X m T R)
    (hz : 2 ≤ Z) (hl : sliceCost ≤ Real.log Z) (hs : S ⊆ abovePrimes (Z^2) Z)
    (hm : 0 < m) (hx : m ≤ X) (hg : 0 < G) (ha : 0 ≤ A)
    (h : ProgressionBound X 1 A (fun q => 1 / (q:ℝ)))
    (ht0 : 0 ≤ t) (hb : t*Real.log B ≤ 1/8) :
    fare S * (mass T * mass R) ≤ countProper T R S m +
      (debit X Z B G m A t + 2*A/Z + jointTax S m * A^2) := by
  let D := S.filter (fun p => ¬p ∣ joint m)
  have hd : D ⊆ S := filter_subset ..
  have h1 := raw_lower hz hl (hd.trans hs) had.left had.right hm hx (fun _ hp => (mem_filter.mp hp).2)
    (fun _ hq => had.coprime hq) (fun _ hq _ hr => had.cop2 hq hr) hg ha h ht0 hb
  have h2 := had.total hm hz hs ha h
  have h3 := sum_le_sum_of_subset_of_nonneg (f:=fun p => pairs T R (GapTest m p)) hd
    (fun _ _ _ => pairs_nn ..)
  have ht : jointTax S m + fare D = fare S := sum_filter_add_sum_filter_not .. 
  have ht0 : 0 ≤ jointTax S m := fare_nn ((filter_subset ..).trans hs)
  have h4 := mul_le_mul_of_nonneg_left (mul_le_mul (had.left.mass_bound h) (had.right.mass_bound h)
    (mass_nonneg _) ha) ht0
  rw [←ht,countProper]
  linarith only [h1,h2,h3,h4]

lemma jointTax_eq (hs : S ⊆ abovePrimes V Z) (m : ℕ) (hm : 0 < m) :
    jointTax S m / m = ∑ p ∈ S, (1/(↑(p-1:ℕ):ℝ)) *
      (if p ∈ (joint m).primeFactors then 1/(m:ℝ) else 0) := by
  rw [jointTax,fare,sum_filter,sum_div]
  apply sum_congr rfl
  intro p hp
  have hh := (abovePrimes_spec.mp (hs hp)).2.1
  have he : joint m ≠ 0 := (Nat.mul_pos hm (lam_pos hm)).ne'
  simp [Nat.mem_primeFactors,hh,he,Nat.cast_sub hh.pos,ite_div,mul_ite,div_eq_mul_inv]
end PrimeLS

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace PrimeLS
open OMA.TotientPrimePairs
open scoped ArithmeticFunction.omega
variable {X V N U d p q t i : ℕ} {S : Finset ℕ}

variable {Z B m G : ℕ} {A t : ℝ}

lemma jointTax_sum (hs : S ⊆ abovePrimes V Z) (hz : 0 < Z) (ha : 0 ≤ A)
    (h : ProgressionBound X 1 A (fun q => 1 / (q:ℝ))) :
    (∑ m ∈ cyclicInputs X, jointTax S m / m) ≤ mass (Icc 1 X) * (1+2*A) * (1/Z) := by
  have he (m) (hm : m ∈ cyclicInputs X) := jointTax_eq hs m (cyclic_mem.mp hm).1.1
  have hh := (sum_le_sum_of_subset_of_nonneg (f:=fun (p : ℕ) => 1/((p:ℝ)*↑(p-1:ℕ)))
    hs (fun _ _ _ => by positivity)).trans (abovePrimes_sum V hz)
  rw [sum_congr rfl he,sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (mul_nonneg (mass_nonneg _) (by positivity)))
  rw [mul_sum]
  apply sum_le_sum
  intro p hp
  rw [←mul_sum,←sum_filter]
  have ht := costFiber_uniform ha h (abovePrimes_spec.mp (hs hp)).2.1
  refine (mul_le_mul_of_nonneg_left ht (by positivity : (0:ℝ) ≤ 1/↑(p-1:ℕ))).trans ?_
  exact le_of_eq (by ring)

noncomputable def totalCost (X Z B G : ℕ) (A t : ℝ) :=
  (G:ℝ)^2*allowance X Z + 8*A*((1+2*A)*A*(1/B) + linkCost X B G A t)
    + 2*A/Z + (1+2*A)*(1/Z)*A^2

lemma debit_sum (hs : S ⊆ abovePrimes (Z^2) Z) (hz : 0 < Z) (hb : 0 < B)
    (hx : 0 < X) (ha : 0 ≤ A)
    (h : ProgressionBound X 1 A (fun q => 1 / (q:ℝ))) (G : ℕ) (ht : 0 ≤ t) :
    (∑ m ∈ cyclicInputs X, (debit X Z B G m A t + 2*A/Z + jointTax S m * A^2)/m) ≤
      mass (Icc 1 X)*totalCost X Z B G A t := by
  have h1 := jointTax_sum hs hz ha h
  have h2 := rowClash_bound hb ha h
  have h3 := mass_mono (show cyclicInputs X ⊆ Icc 1 X from filter_subset ..)
  have h4 := W_pos hx
  have h5 : 0 ≤ linkCost X B G A t := by unfold linkCost;positivity
  have he (m : ℕ) :
      (debit X Z B G m A t + 2*A/Z + jointTax S m * A^2)/m =
      ((G:ℝ)^2*allowance X Z + 8*A*linkCost X B G A t + 2*A/Z)*(1/(m:ℝ))
      + 8*A*(mass (rowClash X B (carmichael m))/m) + A^2*(jointTax S m/m) := by
    unfold debit; ring
  simp_rw [he]
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,←mul_sum]
  have h6 := allowance_nn X Z
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h3 (by positivity))
    (mul_le_mul_of_nonneg_left h2 (by positivity)))
    (mul_le_mul_of_nonneg_left h1 (sq_nonneg _))).trans ?_
  unfold totalCost
  exact le_of_eq (by ring)
end PrimeLS

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace PrimeLS
open OMA.TotientPrimePairs
open scoped ArithmeticFunction.omega
variable {X V N U d p q t i : ℕ} {S : Finset ℕ}

variable {T R : Finset ℕ} {Z B m G : ℕ} {A t : ℝ}

noncomputable def loss (T R S : Finset ℕ) (m : ℕ) :=
  ∑ p ∈ S, max 0 (-excess T R p (Proper m p))

lemma positive_sum (T R S : Finset ℕ) (m : ℕ) :
    ∃ D ⊆ S, loss T R S m = fare D * (mass T * mass R) - countProper T R D m := by
  let D := S.filter (fun p => 0 < -excess T R p (Proper m p))
  refine ⟨D,filter_subset ..,?_⟩
  rw [fare,sum_mul,countProper,←sum_sub_distrib]
  unfold D
  rw [sum_filter]
  apply sum_congr rfl
  intro p _
  rw [one_div,inv_mul_eq_div]
  split
  next h => rw [max_eq_right h.le,excess,neg_sub]
  next h => rw [max_eq_left (not_lt.mp h)]

lemma tax_mono {D : Finset ℕ} (hs : S ⊆ abovePrimes V Z) (hd : D ⊆ S) (m : ℕ) :
    jointTax D m ≤ jointTax S m := by
  refine sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hd) ?_
  intro p hp _
  have hh := (abovePrimes_spec.mp (hs (mem_filter.mp hp).1)).2.1
  exact div_nonneg zero_le_one (sub_nonneg.mpr (Nat.one_le_cast.mpr hh.pos))

lemma Admissible.loss (had : Admissible (Z^2) X m T R)
    (hz : 2 ≤ Z) (hl : sliceCost ≤ Real.log Z) (hs : S ⊆ abovePrimes (Z^2) Z)
    (hm : 0 < m) (hx : m ≤ X) (hg : 0 < G) (ha : 0 ≤ A)
    (h : ProgressionBound X 1 A (fun q => 1 / (q:ℝ)))
    (ht0 : 0 ≤ t) (hb : t*Real.log B ≤ 1/8) :
    loss T R S m ≤ debit X Z B G m A t + 2*A/Z + jointTax S m * A^2 := by
  obtain ⟨D,hd,he⟩ := positive_sum T R S m
  have hh := had.score hz hl (hd.trans hs) hm hx hg ha h ht0 hb
  linarith only [hh,he,mul_le_mul_of_nonneg_right (tax_mono hs hd m) (sq_nonneg A)]

noncomputable def totalLoss (T R : ℕ → Finset ℕ) (X Z : ℕ) :=
  ∑ m ∈ cyclicInputs X, loss (T m) (R m) (abovePrimes (Z^2) Z) m / m

theorem total_bound {T R : ℕ → Finset ℕ} (had : ∀ m ∈ cyclicInputs X, Admissible (Z^2) X m (T m) (R m))
    (hz : 2 ≤ Z) (hl : sliceCost ≤ Real.log Z) (hx : 0 < X) (hg : 0 < G)
    (ha : 0 ≤ A) (h : ProgressionBound X 1 A (fun q => 1 / (q:ℝ)))
    (ht0 : 0 ≤ t) (hb : t*Real.log B ≤ 1/8) (hb0 : 0 < B) :
    totalLoss T R X Z ≤ mass (Icc 1 X)*totalCost X Z B G A t := by
  refine le_trans ?_ (debit_sum (Subset.refl _) (by omega) hb0 hx ha h G ht0)
  apply sum_le_sum
  intro m hm
  obtain ⟨⟨h1,h2⟩,_⟩ := cyclic_mem.mp hm
  exact div_le_div_of_nonneg_right ((had m hm).loss hz hl (Subset.refl _) h1 h2 hg ha h ht0 hb)
    (Nat.cast_nonneg _)
end PrimeLS

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace PrimeLS
open OMA.TotientPrimePairs
open scoped ArithmeticFunction.omega
variable {X V N U d p q t i : ℕ} {S : Finset ℕ}

open Beyond
variable {Z n : ℕ}

def edge (i : ℕ) := startY (i^3)
lemma start_exp (n : ℕ) : startY n = 2^(n*8) := by
  rw [startY,JointSieve.boundY,JointSieve.idx,←pow_mul]

lemma edge_le (i : ℕ) : i ≤ edge i := by
  rw [edge,start_exp]
  refine le_trans ?_ (Nat.lt_two_pow_self.le)
  exact (Nat.le_self_pow (by decide : 3 ≠ 0) i).trans (Nat.le_mul_of_pos_right _ (by decide))

lemma edge_interval (hz : 1 ≤ Z) :
    ∃ i, edge i ≤ Z ∧ Z < edge (i+1) := by
  have hh : ∃ i, Z < edge (i+1) := ⟨Z,edge_le (Z+1)⟩
  refine ⟨Nat.find hh,?_,Nat.find_spec hh⟩
  by_cases he : Nat.find hh = 0
  · rw [he,edge,start_exp];norm_num;exact hz
  have ht := Nat.find_min hh (show Nat.find hh - 1 < Nat.find hh by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find hh)] at ht
  exact le_of_not_gt ht

lemma edge_big (h : startY n ≤ Z) (hu : Z < edge (i+1)) :
    n < (i+1)^3 := by
  by_contra! hn
  exact hu.not_ge (le_trans (by
    rw [edge,start_exp,start_exp]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hn)) h)

lemma edge_upper (hi : 64 ≤ i) (hu : Z < edge (i+1)) (hz : 0 < Z) :
    Real.log Z ≤ (i:ℝ)^4 := by
  refine le_trans (Real.log_le_log (by positivity) (Nat.cast_le.mpr hu.le)) ?_
  rw [edge,start_exp,Nat.cast_pow,Real.log_pow]
  push_cast
  have hi' : (64:ℝ) ≤ i := by exact_mod_cast hi
  have ht := pow_le_pow_left₀ (by positivity : 0 ≤ (i:ℝ)+1)
    (show (i:ℝ)+1 ≤ 2*i by linarith) 3
  have he := mul_le_of_le_one_right (show 0 ≤ ((i:ℝ)+1)^3*8 by positivity)
    (show Real.log 2 ≤ 1 by linarith [Real.log_two_lt_d9])
  linarith only [he,ht,mul_le_mul_of_nonneg_right hi' (by positivity : 0 ≤ (i:ℝ)^3)]
end PrimeLS

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace PrimeLS
open OMA.TotientPrimePairs
open scoped ArithmeticFunction.omega
variable {X V N U d p q t i : ℕ} {S : Finset ℕ}

open Beyond
variable {Z n : ℕ}
lemma edge_scale (hi : 2^30 ≤ i) (hz : startY n ≤ Z) (hu : Z < edge (i+1)) :
    indexR n ≤ i^31 := by
  have he : i+1 ≤ 2*i := by omega
  rw [indexR_eq]
  refine (Nat.pow_le_pow_left ((edge_big hz hu).le.trans (Nat.pow_le_pow_left he 3)) 10).trans ?_
  rw [←pow_mul,mul_pow,show 3*10=30 by rfl,show i^31=i*i^30 by rw [pow_succ']]
  exact Nat.mul_le_mul_right _ hi

lemma edge_G (hl : edge i ≤ Z) :
    (2^(i^3))^2 * 2^i ≤ Z := by
  refine le_trans ?_ hl
  rw [edge,start_exp,←pow_mul,←pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have := Nat.le_self_pow (by decide : 3 ≠ 0) i
  omega

noncomputable def rate (i : ℕ) := 1/(8*(i:ℝ))
lemma rate_nn (i : ℕ) : 0 ≤ rate i := by unfold rate;positivity
lemma rate_ok (hi : 0 < i) : rate i * Real.log (↑(2^i:ℕ):ℝ) ≤ 1/8 := by
  rw [rate,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  field_simp
  linarith [Real.log_two_lt_d9]

lemma rate_small (hi : 256 ≤ i) :
    Real.exp (8*mass (Nat.primesLE (2^i)) - rate i * Real.log (↑(2^(i^3):ℕ):ℝ)) ≤
      1/(↑(2^i:ℕ):ℝ) := by
  have hu := (mass_mono (show Nat.primesLE (2^i) ⊆ Icc 1 (2^i) from
    fun _ hp => mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hp).2.pos,(Nat.mem_primesLE.mp hp).1⟩)).trans
      (mass_sides (by positivity)).2
  have h0 : 0 < (↑(2^i:ℕ):ℝ) := by positivity
  rw [one_div,show (↑(2^i:ℕ):ℝ)⁻¹ = Real.exp (-Real.log (↑(2^i:ℕ):ℝ)) by rw [Real.exp_neg,Real.exp_log h0],
    Real.exp_le_exp]
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at hu
  rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Real.log_pow,Nat.cast_pow,rate]
  have hh : (256:ℝ) ≤ i := by exact_mod_cast hi
  rw [show 1/(8*(i:ℝ))*((i:ℝ)^3*Real.log 2) = (i:ℝ)^2 * Real.log 2 / 8 by field_simp]
  have ht : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hl : 1/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  linarith only [hu,hh,mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) i),
    mul_le_mul_of_nonneg_left hl (sq_nonneg (i:ℝ)),
    mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) i)]
end PrimeLS

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace PrimeLS
open OMA.TotientPrimePairs
open scoped ArithmeticFunction.omega
variable {X V N U d p q t i : ℕ} {S : Finset ℕ}

open Beyond
variable {Z n : ℕ}

noncomputable def ap (R : ℕ) := 100 * (bandBase:ℝ) * R
lemma ap_nn (R : ℕ) : 0 ≤ ap R := by unfold ap; positivity

lemma cost_linear :
    ∀ᶠ R : ℕ in atTop, cost (sizeR R) ≤ ap R := by
  filter_upwards [loglog_upper,log_size_top.eventually (eventually_ge_atTop 1),
    eventually_ge_atTop 1] with R hu hx hr
  have hle := count_bands hu hx hr (B:=bandBase) (by exact_mod_cast base_ge)
  unfold cost ap
  linarith only [mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (α:=ℝ) bandBase),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) bandBase) (Nat.cast_nonneg (α:=ℝ) R)]

lemma coefficient_scale {a : ℝ} (ha : a ≤ (i:ℝ)) {R : ℕ} (hr : R ≤ i^31) :
    a*R ≤ (i:ℝ)^32 := by
  rw [pow_succ']
  exact mul_le_mul ha (by exact_mod_cast hr) (Nat.cast_nonneg _) (Nat.cast_nonneg _)

lemma high_poly (hx : 0 < X) (hi : 3 ≤ i) (hc : cost X ≤ (i:ℝ)^32) (hw : W X ≤ (i:ℝ)^32) :
    height X ≤ (i:ℝ)^65 := by
  have h1 : (3:ℝ) ≤ i := by exact_mod_cast hi
  have h2 := pow_le_pow_right₀ (show (1:ℝ) ≤ i by linarith) (by decide : 32 ≤ 64)
  have h3 := mul_le_mul hc hw (W_pos hx).le (by positivity)
  unfold height
  linarith only [hc,h2,h3,mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (i:ℝ)^64)]

lemma poly_params : ∀ᶠ i : ℕ in atTop, ∀ R : ℕ, R ≤ i^31 → cost (sizeR R) ≤ ap R →
    W (sizeR R) ≤ 14*Real.exp 14*R →
    ap R ≤ (i:ℝ)^32 ∧ W (sizeR R) ≤ (i:ℝ)^32 ∧ height (sizeR R) ≤ (i:ℝ)^65 := by
  filter_upwards [eventually_ge_atTop 3,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (100*(bandBase:ℝ))),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (14*Real.exp 14))]
    with i hi hc hw R hr h1 h2
  have ha : ap R ≤ (i:ℝ)^32 := coefficient_scale hc hr
  have hb := h2.trans (coefficient_scale hw hr)
  exact ⟨ha,hb,high_poly (lt_of_lt_of_le (by decide) (sizeR_two _)) hi (h1.trans ha) hb⟩
end PrimeLS

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace PrimeLS
open OMA.TotientPrimePairs
open scoped ArithmeticFunction.omega
variable {X V N U d p q t i : ℕ} {S : Finset ℕ}

lemma poly_factor {u l : ℝ} (hi : 500 ≤ u) (hl : 0 ≤ l) (hh : l ≤ u^4) :
    28*(1+3*l)^2+4 ≤ u^9 := by
  have h0 : (1:ℝ) ≤ u := by linarith
  have he : 1+3*l ≤ 4*u^4 := by linarith [one_le_pow₀ h0 (n:=4)]
  linarith only [pow_le_pow_left₀ (show 0 ≤ 1+3*l by linarith) he 2,one_le_pow₀ h0 (n:=8),
    mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ u^8)]

lemma poly_allow {Z : ℕ} (hx : 0 < X) (hi : 500 ≤ i) (hl : edge i ≤ Z)
    (hu : Z < edge (i+1)) (hh : height X ≤ (i:ℝ)^65) :
    (↑(2^(i^3):ℕ):ℝ)^2 * allowance X Z * (↑(2^i:ℕ):ℝ) ≤ (i:ℝ)^139 := by
  have hz : 0 < Z := lt_of_lt_of_le (by omega : 0 < i) ((edge_le _).trans hl)
  have ht := poly_factor (show (500:ℝ) ≤ i by exact_mod_cast hi)
    (log_nat_nonneg Z) (edge_upper (by omega) hu hz)
  have h1 := mul_le_mul ht (pow_le_pow_left₀ (height_pos hx).le hh 2) (sq_nonneg _) (by positivity)
  have h2 : (↑(2^(i^3):ℕ):ℝ)^2 * ↑(2^i:ℕ) ≤ Z := by exact_mod_cast edge_G hl
  unfold allowance
  rw [←mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul h2 h1 (by positivity) (by positivity)]

lemma poly_link {A : ℝ} (ha : 0 ≤ A) (hx : 0 < X) (hi : 256 ≤ i)
    (ha' : A ≤ (i:ℝ)^32) (hw : W X ≤ (i:ℝ)^32) :
    linkCost X (2^i) (2^(i^3)) A (rate i) * ↑(2^i:ℕ) ≤ (i:ℝ)^64 := by
  have h1 := mul_le_mul ha' hw (W_pos hx).le (by positivity)
  have h2 := (le_div_iff₀ (by positivity : 0 < (↑(2^i:ℕ):ℝ))).mp (rate_small hi)
  unfold linkCost
  rw [mul_assoc (A*W X)]
  exact (mul_le_of_le_one_right (mul_nonneg ha (W_pos hx).le) h2).trans
    (h1.trans (le_of_eq (by ring)))
end PrimeLS

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace PrimeLS
open OMA.TotientPrimePairs
open scoped ArithmeticFunction.omega
variable {X V N U d p q t i : ℕ} {S : Finset ℕ}

lemma poly_calc {u a b c d z : ℝ} (hi : 500 ≤ u) (ha : 0 ≤ a) (hb : 0 < b) (hz : b ≤ z)
    (hu : a ≤ u^32) (hc : c*b ≤ u^139) (hd : d*b ≤ u^64) :
    (c + 8*a*((1+2*a)*a*(1/b) + d) + 2*a/z + (1+2*a)*(1/z)*a^2)*b ≤ u^150 := by
  have hl : 1 ≤ u := by linarith
  have hz' : 0 < z := by linarith
  have h1 : 1+2*a ≤ 3*u^32 := by linarith [one_le_pow₀ hl (n:=32)]
  have h2 := mul_le_mul h1 (pow_le_pow_left₀ ha hu 2) (sq_nonneg a) (by positivity)
  have h3 := mul_le_mul_of_nonneg_left hd ha
  have h4 := mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ u^64)
  have h5 : 2*a/z*b ≤ 2*a := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hz']
    exact mul_le_mul_of_nonneg_left hz (by positivity)
  have h6 : (1+2*a)*(1/z)*a^2*b ≤ (1+2*a)*a^2 := by
    rw [←mul_div_assoc,div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ hz',mul_one]
    exact mul_le_mul_of_nonneg_left hz (by positivity)

  have h8 : 8*a*((1+2*a)*a*(1/b) + d)*b = 8*((1+2*a)*a^2 + a*(d*b)) := by
    field_simp
  rw [add_mul,add_mul,add_mul,h8]
  linarith only [hc,h2,h3,h4,h5,h6,hu,(by positivity : 0 ≤ u^139),
    pow_le_pow_right₀ hl (by decide : 32 ≤ 139),pow_le_pow_right₀ hl (by decide : 96 ≤ 139),
    mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ u^139),
    pow_le_pow_right₀ hl (by decide : 140 ≤ 150)]

lemma poly_cost {Z : ℕ} {A : ℝ} (ha : 0 ≤ A) (hx : 0 < X) (hi : 500 ≤ i)
    (hl : edge i ≤ Z) (hu : Z < edge (i+1)) (ha' : A ≤ (i:ℝ)^32)
    (hw : W X ≤ (i:ℝ)^32) (hh : height X ≤ (i:ℝ)^65) :
    totalCost X Z (2^i) (2^(i^3)) A (rate i) * ↑(2^i:ℕ) ≤ (i:ℝ)^150 := by
  have hz : 2^i ≤ Z := (Nat.le_mul_of_pos_left _ (by positivity)).trans (edge_G hl)
  exact poly_calc (by exact_mod_cast hi) ha (by positivity) (Nat.cast_le.mpr hz) ha'
    (poly_allow hx hi hl hu hh) (poly_link ha hx (by omega) ha' hw)
end PrimeLS

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace PrimeLS
open OMA.TotientPrimePairs
open scoped ArithmeticFunction.omega
variable {X V N U d p q t i : ℕ} {S : Finset ℕ}

open Beyond
variable {Z n : ℕ}

lemma poly_exp (j : ℕ) :
    ∀ᶠ i : ℕ in atTop, (i:ℝ)^150 * ((i:ℝ)^4)^j ≤ ↑(2^i:ℕ) := by
  filter_upwards [(isLittleO_pow_const_const_pow_of_one_lt (R:=ℝ) (150+4*j)
    (by norm_num : (1:ℝ)<2)).bound (by norm_num : (0:ℝ)<1)] with i h
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity),abs_of_nonneg (by positivity),
    one_mul,pow_add,pow_mul] at h
  rw [Nat.cast_pow,Nat.cast_ofNat]
  exact h

lemma edge_event {P : ℕ → Prop} (he : ∀ᶠ i in atTop, P i) :
    ∀ᶠ n : ℕ in atTop, ∀ Z ≥ startY n, ∀ i, Z < edge (i+1) → P i := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 he
  filter_upwards [eventually_ge_atTop (N^3)] with n hn Z hz i hu
  apply hN
  by_contra! hi
  exact (edge_big hz hu).not_ge ((Nat.pow_le_pow_left hi 3).trans hn)

lemma totalCost_power (j : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ Z ≥ startY n, ∃ i : ℕ, 0 < i ∧
      totalCost (endX n) Z (2^i) (2^(i^3)) (ap (indexR n)) (rate i) ≤ 1/(Real.log Z)^j := by
  filter_upwards [indexR_top.eventually W_linear,indexR_top.eventually cost_linear,
    regular_params,edge_event ((eventually_ge_atTop 500).and
      ((eventually_ge_atTop (2^30)).and (poly_params.and (poly_exp j))))]
    with n hw hc he hn Z hz
  have hh := he Z hz
  obtain ⟨i,hl,hu⟩ := edge_interval (show 1 ≤ Z from le_trans (by decide) hh.1)
  obtain ⟨hi,hg,hp,ht⟩ := hn Z hz i hu
  obtain ⟨ha,h1,h2⟩ := hp _ (edge_scale hg hz hu) hc hw
  have hx : 0 < endX n := lt_of_lt_of_le (by decide) (sizeR_two _)
  have h3 := poly_cost (ap_nn _) hx hi hl hu ha h1 h2
  have h4 := edge_upper (by omega) hu (by have := hh.1;omega)
  have h5 := mul_le_mul h3 (pow_le_pow_left₀ (log_nat_nonneg _) h4 j)
    (pow_nonneg (log_nat_nonneg _) j) (by positivity)
  refine ⟨i,by omega,?_⟩
  have hl' := sliceCost_pos.trans_le hh.2
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (↑(2^i:ℕ):ℝ))
  rw [one_mul,mul_right_comm]
  exact h5.trans ht
end PrimeLS

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace PrimeLS
open OMA.TotientPrimePairs
open scoped ArithmeticFunction.omega
variable {X V N U d p q t i : ℕ} {S : Finset ℕ}

open Beyond
theorem totalLoss_power (j : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ Z ≥ startY n, ∀ T R : ℕ → Finset ℕ,
      (∀ m ∈ cyclicInputs (endX n), Admissible (Z^2) (endX n) m (T m) (R m)) →
      totalLoss T R (endX n) Z ≤ mass (Icc 1 (endX n)) / (Real.log Z)^j := by
  filter_upwards [indexR_top.eventually ap_initial,regular_params,totalCost_power j]
    with n ha he h Z hz T R had
  obtain ⟨i,hi,hc⟩ := h Z hz
  obtain ⟨hz',hl⟩ := he Z hz
  have hx : 0 < endX n := lt_of_lt_of_le (by decide) (sizeR_two _)
  refine (total_bound had hz' hl hx (G:=2^(i^3)) (by positivity)
    (ap_nn _) ha (rate_nn _) (rate_ok hi) (by positivity)).trans ?_
  rw [←mul_one_div]
  exact mul_le_mul_of_nonneg_left hc (mass_nonneg _)

end PrimeLS

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace PrimeLS
open OMA.TotientPrimePairs
open scoped ArithmeticFunction.omega
variable {X V N U d p q t i : ℕ} {S : Finset ℕ}
open MarkRows Beyond
variable {Z m r u D : ℕ} {T R : Finset ℕ}

noncomputable def picks (V X m : ℕ) := (abovePrimes X (V^2000)).filter (fun q =>
  Cyclic (m*q) ∧ ∀ s ∈ m.primeFactors, s < q)

lemma picks_mem : q ∈ picks V X m ↔
    (q ≤ X ∧ q.Prime ∧ V^2000 < q) ∧ Cyclic (m*q) ∧ ∀ s ∈ m.primeFactors, s < q := by
  rw [picks,mem_filter,abovePrimes_spec]
lemma picks_marks (V X m : ℕ) : Marks V X (picks V X m) := by
  intro q hq
  obtain ⟨⟨hx,hp,hl⟩,_⟩ := picks_mem.mp hq
  exact ⟨hp,hl,hx⟩

def cap (X m q : ℕ) := min (q-1) (X/(m*q))
def layer (T : Finset ℕ) (a : ℕ) := T.filter (· ≤ a)
noncomputable def choices (V X m q : ℕ) := layer (picks V X m) (cap X m q)

lemma layer_mem {a : ℕ} : r ∈ layer T a ↔ r ∈ T ∧ r ≤ a := mem_filter
lemma layer_mono {a b : ℕ} (h : a ≤ b) : layer T a ⊆ layer T b :=
  fun _ hr => layer_mem.mpr ⟨(layer_mem.mp hr).1,(layer_mem.mp hr).2.trans h⟩

lemma choices_mem (hm : 0 < m) (hq : q ∈ picks V X m) :
    r ∈ choices V X m q ↔ r ∈ picks V X m ∧ r < q ∧ m*q*r ≤ X := by
  have hh := (picks_mem.mp hq).1.2.1.pos
  rw [choices,layer_mem,cap,le_min_iff,Nat.le_div_iff_mul_le (Nat.mul_pos hm hh),mul_comm r]
  have he : r ≤ q-1 ↔ r < q := by omega
  rw [he]

def Higher (u q : ℕ) := q ∈ u.primeFactors ∧ ∀ s ∈ u.primeFactors, s ≤ q

lemma Higher.unique {r : ℕ} (h : Higher u q) (h' : Higher u r) : q = r :=
  le_antisymm (h'.2 _ h.1) (h.2 _ h'.1)

lemma higher_mul (hm : 0 < m) (hq : q.Prime) (hh : ∀ s ∈ m.primeFactors, s ≤ q) :
    Higher (m*q) q := by
  have he : m*q ≠ 0 := (Nat.mul_pos hm hq.pos).ne'
  refine ⟨Nat.mem_primeFactors.mpr ⟨hq,dvd_mul_left ..,he⟩,?_⟩
  intro s hs
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hs
  exact (hp.dvd_mul.mp hd).elim (fun h => hh s (Nat.mem_primeFactors.mpr ⟨hp,h,hm.ne'⟩))
    (fun h => Nat.le_of_dvd hq.pos h)
end PrimeLS

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace PrimeLS
open OMA.TotientPrimePairs
open scoped ArithmeticFunction.omega
variable {X V N U d p q t i : ℕ} {S : Finset ℕ}
open MarkRows Beyond
variable {Z m r u D : ℕ} {T R : Finset ℕ}

abbrev Triple := Σ _m : ℕ, Σ _q : ℕ, ℕ
def value (x : Triple) := x.1*x.2.1*x.2.2
noncomputable def triples (V X : ℕ) : Finset Triple :=
  (cyclicInputs X).sigma fun m => (picks V X m).sigma (choices V X m)

lemma triples_mem : (⟨m,q,r⟩ : Triple) ∈ triples V X ↔
    m ∈ cyclicInputs X ∧ q ∈ picks V X m ∧ r ∈ choices V X m q := by
  simp [triples]

lemma first_max (hm : 0 < m) (hq : q ∈ picks V X m) (hr : r ∈ choices V X m q) :
    Higher (m*q*r) q ∧ Higher (m*r) r := by
  obtain ⟨hr,hlt,_⟩ := (choices_mem hm hq).mp hr
  obtain ⟨⟨_,hp,_⟩,_,hs⟩ := picks_mem.mp hq
  obtain ⟨⟨_,hp',_⟩,_,hs'⟩ := picks_mem.mp hr
  rw [mul_right_comm]
  have ht := higher_mul hm hp' (fun s h => (hs' s h).le)
  exact ⟨higher_mul (Nat.mul_pos hm hp'.pos) hp (fun s h => (ht.2 s h).trans hlt.le),ht⟩

lemma value_inj (V X : ℕ) : Set.InjOn value (triples V X) := by
  rintro ⟨m,q,r⟩ h ⟨u,a,b⟩ h' he
  obtain ⟨hm,hq,hr⟩ := triples_mem.mp h
  obtain ⟨hu,ha,hb⟩ := triples_mem.mp h'
  obtain ⟨h1,h2⟩ := first_max (cyclic_mem.mp hm).1.1 hq hr
  obtain ⟨h3,h4⟩ := first_max (cyclic_mem.mp hu).1.1 ha hb
  change m*q*r = u*a*b at he
  rw [he] at h1
  obtain rfl := h1.unique h3
  rw [mul_right_comm,mul_right_comm u] at he
  have hh := Nat.eq_of_mul_eq_mul_right (picks_mem.mp hq).1.2.1.pos he
  rw [hh] at h2
  obtain rfl := h2.unique h4
  have ht := (choices_mem (cyclic_mem.mp hm).1.1 hq).mp hr
  obtain rfl := Nat.eq_of_mul_eq_mul_right (picks_mem.mp ht.1).1.2.1.pos hh
  rfl
end PrimeLS

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace PrimeLS
open OMA.TotientPrimePairs
open scoped ArithmeticFunction.omega
variable {X V N U d p q t i : ℕ} {S : Finset ℕ}
open MarkRows Beyond
variable {Z m r u D : ℕ} {T R : Finset ℕ}

lemma top_remove (hu : u ∈ cyclicInputs X) (he : (marks U u).Nonempty) :
    ∃ k q, k ∈ cyclicInputs X ∧ q.Prime ∧ U < q ∧ k*q = u ∧
      (marks U u).card = (marks U k).card + 1 ∧ ∀ s ∈ k.primeFactors, s < q := by
  let q := (marks U u).max' he
  have hq : q ∈ marks U u := max'_mem _ _
  have hh := unmark hq
  obtain ⟨⟨hu0,hux⟩,hc⟩ := cyclic_mem.mp hu
  obtain ⟨⟨hp,hd⟩,hl⟩ := (marks_mem hu0).mp hq
  have ht : Cyclic (u/q*q) := by rwa [hh]
  have hk : u/q ∈ cyclicInputs X := cyclic_mem.mpr
    ⟨⟨Nat.div_pos (Nat.le_of_dvd hu0 hd) hp.pos,(Nat.div_le_self ..).trans hux⟩,hc.down (Nat.div_dvd_of_dvd hd)⟩
  refine ⟨u/q,q,hk,hp,hl,hh,?_,?_⟩
  · have ht' := marks_insert ht hp hl
    rw [hh] at ht'
    rw [ht',card_insert_of_notMem (fresh ht hp)]
  intro s hs
  by_contra! he'
  have hs' : s ∈ marks U (u/q) := mem_filter.mpr ⟨hs,hl.trans_le he'⟩
  have hsu : s ∈ marks U u := by
    have ht' := marks_insert ht hp hl
    rw [hh] at ht'
    rw [ht'];exact mem_insert_of_mem hs'
  have hh' : s ≤ q := le_max' _ _ hsu
  exact fresh ht hp ((le_antisymm hh' he') ▸ hs' : q ∈ marks U (u/q))

lemma all_cover (V X : ℕ) :
    cyclicInputs X ⊆ MarkRows.few X (V^2000) ∪ (triples V X).image value := by
  intro u hu
  by_cases he : (marks (V^2000) u).card < 2
  · exact mem_union_left _ (mem_filter.mpr ⟨hu,he⟩)
  obtain ⟨k,q,hk,hq,hl,h1,h2,h3⟩ := top_remove (U:=V^2000) hu (card_pos.mp (by omega))
  obtain ⟨m,r,hm,hr,hb,h4,h5,h6⟩ := top_remove (U:=V^2000) hk (card_pos.mp (by omega))
  have hv : m*q*r = u := by rw [mul_right_comm,h4,h1]
  obtain ⟨⟨hu0,hux⟩,hc⟩ := cyclic_mem.mp hu
  have hq' : q ∈ picks V X m := by
    have hd : m*q ∣ u := hv ▸ dvd_mul_right ..
    have hmk : m ∣ k := h4 ▸ dvd_mul_right ..
    exact picks_mem.mpr ⟨⟨(Nat.le_of_dvd hu0 ((dvd_mul_left ..).trans hd)).trans hux,hq,hl⟩,
      hc.down hd,fun s hs => h3 s (Nat.primeFactors_mono hmk ((show 0 < k from (cyclic_mem.mp hk).1.1).ne') hs)⟩
  refine mem_union_right _ (mem_image.mpr ⟨⟨m,q,r⟩,triples_mem.mpr
    ⟨hm,hq',(choices_mem (cyclic_mem.mp hm).1.1 hq').mpr ⟨?_,?_,hv.le.trans hux⟩⟩,hv⟩)
  · have hd : r ∣ u := hv ▸ dvd_mul_left ..
    exact picks_mem.mpr ⟨⟨(Nat.le_of_dvd hu0 hd).trans hux,hr,hb⟩,by rw [h4];exact (cyclic_mem.mp hk).2,h6⟩
  · exact h3 r (Nat.mem_primeFactors.mpr ⟨hr,h4 ▸ dvd_mul_left ..,((show 0 < k from (cyclic_mem.mp hk).1.1).ne')⟩)
end PrimeLS

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace PrimeLS
open OMA.TotientPrimePairs
open scoped ArithmeticFunction.omega
variable {X V N U d p q t i : ℕ} {S : Finset ℕ}
open MarkRows Beyond
variable {Z m r u D : ℕ} {T R : Finset ℕ}

noncomputable def wideRow (X p : ℕ) := (cyclicInputs X).filter fun u =>
  p < gapPrime u ∧ p ∣ gapPrime u

noncomputable def sector (V X m : ℕ) (P : ℕ → ℕ → Prop) :=
  ∑ q ∈ picks V X m, ∑ r ∈ choices V X m q,
    if P q r then 1/(q:ℝ)*(1/(r:ℝ)) else 0

lemma sector_true (V X m : ℕ) : sector V X m (fun _ _ => True) =
    ∑ q ∈ picks V X m, 1/(q:ℝ)*mass (choices V X m q) := by
  simp only [sector,if_true,mass,mul_sum]

lemma triple_sum (V X : ℕ) (P : ℕ → ℕ → ℕ → Prop) :
    (∑ m ∈ cyclicInputs X, sector V X m (P m)/m) =
      mass (((triples V X).filter (fun z => P z.1 z.2.1 z.2.2)).image value) := by
  rw [mass,sum_image (Set.InjOn.mono (filter_subset ..) (value_inj V X)),sum_filter,triples,
    sum_sigma]
  apply sum_congr rfl
  intro m hm
  rw [sum_sigma,sector,sum_div]
  apply sum_congr rfl
  intro q hq
  rw [sum_div]
  apply sum_congr rfl
  intro r hr
  simp only [value,Nat.cast_mul]
  split <;> simp [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]

lemma mass_sectors (V X : ℕ) :
    mass (cyclicInputs X) ≤ mass (MarkRows.few X (V^2000)) +
      ∑ m ∈ cyclicInputs X, sector V X m (fun _ _ => True)/m := by
  have hh := (mass_mono (all_cover V X)).trans (mass_union_le ..)
  rw [triple_sum V X (fun _ _ _ => True)]
  simpa using hh

lemma wide_sectors (V X p : ℕ) :
    (∑ m ∈ cyclicInputs X, sector V X m (Proper m p)/m) ≤ mass (wideRow X p) := by
  rw [triple_sum V X (fun m => Proper m p)]
  apply mass_mono
  intro u hu
  obtain ⟨⟨m,q,r⟩,hz,rfl⟩ := mem_image.mp hu
  obtain ⟨hz,hc,hh,hp⟩ := mem_filter.mp hz
  obtain ⟨hm,hq,hr⟩ := triples_mem.mp hz
  have h0 := (cyclic_mem.mp hm).1.1
  have hle := (choices_mem h0 hq).mp hr
  exact mem_filter.mpr ⟨cyclic_mem.mpr ⟨⟨Nat.mul_pos (Nat.mul_pos h0 (picks_marks V X m q hq).1.pos)
    (picks_marks V X m r hle.1).1.pos,hle.2.2⟩,hc⟩,hh,hp⟩

end PrimeLS

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace PrimeLS
open OMA.TotientPrimePairs
open scoped ArithmeticFunction.omega
variable {X V N U d p q t i : ℕ} {S : Finset ℕ}
open MarkRows Beyond
variable {Z m r u D : ℕ} {T R : Finset ℕ}

noncomputable def bin (u : ℝ) (V X m q : ℕ) :=
  ⌊u * mass (choices V X m q)⌋₊
noncomputable def group (u : ℝ) (V X i m : ℕ) :=
  (picks V X m).filter fun q => bin u V X m q = i

noncomputable def floorCap (u : ℝ) (V X i m : ℕ) :=
  let F := (group u V X i m).image (cap X m)
  if h : F.Nonempty then F.min' h else 0
noncomputable def bottom (u : ℝ) (V X i m : ℕ) :=
  layer (picks V X m) (floorCap u V X i m)

variable {u : ℝ}
lemma cap_exists (hq : q ∈ group u V X i m) :
    ∃ a ∈ group u V X i m, floorCap u V X i m = cap X m a ∧ cap X m a ≤ cap X m q := by
  let F := (group u V X i m).image (cap X m)
  have ht : cap X m q ∈ F := mem_image_of_mem _ hq
  have hh : F.Nonempty := ⟨_,ht⟩
  obtain ⟨a,ha,he⟩ := mem_image.mp (min'_mem F hh)
  exact ⟨a,ha,(dif_pos hh).trans he.symm,he.le.trans (min'_le _ _ ht)⟩

lemma bottom_sub (hq : q ∈ group u V X i m) :
    bottom u V X i m ⊆ choices V X m q := by
  obtain ⟨a,ha,he,h⟩ := cap_exists hq
  exact layer_mono (he.le.trans h)

lemma bottom_approx (hu : 0 < u) (hq : q ∈ group u V X i m) :
    mass (choices V X m q) ≤ mass (bottom u V X i m) + 1/u := by
  obtain ⟨a,ha,he,_⟩ := cap_exists hq
  have h1 := Nat.lt_floor_add_one (u * mass (choices V X m q))
  have h2 := Nat.floor_le (mul_nonneg hu.le (mass_nonneg (choices V X m a)))
  have h3 : ⌊u*mass (choices V X m q)⌋₊ = ⌊u*mass (choices V X m a)⌋₊ :=
    (mem_filter.mp hq).2.trans (mem_filter.mp ha).2.symm
  rw [h3] at h1
  rw [bottom,he]
  apply le_of_mul_le_mul_left _ hu
  rw [mul_add,mul_one_div_cancel hu.ne']
  exact h1.le.trans (add_le_add h2 le_rfl)
end PrimeLS

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace PrimeLS
open OMA.TotientPrimePairs
open scoped ArithmeticFunction.omega
variable {X V N U d p q t i : ℕ} {S : Finset ℕ}
open MarkRows Beyond
variable {Z m r u D : ℕ} {T R : Finset ℕ}

variable {c A : ℝ}
lemma group_admissible (c : ℝ) (V X i m : ℕ) (hm : 0 < m) :
    Admissible V X m (group c V X i m) (bottom c V X i m) := by
  have hg : group c V X i m ⊆ picks V X m := filter_subset ..
  have hb : bottom c V X i m ⊆ picks V X m := filter_subset ..
  refine ⟨(picks_marks V X m).sub hg,(picks_marks V X m).sub hb,?_,
    fun _ hq => (picks_mem.mp (hg hq)).2.1,fun _ hr => (picks_mem.mp (hb hr)).2.1⟩
  intro q hq r hr
  exact ((choices_mem hm (hg hq)).mp (bottom_sub hq hr)).2.1.ne'

noncomputable def labels (c A : ℝ) := range (⌊c*A⌋₊ + 1)

lemma labels_bound (hc : 0 ≤ c) (ha : 0 ≤ A) :
    ((labels c A).card:ℝ) ≤ c*A + 1 := by
  rw [labels,card_range,Nat.cast_add_one]
  exact add_le_add (Nat.floor_le (mul_nonneg hc ha)) le_rfl

lemma group_split (hc : 0 ≤ c) (h : ProgressionBound X 1 A (fun q => 1/(q:ℝ)))
    (V m : ℕ) (f : ℕ → ℝ) :
    ∑ q ∈ picks V X m, f q = ∑ i ∈ labels c A, ∑ q ∈ group c V X i m, f q := by
  have ht (q) (hq : q ∈ picks V X m) : bin c V X m q ∈ labels c A :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (mul_le_mul_of_nonneg_left
      ((mass_mono (show choices V X m q ⊆ picks V X m from filter_subset ..)).trans
        ((picks_marks V X m).mass_bound h)) hc)))
  exact (sum_fiberwise_of_maps_to (g:=bin c V X m) ht f).symm

lemma sector_lower (hc : 0 ≤ c) (h : ProgressionBound X 1 A (fun q => 1/(q:ℝ)))
    (V m : ℕ) (P : ℕ → ℕ → Prop) :
    (∑ i ∈ labels c A, pairs (group c V X i m) (bottom c V X i m) P) ≤
      sector V X m P := by
  rw [sector,group_split hc h]
  exact sum_le_sum fun i _ => sum_le_sum fun q hq =>
    sum_le_sum_of_subset_of_nonneg (bottom_sub hq) (fun _ _ _ => by split <;> positivity)

lemma sector_upper (hc : 0 < c) (h : ProgressionBound X 1 A (fun q => 1/(q:ℝ))) (V m : ℕ) :
    sector V X m (fun _ _ => True) ≤
      (∑ i ∈ labels c A, mass (group c V X i m) * mass (bottom c V X i m)) + A/c := by
  rw [sector_true]
  refine le_trans (b:=(∑ i ∈ labels c A, mass (group c V X i m) * mass (bottom c V X i m)) +
    mass (picks V X m)/c) ?_ (add_le_add le_rfl
    (div_le_div_of_nonneg_right ((picks_marks V X m).mass_bound h) hc.le))
  rw [group_split hc.le h,show mass (picks V X m) = ∑ i ∈ labels c A, mass (group c V X i m)
    from group_split hc.le h V m (fun q => 1/(q:ℝ)),sum_div,←sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [show mass (group c V X i m) = ∑ q ∈ group c V X i m, 1/(q:ℝ) from rfl,
    sum_mul,sum_div,←sum_add_distrib]
  refine sum_le_sum fun q hq => (mul_le_mul_of_nonneg_left (bottom_approx hc hq) (by positivity)).trans ?_
  exact le_of_eq (by ring)
end PrimeLS

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace PrimeLS
open OMA.TotientPrimePairs
open scoped ArithmeticFunction.omega
variable {X V N U d p q t i : ℕ} {S : Finset ℕ}
open MarkRows Beyond
variable {Z m r u D : ℕ} {T R : Finset ℕ}

variable {c A : ℝ}
lemma loss_cover (T R : Finset ℕ) (m : ℕ) {E : Finset ℕ} (hs : S ⊆ E) :
    fare S * (mass T * mass R) ≤ countProper T R S m + loss T R E m := by
  rw [fare,sum_mul,countProper]
  refine le_trans (b:=(∑ p ∈ S, pairs T R (Proper m p)) + loss T R S m)
    ?_ (add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => le_max_left ..)))
  rw [loss,←sum_add_distrib]
  apply sum_le_sum
  intro p _
  rw [one_div,inv_mul_eq_div,excess,neg_sub]
  exact sub_le_iff_le_add'.mp (le_max_right ..)

noncomputable def sectorLoss (c A : ℝ) (V X Z m : ℕ) :=
  ∑ i ∈ labels c A, loss (group c V X i m) (bottom c V X i m) (abovePrimes V Z) m

lemma sector_charge (hz : 2 ≤ Z) (hl : sliceCost ≤ Real.log Z) (hs : S ⊆ abovePrimes (Z^2) Z)
    (hc : 0 < c) (ha : 0 ≤ A) (h : ProgressionBound X 1 A (fun q => 1/(q:ℝ))) (m : ℕ) :
    fare S * sector (Z^2) X m (fun _ _ => True) ≤
      (∑ p ∈ S, sector (Z^2) X m (Proper m p)) + sectorLoss c A (Z^2) X Z m + 4*(A/c) := by
  have hh := mul_le_mul_of_nonneg_left (sector_upper hc h (Z^2) m) (fare_nn hs)
  rw [mul_add,mul_sum] at hh
  refine hh.trans (add_le_add ?_ (mul_le_mul_of_nonneg_right (fare_bound hz hl hs)
    (div_nonneg ha hc.le)))
  have he := sum_le_sum (s:=labels c A) (fun i _ => loss_cover (group c (Z^2) X i m)
    (bottom c (Z^2) X i m) m hs)
  rw [sum_add_distrib] at he
  refine he.trans (add_le_add ?_ le_rfl)
  unfold countProper
  rw [sum_comm]
  exact sum_le_sum fun p _ => sector_lower hc.le h _ _ _

def Effective (X Z : ℕ) (b : ℝ) := ∀ T R : ℕ → Finset ℕ,
    (∀ m ∈ cyclicInputs X, Admissible (Z^2) X m (T m) (R m)) →
      totalLoss T R X Z ≤ b

lemma sectorLoss_bound (hc : 0 ≤ c) (ha : 0 ≤ A) {b : ℝ} (hb : 0 ≤ b)
    (he : Effective X Z b) :
    (∑ m ∈ cyclicInputs X, sectorLoss c A (Z^2) X Z m / m) ≤ (c*A+1)*b := by
  simp only [sectorLoss,sum_div]
  rw [sum_comm]
  have h1 := sum_le_sum (s:=labels c A) fun i _ => he (group c (Z^2) X i) (bottom c (Z^2) X i)
    (fun m hm => group_admissible _ _ _ _ _ (cyclic_mem.mp hm).1.1)
  rw [sum_const,nsmul_eq_mul] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (labels_bound hc ha) hb)
end PrimeLS

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace PrimeLS
open OMA.TotientPrimePairs
open scoped ArithmeticFunction.omega
variable {X V N U d p q t i : ℕ} {S : Finset ℕ}
open MarkRows Beyond
variable {Z m r u D : ℕ} {T R : Finset ℕ}

variable {c A b : ℝ}

lemma cyclic_mass_le (X : ℕ) : mass (cyclicInputs X) ≤ mass (Icc 1 X) := mass_mono (filter_subset ..)

lemma aggregate (hz : 2 ≤ Z) (hl : sliceCost ≤ Real.log Z) (hs : S ⊆ abovePrimes (Z^2) Z)
    (hc : 0 < c) (ha : 0 ≤ A) (h : ProgressionBound X 1 A (fun q => 1/(q:ℝ)))
    (hb : 0 ≤ b) (he : Effective X Z b) :
    fare S * mass (cyclicInputs X) ≤ (∑ p ∈ S, mass (wideRow X p)) +
      4 * mass (MarkRows.few X ((Z^2)^2000)) + (c*A+1)*b + 4*(A/c)*mass (Icc 1 X) := by
  have hh := mul_le_mul_of_nonneg_left (mass_sectors (Z^2) X) (fare_nn hs)
  have ht := sum_le_sum (s:=cyclicInputs X) fun m _ => div_le_div_of_nonneg_right
    (sector_charge hz hl hs hc ha h m) (Nat.cast_nonneg (α:=ℝ) m)
  simp only [add_div,sum_add_distrib,sum_div,mul_div_assoc (fare S)] at ht
  have hh' := mul_le_mul_of_nonneg_right (fare_bound hz hl hs)
    (mass_nonneg (MarkRows.few X ((Z^2)^2000)))

  have hh1 := sectorLoss_bound hc.le ha hb he
  have hh2 := sum_le_sum (s:=S) fun p _ => wide_sectors (Z^2) X p
  have hh3 := mul_le_mul_of_nonneg_left (cyclic_mass_le X)
    (show 0 ≤ 4*(A/c) by positivity)
  rw [mass,mul_sum] at hh3
  simp only [mul_one_div] at hh3
  rw [←mul_sum,sum_comm (t:=S)] at ht
  linarith only [hh,ht,hh',hh1,hh2,hh3]

noncomputable def uncovered (X Z : ℕ) :=
  ∑ p ∈ abovePrimes (Z^2) Z, max 0 (mass (cyclicInputs X)/((p:ℝ)-1) - mass (wideRow X p))

lemma uncovered_eq (X Z : ℕ) :
    ∃ S ⊆ abovePrimes (Z^2) Z,
      uncovered X Z = fare S * mass (cyclicInputs X) - ∑ p ∈ S, mass (wideRow X p) := by
  let f (p : ℕ) := mass (cyclicInputs X)/((p:ℝ)-1) - mass (wideRow X p)
  refine ⟨(abovePrimes (Z^2) Z).filter (fun p => 0 < f p),filter_subset ..,?_⟩
  rw [fare,sum_mul,←sum_sub_distrib,sum_filter]
  apply sum_congr rfl
  intro p _
  rw [one_div,inv_mul_eq_div]
  split
  next h => exact max_eq_right (le_of_lt h)
  next h => exact max_eq_left (not_lt.mp h)

end PrimeLS

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace PrimeLS
open OMA.TotientPrimePairs
open scoped ArithmeticFunction.omega
variable {X V N U d p q t i : ℕ} {S : Finset ℕ}
open MarkRows Beyond
variable {Z m r u D : ℕ} {T R : Finset ℕ}

lemma account {l A M : ℝ} (hl : 6 ≤ l) (ha : A ≤ l^11) (hm : 0 ≤ M) (j : ℕ) :
    (l^(j+12)*A+1) * (M/l^(j+12+11+1+j)) + 4*(A/l^(j+12))*M ≤ M/l^j := by
  have h0 : 0 < l := by linarith
  have hh : l^(j+12)*A+1 ≤ 2*(l^(j+12)*l^11) := by
    have h1 := one_le_pow₀ (show 1 ≤ l by linarith) (n:=j+12+11)
    rw [pow_add _ (j+12)] at h1
    linarith only [h1,mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ l^(j+12))]
  refine (add_le_add (mul_le_mul_of_nonneg_right hh (by positivity))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ha
      (by positivity)) (by norm_num : (0:ℝ)≤4)) hm)).trans ?_
  rw [show j+12+11+1+j = (j+12)+11+(j+1) by omega,pow_add _ (j+12+11),pow_add _ (j+12),
    pow_add _ j 12,pow_succ l j]
  field_simp
  nlinarith

lemma log_params : ∀ᶠ n : ℕ in atTop, ∀ Z ≥ startY n,
    6 ≤ Real.log Z ∧ ap (indexR n) ≤ (Real.log Z)^11 := by
  filter_upwards [eventually_ge_atTop 6,regular_params,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (100*(bandBase:ℝ)))]
    with n hn hr ha Z hz
  have hu := (hr _ le_rfl).1
  have he := (startY_log n).trans (Real.log_le_log (by positivity) (Nat.cast_le.mpr hz))
  refine ⟨le_trans (by exact_mod_cast hn : (6:ℝ) ≤ n) he,?_⟩
  rw [ap,indexR_eq,Nat.cast_pow,show (Real.log Z)^11 = Real.log Z*(Real.log Z)^10 by rw [pow_succ']]
  exact mul_le_mul (le_trans ha he) (pow_le_pow_left₀ (by positivity) he _) (by positivity)
    (log_nat_nonneg _)

theorem unmarked (j : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ Z ≥ startY n, uncovered (endX n) Z ≤
      4 * mass (MarkRows.few (endX n) ((Z^2)^2000)) + mass (Icc 1 (endX n))/(Real.log Z)^j := by
  filter_upwards [totalLoss_power (j+12+11+1+j),regular_params,log_params,indexR_top.eventually ap_initial]
    with n he hp hl ha Z hz
  obtain ⟨S,hs,ht⟩ := uncovered_eq (endX n) Z
  obtain ⟨hz',hs'⟩ := hp _ hz
  obtain ⟨h6,hu⟩ := hl _ hz
  have h0 : 0 < Real.log Z := by linarith
  have he' : Effective (endX n) Z (mass (Icc 1 (endX n))/(Real.log Z)^(j+12+11+1+j)) := he Z hz
  have hh := aggregate hz' hs' hs (by positivity : 0 < (Real.log Z)^(j+12)) (ap_nn _) ha
    (div_nonneg (mass_nonneg _) (by positivity)) he'
  have hl' := account h6 hu (mass_nonneg (Icc 1 (endX n))) j
  unfold endX at ht hl' hh ⊢
  linarith only [hh,hl',ht]
end PrimeLS

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace PrimeLS
open OMA.TotientPrimePairs
open scoped ArithmeticFunction.omega
variable {X V N U d p q t i : ℕ} {S : Finset ℕ}
open MarkRows Beyond
variable {Z m r u D : ℕ} {T R : Finset ℕ}

noncomputable def earlier (X p : ℕ) := (cyclicInputs X).filter fun k =>
  2 ≤ gapPrime k ∧ ¬clear (p-1) (gapPrime k)

noncomputable def shared (X p : ℕ) := (wideRow X p).filter fun k =>
  ¬clear (p-1) (gapPrime k)

lemma wide_partition (hp : p.Prime) (X : ℕ) :
    mass (gapRow X p) + mass (shared X p) = mass (wideRow X p) := by
  have he : gapRow X p = (wideRow X p).filter fun k => clear (p-1) (gapPrime k) := by
    ext k
    simp only [gapRow,feed,wideRow,mem_filter]
    have := hp.two_le
    grind
  rw [he,shared,mass,mass,mass]
  exact sum_filter_add_sum_filter_not ..

lemma unit_out (k : ℕ) (h : 2 ≤ gapPrime k) : k ≠ 1 := by
  unfold gapPrime at h;omega

lemma earlier_bound (hx : 1 ≤ X) (p : ℕ) :
    mass (earlier X p) + passed X (p-1) ≤ mass (cyclicInputs X) := by
  have hi : 1 ∈ cyclicInputs X := cyclic_mem.mpr ⟨⟨le_rfl,hx⟩,squarefree_one,Nat.coprime_one_left _⟩
  have he : 1 ∉ feed X (p-1) :=
    fun h => unit_out _ (mem_filter.mp h).2.1 rfl
  have hs : earlier X p ∪ insert 1 (feed X (p-1)) ⊆ cyclicInputs X :=
    union_subset (filter_subset ..) (insert_subset hi (filter_subset ..))
  have hd : Disjoint (earlier X p) (insert 1 (feed X (p-1))) := by
    rw [disjoint_left]
    intro k hk hu
    obtain ⟨_,ha,hb⟩ := mem_filter.mp hk
    rcases mem_insert.mp hu with he|he
    · exact unit_out k ha he
    exact hb (mem_filter.mp he).2.2
  have ht := mass_mono hs
  rw [mass,sum_union hd,sum_insert he,Nat.cast_one,div_one] at ht
  exact ht

noncomputable def drift (X p : ℕ) :=
  max 0 (mass (shared X p) - mass (earlier X p)/((p:ℝ)-1))
noncomputable def raw (X p : ℕ) :=
  max 0 (mass (cyclicInputs X)/((p:ℝ)-1) - mass (wideRow X p))

lemma drift_nn (X p : ℕ) : 0 ≤ drift X p := le_max_left ..
lemma raw_nn (X p : ℕ) : 0 ≤ raw X p := le_max_left ..
end PrimeLS

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace PrimeLS
open OMA.TotientPrimePairs
open scoped ArithmeticFunction.omega
variable {X V N U d p q t i : ℕ} {S : Finset ℕ}
open MarkRows Beyond
variable {Z m r u D : ℕ} {T R : Finset ℕ}

lemma row_price (hx : 2 ≤ X) (hp : p.Prime) :
    portion X (p-1) * mass (ordinaryRow X p) ≤ passed X (p-1)/((p:ℝ)-1) := by
  have hh := (le_div_iff₀ (usual_pos hx (p-1))).mp
    (show portion X (p-1) ≤ passed X (p-1)/usual X (p-1) from min_le_right ..)
  have ht := mul_le_mul_of_nonneg_left (d_over X hp) (portion_nn X (p-1))
  have he : 0 < (p:ℝ)-1 := by exact sub_pos.mpr (by exact_mod_cast hp.one_lt)
  refine ht.trans (le_trans (b:=(portion X (p-1)*usual X (p-1))/(p:ℝ))
    (le_of_eq (by ring)) ?_)
  exact div_le_div₀ (zero_le_one.trans (passed_one ..)) hh he (sub_le_self _ zero_le_one)

lemma row_defect (hx : 2 ≤ X) (hp : p.Prime) :
    portion X (p-1) * mass (ordinaryRow X p) - mass (gapRow X p) ≤ raw X p + drift X p := by
  have he : 0 < (p:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hp.one_lt)
  have hh := div_le_div_of_nonneg_right (earlier_bound (show 1 ≤ X by omega) p) he.le
  rw [add_div] at hh
  refine le_trans ?_ (add_le_add (le_max_right ..) (le_max_right ..))
  linarith only [hh,row_price hx hp,wide_partition hp X]

noncomputable def correlation (X Z : ℕ) := ∑ p ∈ primeSlice Z (Z^2), drift X p

lemma primes_eq (Z V : ℕ) : primeSlice Z V = abovePrimes V Z := by
  ext p;rw [mem_primeSlice,abovePrimes_spec];tauto

lemma shortfall_split (hx : 2 ≤ X) (Z : ℕ) :
    (∑ p ∈ primeSlice Z (Z^2), shortfall X p) ≤
      (uncovered X Z + correlation X Z)/usual X (Z^2) := by
  have hu := usual_pos hx (Z^2)
  have hh : uncovered X Z = ∑ p ∈ primeSlice Z (Z^2), raw X p := by rw [primes_eq];rfl
  rw [hh,correlation,←sum_add_distrib,sum_div]
  apply sum_le_sum
  intro p hp
  obtain ⟨_,hl,hp⟩ := mem_primeSlice.mp hp
  have he := add_nonneg (raw_nn X p) (drift_nn X p)
  exact max_le (div_nonneg he hu.le) (div_le_div₀ he (row_defect hx hp) hu (usual_anti X hl))

lemma correlation_step (hx : 2 ≤ X) (hl : 4 ≤ Real.log X) (Z : ℕ)
    (h : AllHit X Z (Z^2)) :
    portion X (Z^2) - portion X Z ≤
      (uncovered X Z + correlation X Z)/usual X (Z^2) + feeLoss X Z (Z^2) := by
  have hh := sum_le_sum (s:=primeSlice Z (Z^2)) (fun p hp =>
    portion_step hx hl (mem_primeSlice.mp hp).2.2 (h p hp))
  have ht := primeStep_sum (Nat.le_self_pow (by decide : 2 ≠ 0) Z) (f:=portion X)
    (fun p _ _ hp => by simp only [portion,passed,usual,Beyond.pool,feed,clear_same hp])
  rw [ht,sum_add_distrib] at hh
  exact hh.trans (add_le_add (shortfall_split hx Z) le_rfl)
end PrimeLS

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace PrimeLS
open OMA.TotientPrimePairs
open scoped ArithmeticFunction.omega
variable {X V N U d p q t i : ℕ} {S : Finset ℕ}
open MarkRows Beyond
variable {Z m r u D : ℕ} {T R : Finset ℕ}

noncomputable def c₁ := 4 * Real.exp 6 * 4001 * 13
noncomputable def c₂ := 12 * Real.exp 6

lemma few_bound (hx : 2 ≤ X) (hz : 2 ≤ Z) (hl : 1 ≤ Real.log Z)
    {R : ℕ} (hr : 1 ≤ R) (hp : mass (Nat.primesLE X) ≤ 5*R + 7) :
    4*mass (MarkRows.few X ((Z^2)^2000)) ≤ c₁ * R * Real.log Z := by
  have h2 := hz.trans ((Nat.le_self_pow (by decide : 2 ≠ 0) Z).trans
    (Nat.le_self_pow (by decide : 2000 ≠ 0) _))
  have he := MarkRows.few_mass (show 0 < X by omega) h2
  rw [Nat.cast_pow,Nat.cast_pow,Real.log_pow,Real.log_pow] at he
  push_cast at he
  have h1 : 1+mass (Nat.primesLE X) ≤ 13*R :=
    by linarith [show (1:ℝ) ≤ R by exact_mod_cast hr]
  have h3 : 1+2000*(2*Real.log Z) ≤ 4001*Real.log Z := by linarith
  have hu := mul_le_mul (mul_le_mul_of_nonneg_left h3 (Real.exp_pos 6).le) h1
    (add_nonneg zero_le_one (mass_nonneg _)) (by positivity)
  unfold c₁
  linarith only [he,hu]

lemma compare_pool (hx : 2 ≤ X) (hl : 4 ≤ Real.log X) (hz : 2 ≤ Z) (h : 1 ≤ Real.log Z) :
    Real.log X ≤ c₂ * Real.log Z * usual X (Z^2) := by
  have he := MarkRows.ratio_smooth (hz.trans (Nat.le_self_pow (by decide : 2 ≠ 0) Z))
  rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] at he
  have h1 : smoothRatio (Nat.primesLE (Z^2)) ≤ 6*Real.exp 6*Real.log Z := by
    linarith only [he,Real.exp_pos 6,mul_le_mul_of_nonneg_left h (Real.exp_pos 6).le]
  have hu := (log_half hx).trans (add_le_add (usual_lower hx (Z^2)) le_rfl)
  unfold c₂
  linarith only [hu,hl,mul_le_mul_of_nonneg_right h1 (usual_pos hx (Z^2)).le]
end PrimeLS

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace PrimeLS
open OMA.TotientPrimePairs
open scoped ArithmeticFunction.omega
variable {X V N U d p q t i : ℕ} {S : Finset ℕ}
open MarkRows Beyond
variable {Z m r u D : ℕ} {T R : Finset ℕ}

lemma small_marks {R l L U : ℝ} (hr : 0 < R) (hl : 0 < l) (hk : 2*c₁*c₂ ≤ R^2)
    (hn : R^6*l^2 ≤ L) (hu : L ≤ c₂*l*U) :
    2*(c₁*R*l) ≤ 1/R^3 * U := by
  have hc : 0 < c₂ := by unfold c₂;positivity
  rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (mul_pos hc hl)
  linarith only [hn,hu,mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ R^4*l^2)]

lemma small_direct {l L U M : ℝ} (hl : 0 < l) (hk : 4*c₂ ≤ l^2)
    (hu : L ≤ c₂*l*U) (hm : M ≤ 2*L) (hh : 0 ≤ U) :
    2*(M/l^14) ≤ 1/l^11 * U := by
  rw [←mul_div_assoc,one_div,inv_mul_eq_div,div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : 2*M ≤ l^3*U := by
    linarith only [hm,hu,mul_le_mul_of_nonneg_right hk (mul_nonneg hl.le hh)]
  linarith only [mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ l^11)]

def Early (n Z : ℕ) := (indexR n:ℝ)^6*(Real.log Z)^2 ≤ Real.log (endX n)

lemma huge_params : ∀ᶠ n : ℕ in atTop, 1 ≤ indexR n ∧ 2*c₁*c₂ ≤ (indexR n:ℝ)^2 ∧
    ∀ Z ≥ startY n, 1 ≤ Real.log Z ∧ 4*c₂ ≤ (Real.log Z)^2 := by
  have ht := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp indexR_top
  filter_upwards [indexR_top.eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_ge_atTop (2*c₁*c₂)),log_params,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (4*c₂)),regular_params]
    with n h1 hh hl hn hr
  refine ⟨h1,le_trans hh (le_self_pow₀ (Nat.one_le_cast.mpr h1) (by decide)),?_⟩
  intro Z hz
  have h6 := (hl Z hz).1
  have h0 := (hr _ le_rfl).1
  have hi : 1 ≤ Real.log Z := by linarith
  have h3 := (startY_log n).trans (Real.log_le_log (by positivity) (Nat.cast_le.mpr hz))
  exact ⟨hi,hn.trans (h3.trans (le_self_pow₀ hi (by decide)))⟩

end PrimeLS

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace PrimeLS
open OMA.TotientPrimePairs
open scoped ArithmeticFunction.omega
variable {X V N U d p q t i : ℕ} {S : Finset ℕ}
open MarkRows Beyond
variable {Z m r u D : ℕ} {T R : Finset ℕ}

theorem early_bound : ∀ᶠ n : ℕ in atTop, ∀ Z ≥ startY n, Early n Z →
    2 * uncovered (endX n) Z ≤ margin 1 (indexR n) Z * usual (endX n) (Z^2) := by
  filter_upwards [huge_params,regular_params,unmarked 14,indexR_top.eventually prime_mass_scale,
    indexR_top.eventually (log_size_top.eventually (eventually_ge_atTop 4))]
    with n hh hp he hu hl Z hz hn
  obtain ⟨hr,hk,hs⟩ := hh
  obtain ⟨h1,h2⟩ := hs _ hz
  have h3 := (hp _ hz).1
  have hx : 2 ≤ endX n := sizeR_two _
  have hl' : 4 ≤ Real.log (endX n) := hl
  have h4 := few_bound hx h3 h1 hr hu
  have h5 := compare_pool hx hl' h3 h1
  have h6 := small_marks (Nat.cast_pos.mpr (show 0 < indexR n from hr)) (zero_lt_one.trans_le h1)
    hk hn h5
  have h7 : mass (Icc 1 (endX n)) ≤ 2*Real.log (endX n) := by
    refine (mass_sides (by omega : 0 < endX n)).2.trans ?_
    linarith only [hl']
  have h8 := small_direct (zero_lt_one.trans_le h1) h2 h5 h7 (usual_pos hx _).le
  rw [margin,tol]
  linarith only [h4,h6,h8,he Z hz]

def Mild (n Z : ℕ) := 2 * correlation (endX n) Z ≤
    margin 1 (indexR n) Z * usual (endX n) (Z^2)

def Regular (n Z : ℕ) := (Early n Z → Mild n Z) ∧ (¬Early n Z → Loose 1 (indexR n) (endX n) Z)

lemma split_gain {n : ℕ} (hl : 4 ≤ Real.log (endX n)) (hz : 2 ≤ Z)
    (he : Early n Z → 2 * uncovered (endX n) Z ≤ margin 1 (indexR n) Z * usual (endX n) (Z^2))
    (h : AllHit (endX n) Z (Z^2)) (ha : Regular n Z) :
    portion (endX n) (Z^2) - portion (endX n) Z ≤
      margin 1 (indexR n) Z + 2*feeLoss (endX n) Z (Z^2) := by
  have hx : 2 ≤ endX n := sizeR_two _
  by_cases ht : Early n Z
  · have h1 := he ht
    have h2 := ha.1 ht
    unfold Mild at h2
    refine (correlation_step hx hl Z h).trans (add_le_add ?_ ?_)
    · rw [div_le_iff₀ (usual_pos hx _)]
      linarith only [h1,h2]
    linarith only [feeLoss_nn (endX n) Z (Z^2)]
  exact gain_loose zero_le_one hx hl hz h (ha.2 ht)
end PrimeLS

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312
open scoped Classical

namespace PrimeLS
open OMA.TotientPrimePairs
open scoped ArithmeticFunction.omega
variable {X V N U d p q t i : ℕ} {S : Finset ℕ}
open MarkRows Beyond
variable {Z m r u D : ℕ} {T R : Finset ℕ}
theorem generic_sum {B : ℝ} {R t : ℕ} (hb : 0 ≤ B) (hx : 2 ≤ X) (hl : 4 ≤ Real.log X)
    (hz : 2 ≤ Z) (hy : Z ≤ X/2) (h : AllHit X Z (X/2))
    (ha : ∀ m ≥ Z, m^2 ≤ X/2 → AllHit X m (m^2) → portion X (m^2) - portion X m ≤
      margin B R m + 2*feeLoss X m (m^2))
    (ht : Real.log X ≤ 2^t * Real.log Z) :
    1 - portion X Z ≤ 2*tol B Z + (t:ℝ)*(B/(R:ℝ)^3) + 2*feeLoss X Z (X/2) := by
  induction t generalizing Z with
  | zero =>
    have h1 := last_band hx hl hy (square_term hx hz ht) h
    push_cast
    linarith only [h1,tol_nn hb Z,feeLoss_nn X Z (X/2)]
  | succ t ih =>
    rcases lt_or_ge (X/2) (Z^2) with hu|hu
    · have ha : 0 ≤ ((t+1:ℕ):ℝ)*(B/(R:ℝ)^3) := by positivity
      linarith only [ha,tol_nn hb Z,last_band hx hl hy hu h,feeLoss_nn X Z (X/2)]
    have hg := Nat.le_self_pow (by decide : 2 ≠ 0) Z
    have h1 := ha Z le_rfl hu (h.weaken le_rfl hu)
    have h3 := ih (hz.trans hg) hu (h.weaken hg le_rfl) (fun m hm => ha m (hg.trans hm))
      (square_remaining ht)
    unfold margin at h1
    push_cast
    linarith only [h1,h3,tol_square hb hz,feeLoss_add X hg hu]

lemma mixed_counter :
    ∀ᶠ n : ℕ in atTop, UniformMod (2^(JointSieve.slow n)) →
      AllHit (endX n) (startY n) (endX n/2) →
      ∃ Z ≥ startY n, Z^2 ≤ endX n/2 ∧ ¬ Regular n Z := by
  have hb : (0:ℝ) < 1 := zero_lt_one
  filter_upwards [early_bound,portion_start,startY_le,startY_top.eventually (eventually_ge_atTop 2),
    eventually_ge_atTop 1,indexR_top.eventually log_size_upper,
    indexR_top.eventually (log_size_top.eventually (eventually_ge_atTop 4)),
    indexR_top.eventually price_bounds,indexR_top.eventually feeLoss_tiny,
    indexR_top.eventually (square_tiny hb),tol_small hb]
    with n h0 h1 hy hz hn hs hl hp he hq ht hu hh
  by_contra! ha
  have hd := generic_sum (R:=indexR n) hb.le (sizeR_two (indexR n)) hl hz hy hh
    (fun m hm hm' h => split_gain hl (hz.trans hm) (h0 m hm) h (ha m hm hm')) (sq_start n hn hs)
  have hh' := mul_le_mul_of_nonneg_left hd (zero_le_one.trans hp.1)
  have hh1 := h1 hu
  have hhe := he (startY n)
  have ht' := mul_le_mul_of_nonneg_right (Real.one_le_exp (by norm_num : (0:ℝ) ≤ 4))
    (mul_nonneg (zero_le_one.trans hp.1) (tol_nn hb.le (startY n)))
  unfold endX at *
  linarith only [hh',hh1,hhe,ht,hq,ht']

theorem mixed_often (hf : {n : ℕ | 1 ≤ n ∧ a n = prime n ^ 2}.Finite) :
    ∃ᶠ n : ℕ in atTop, ∃ Z ≥ startY n, Z^2 ≤ endX n/2 ∧ ¬ Regular n Z := by
  exact (JointSieve.uniform_slow.and_eventually (mixed_counter.and (larger_hit hf))).mono
    fun n h => h.2.1 h.1 h.2.2

theorem main_of_mixed
    (h : ∀ᶠ n : ℕ in atTop, ∀ Z ≥ startY n, Z^2 ≤ endX n/2 → Regular n Z) :
    {n : ℕ | 1 ≤ n ∧ a n = prime n ^ 2}.Infinite := by
  by_contra hf
  obtain ⟨n,⟨Z,hz,hy,ha⟩,ht⟩ := ((mixed_often (Set.not_infinite.mp hf)).and_eventually h).exists
  exact ha (ht _ hz hy)
end PrimeLS

end OMA.A277312
open OMA.A277312 in
theorem OMA.solution : type_of% @OMA.S_oeis_a277312.main := by
  apply PrimeLS.main_of_mixed
