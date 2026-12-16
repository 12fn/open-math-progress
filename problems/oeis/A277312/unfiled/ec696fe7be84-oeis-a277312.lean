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

def divs (X m : ℕ) := (carmichael m).divisors.filter fun g => m*g ≤ X

lemma coprime_big {p E V : ℕ} (hp : p.Prime) (h : V < p) : (modulus E V).Coprime p := by
  apply Nat.Coprime.symm
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  have hm := Nat.mem_primeFactors.mpr ⟨hp,hd,(modulus_sqfree E V).ne_zero⟩
  rw [good_factors] at hm
  exact h.not_ge (good_mem hm).2.1

lemma divs_count {X m : ℕ} (hX : 2 ≤ X) (hm : 2 < m) (h : m ≤ X) :
    ∑ g ∈ divs X m, (g:ℝ)⁻¹ ≤ W X := by
  have hl := lam_pos (show 0 < m by omega)
  refine le_trans ?_ ((divsum hl).trans (ratio_bound (by omega) hl ?_))
  · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
  · exact (lam_lt (show 1 < m by omega)).le.trans (h.trans (Nat.le_self_pow (by decide) X))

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

end OMA.A277312
namespace OMA.A277312
open ArithmeticFunction Finset Filter Real OMA.S_oeis_a277312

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
open Finset Filter Real ArithmeticFunction OMA.TotientPrimePairs

def crowded (X R : ℕ) := (Icc 1 X).filter fun k =>
  Squarefree k ∧ 40*R < k.primeFactors.card

lemma crowded_count {X : ℕ} (hX : 2 ≤ X) (R : ℕ) :
    (2:ℝ)^(40*R) * (crowded X R).card ≤
      (X:ℝ) * (Real.exp 4 * (1+Real.log X))^2 := by
  have h : ∀ k ∈ crowded X R, Squarefree k ∧ k.primeFactors ⊆ Nat.primesLE X := by
    intro k hk
    have hu := (mem_Icc.mp (mem_filter.mp hk).1).2
    exact ⟨(mem_filter.mp hk).2.1,fun p hp => Nat.mem_primesLE.mpr
      ⟨(Nat.le_of_mem_primeFactors hp).trans hu,Nat.prime_of_mem_primeFactors hp⟩⟩
  have h1 := subset_weight h (fun p => 2/(p:ℝ)) (fun _ => by positivity)
  have h2 : (∏ p ∈ Nat.primesLE X, (1 + 2/(p:ℝ))) ≤
      (Real.exp 4 * (1+Real.log X))^2 := by
    have hle := weight_prod hX (fun p => (p:ℝ)⁻¹) (fun _ => by positivity)
    simp only [sub_self, sum_const_zero, Real.exp_zero, one_mul] at hle
    refine le_trans ?_ (pow_le_pow_left₀ (prod_nonneg (fun _ _ => by positivity)) hle 2)
    rw [← prod_pow]
    apply prod_le_prod (fun _ _ => by positivity)
    intro p hp
    rw [div_eq_mul_inv]
    nlinarith [sq_nonneg (p:ℝ)⁻¹]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h1.trans h2) (Nat.cast_nonneg _))
  rw [mul_comm,← nsmul_eq_mul,← sum_const,mul_sum]
  apply sum_le_sum
  intro k hk
  have hs := (mem_filter.mp hk).2
  rw [prod_div_distrib,prod_const,← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hs.1]
  have hp := (mem_Icc.mp (mem_filter.mp hk).1)
  have hk0 : (0:ℝ) < k := by exact_mod_cast hp.1
  calc
    _ ≤ (2:ℝ)^k.primeFactors.card := pow_le_pow_right₀ (by norm_num) hs.2.le
    _ = (k:ℝ) * (2^k.primeFactors.card/(k:ℝ)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hp.2) (by positivity)

def mults (X a : ℕ) := ((range X).filter fun i => a ∣ i+1).image Nat.succ

def overlap (X H : ℕ) := (Icc (H+1) X).biUnion fun d =>
  (Icc 1 X).biUnion fun u => (Icc 1 X).biUnion fun v =>
    mults X ((d*u+1)*(d*v+1))

lemma mem_overlap {k X H p q : ℕ} (hk : 0 < k) (hu : k ≤ X)
    (hp : p ∈ k.primeFactors) (hq : q ∈ k.primeFactors) (hne : p ≠ q)
    (hg : H < Nat.gcd (p-1) (q-1)) : k ∈ overlap X H := by
  let d := Nat.gcd (p-1) (q-1)
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hq' := Nat.prime_of_mem_primeFactors hq
  have h1 := (Nat.le_of_mem_primeFactors hp).trans hu
  have h2 := (Nat.le_of_mem_primeFactors hq).trans hu
  have hp1 := hp'.one_lt
  have hq1 := hq'.one_lt
  have hd : d ≤ X := (Nat.gcd_le_left _ (by omega : 0 < p-1)).trans (by omega)
  obtain ⟨u,he⟩ : d ∣ p-1 := Nat.gcd_dvd_left ..
  obtain ⟨v,hf⟩ : d ∣ q-1 := Nat.gcd_dvd_right ..
  have hdu : 1 ≤ u ∧ u ≤ X := by
    have h := Nat.le_of_dvd (by omega : 0 < p-1) (show u ∣ p-1 by rw [he]; exact dvd_mul_left ..)
    exact ⟨by by_contra! h'; simp [show u = 0 by omega] at he; omega, by omega⟩
  have hdv : 1 ≤ v ∧ v ≤ X := by
    have h := Nat.le_of_dvd (by omega : 0 < q-1) (show v ∣ q-1 by rw [hf]; exact dvd_mul_left ..)
    exact ⟨by by_contra! h'; simp [show v = 0 by omega] at hf; omega, by omega⟩
  refine mem_biUnion.mpr ⟨d,mem_Icc.mpr ⟨hg,hd⟩,mem_biUnion.mpr ⟨u,mem_Icc.mpr hdu,
    mem_biUnion.mpr ⟨v,mem_Icc.mpr hdv,?_⟩⟩⟩
  rw [show d*u+1 = p by omega, show d*v+1 = q by omega]
  have hdiv := ((Nat.coprime_primes hp' hq').mpr hne).mul_dvd_of_dvd_of_dvd
    (Nat.dvd_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hq)
  exact mem_image.mpr ⟨k-1,mem_filter.mpr ⟨mem_range.mpr (by omega),
    by rwa [Nat.sub_add_cancel hk]⟩,by omega⟩

lemma card_biUnion_real (s : Finset ℕ) (f : ℕ → Finset ℕ) :
    ((s.biUnion f).card:ℝ) ≤ ∑ a ∈ s, ((f a).card:ℝ) := by
  rw [← Nat.cast_sum]
  exact_mod_cast card_biUnion_le

lemma overlap_count {H : ℕ} (hH : 0 < H) (X : ℕ) :
    ((overlap X H).card:ℝ) ≤ X * (1+Real.log X)^2 / (H:ℝ) := by
  have hh : ∑ u ∈ Icc 1 X, (u:ℝ)⁻¹ ≤ 1 + Real.log X := by
    have h := harmonic_le_one_add_log X
    rw [harmonic_eq_sum_Icc] at h
    push_cast at h
    exact h
  have h2 : (∑ d ∈ Icc (H+1) X, (1:ℝ) / (d*d)) ≤ 1/(H:ℝ) := by
    simpa using sum_inv_sq_Icc_le (Y := H+1) (X := X) (by omega)
  have hs : ((overlap X H).card:ℝ) ≤
      ∑ d ∈ Icc (H+1) X, ∑ u ∈ Icc 1 X, ∑ v ∈ Icc 1 X,
        (X:ℝ)*(1/(d*d:ℝ)) * (u:ℝ)⁻¹ * (v:ℝ)⁻¹ := by
    unfold overlap
    refine le_trans (card_biUnion_real ..) (sum_le_sum fun d hd => ?_)
    refine le_trans (card_biUnion_real ..) (sum_le_sum fun u hu => ?_)
    refine le_trans (card_biUnion_real ..) (sum_le_sum fun v hv => ?_)
    have hd' : 0 < d := by have := (mem_Icc.mp hd).1; omega
    have hu' : 0 < u := (mem_Icc.mp hu).1
    have hv' : 0 < v := (mem_Icc.mp hv).1
    have hb : (mults X ((d*u+1)*(d*v+1))).card * (d*u*(d*v)) ≤ X := by
      have hcard : (mults X ((d*u+1)*(d*v+1))).card ≤ X / ((d*u+1)*(d*v+1)) :=
        card_image_le.trans (Nat.card_multiples ..).le
      have ht := Nat.mul_le_mul hcard (Nat.mul_le_mul (Nat.le_succ (d*u)) (Nat.le_succ (d*v)))
      exact ht.trans (Nat.div_mul_le_self ..)
    have hm : ((mults X ((d*u+1)*(d*v+1))).card:ℝ) * ((d:ℝ)*u*(d*v)) ≤ X := by
      exact_mod_cast hb
    field_simp
    linarith only [hm]
  apply hs.trans
  simp_rw [← mul_sum]
  simp_rw [← sum_mul,← mul_sum,← sum_mul,← mul_sum]
  have hn : 0 ≤ ∑ u ∈ Icc 1 X, (u:ℝ)⁻¹ := sum_nonneg fun _ _ => by positivity
  have : 0 ≤ 1 + Real.log X := hn.trans hh
  calc
    _ ≤ (X:ℝ)*(1/H) * (1 + Real.log X) * (1 + Real.log X) := by gcongr
    _ = _ := by ring

def threshold (R : ℕ) : ℕ := 2^(20*R)

end OMA.A277312
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

lemma gcd_prod_bound {s : Finset ℕ} {H a : ℕ} {f : ℕ → ℕ}
    (ha : 0 < a) (h : ∀ q ∈ s, Nat.gcd a (f q) ≤ H) :
    Nat.gcd a (s.prod f) ≤ H^s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [prod_insert hp,card_insert_of_notMem hp,pow_succ']
    exact (Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ ha)
      (Nat.gcd_pos_of_pos_left _ ha)) (Nat.gcd_mul_right_dvd_mul_gcd ..)).trans
        (Nat.mul_le_mul (h _ (mem_insert_self ..)) (ih fun q hq => h q (mem_insert_of_mem hq)))

end OMA.A277312
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

lemma find_scale (p : ℕ) : ∃ R, 2*p ≤ sizeR R :=
  (size_tendsto.eventually (eventually_ge_atTop (2*p))).exists

noncomputable def scale (p : ℕ) := Nat.find (find_scale p)

lemma scale_le (p : ℕ) : 2*p ≤ sizeR (scale p) := Nat.find_spec (find_scale p)

lemma scale_lt {p R : ℕ} (hp : scale p = R) (hR : 1 ≤ R) : sizeR (R-1) < 2*p :=
  lt_of_not_ge (Nat.find_min (find_scale p) (show R-1 < scale p by omega))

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

lemma W_mono {x y : ℕ} (hx : 1 ≤ x) (hy : x ≤ y) : W x ≤ W y := by
  have hl : 0 ≤ Real.log x := Real.log_nonneg (by exact_mod_cast hx)
  unfold W
  gcongr

lemma fewMass_mono {X Y V R l : ℕ} (hy : Y ≤ X) :
    fewMass Y V R l ≤ fewMass X V R l := by
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
  exact filter_subset_filter _ (Icc_subset_Icc le_rfl (Nat.div_le_div_right hy))

end OMA.A277312
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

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

end OMA.A277312
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma log_nat_nonneg (n : ℕ) : 0 ≤ Real.log n := by
  by_cases hn : n = 0
  · simp [hn]
  exact Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hn)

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

lemma residue_weight (Y A B C : ℕ) {d : ℕ} (hd : 0 < d) :
    (∑ r ∈ (Icc 1 Y).filter (fun r => goodD A B C r d), (r:ℝ)⁻¹) ≤
      (d:ℝ)⁻¹ * (1 + Real.log Y) := by
  let s := (Icc 1 Y).filter (fun r => goodD A B C r d)
  have hinj : Set.InjOn (fun r => r/d) ↑s := by
    intro r hr t ht he
    obtain ⟨_,_,hc,ha⟩ := mem_filter.mp hr
    have hb : A*t+B ≡ C [MOD d] := (mem_filter.mp ht).2.2.2
    have hh : r ≡ t [MOD d] :=
      Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one ((ha.trans hb.symm).add_right_cancel' B)
    change r%d = t%d at hh
    change r/d = t/d at he
    exact (Nat.mod_add_div r d).symm.trans (by rw [hh,he,Nat.mod_add_div])
  have hsub : s.image (fun r => r/d) ⊆ Icc 1 Y := by
    intro i hi
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hi
    obtain ⟨hm,hdr,_⟩ := mem_filter.mp hr
    exact mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le hd).mpr (by simpa),
      (Nat.div_le_self ..).trans (mem_Icc.mp hm).2⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans (inv_interval Y))
      (by positivity : 0 ≤ (d:ℝ)⁻¹))
  rw [sum_image hinj,mul_sum]
  apply sum_le_sum
  intro r hr
  have h1 : 1 ≤ r/d := (Nat.le_div_iff_mul_le hd).mpr (by
    simpa using (mem_filter.mp hr).2.1)
  rw [← mul_inv]
  exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.mul_div_le r d)

def rareLine (Y J A B C : ℕ) :=
  (Icc 1 Y).filter fun r => 2^J ≤ ((Icc 1 Y).filter (goodD A B C r)).card

lemma rare_weight (Y J A B C : ℕ) :
    (2:ℝ)^J * (∑ r ∈ rareLine Y J A B C, (r:ℝ)⁻¹) ≤ (1+Real.log Y)^2 := by
  let t := Icc 1 Y
  let f := fun r d => if goodD A B C r d then (r:ℝ)⁻¹ else 0
  have h1 (r : ℕ) (hr : r ∈ rareLine Y J A B C) :
      (2:ℝ)^J * (r:ℝ)⁻¹ ≤ ∑ d ∈ t, f r d := by
    unfold f
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_filter.mp hr).2) (by positivity)
  rw [mul_sum]
  refine (sum_le_sum h1).trans ?_
  have h2 : rareLine Y J A B C ⊆ t := filter_subset _ _
  refine le_trans (sum_le_sum_of_subset_of_nonneg h2 (fun _ _ _ =>
    sum_nonneg fun _ _ => by unfold f; split <;> positivity)) ?_
  rw [sum_comm]
  have h3 (d : ℕ) (hd : d ∈ t) :
      ∑ r ∈ t, f r d ≤ (d:ℝ)⁻¹ * (1 + Real.log Y) := by
    unfold f; rw [← sum_filter]
    exact residue_weight Y A B C (mem_Icc.mp hd).1
  refine (sum_le_sum h3).trans ?_
  rw [← sum_mul,sq]
  exact mul_le_mul_of_nonneg_right (inv_interval Y) (by linarith [log_nat_nonneg Y])

end OMA.A277312
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

def capG (R : ℕ) := 2^(800*R^2)
def J (R : ℕ) := R^5
def Z (R : ℕ) := 2^(6*R)

def rareCase (R Y : ℕ) (A B C : ℕ → ℕ → ℕ → ℕ) :=
  (Icc 1 (capG R)).biUnion fun g => (Icc 1 (capG R)).biUnion fun h =>
    (Icc 1 Y).biUnion fun u => (rareLine Y (J R) (A u g h) (B u g h) (C u g h)).biUnion
      fun r => mults Y (u*r)

lemma rareCase_count (R Y : ℕ) (A B C : ℕ → ℕ → ℕ → ℕ) :
    ((rareCase R Y A B C).card:ℝ) ≤
      (capG R:ℝ)^2 * (Y:ℝ) * (1+Real.log Y)^3 / (2:ℝ)^J R := by
  let M := 1 + Real.log Y
  have h0 : 0 ≤ M := by unfold M; linarith [log_nat_nonneg Y]
  let c := fun u g h => rareLine Y (J R) (A u g h) (B u g h) (C u g h)
  have h1 (u g h : ℕ) (hu : u ∈ Icc 1 Y) :
      (((c u g h).biUnion (fun r => mults Y (u*r))).card:ℝ) ≤
        ((Y:ℝ)*M^2 / 2^J R)*(u:ℝ)⁻¹ := by
    have hu' : 0 < u := (mem_Icc.mp hu).1
    refine (card_biUnion_real ..).trans ?_
    have hmul (r : ℕ) (hr : r ∈ c u g h) : ((mults Y (u*r)).card:ℝ) ≤
        ((Y:ℝ)*(u:ℝ)⁻¹)*(r:ℝ)⁻¹ := by
      have hr' : 0 < r := (mem_Icc.mp (mem_filter.mp hr).1).1
      have hcard : (mults Y (u*r)).card ≤ Y / (u*r) :=
        card_image_le.trans (Nat.card_multiples ..).le
      have ht : ((mults Y (u*r)).card:ℝ) * ((u:ℝ)*r) ≤ Y := by
        exact_mod_cast (Nat.le_div_iff_mul_le (by positivity)).mp hcard
      field_simp
      linarith only [ht]
    refine (sum_le_sum hmul).trans ?_
    rw [← mul_sum]
    have hw : ∑ r ∈ c u g h, (r:ℝ)⁻¹ ≤ M^2/2^J R := by
      rw [le_div_iff₀ (by positivity),mul_comm]
      exact rare_weight ..
    exact (mul_le_mul_of_nonneg_left hw (by positivity)).trans (le_of_eq (by ring))
  have h2 (g h : ℕ) :
      (((Icc 1 Y).biUnion fun u => (c u g h).biUnion fun r => mults Y (u*r)).card:ℝ)
        ≤ (Y:ℝ)*M^3 / 2^J R := by
    refine (card_biUnion_real ..).trans ((sum_le_sum fun u hu => h1 u g h hu).trans ?_)
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (inv_interval Y) (by positivity :
      0 ≤ (Y:ℝ)*M^2 / 2^J R)).trans ?_
    unfold M; exact le_of_eq (by ring)
  unfold rareCase
  refine (card_biUnion_real ..).trans ?_
  refine le_trans (sum_le_sum (fun g _ => (card_biUnion_real ..).trans
    (sum_le_sum fun h _ => h2 g h))) ?_
  simp only [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  unfold M; exact le_of_eq (by ring)

lemma small_power : ∀ᶠ R : ℕ in atTop,
    (capG R:ℝ)^2 * (2^(5*R):ℝ)^5 * 8 ≤ (2:ℝ)^J R := by
  filter_upwards [eventually_ge_atTop 20] with R hr
  have he : 800*R^2*2 + 5*R*5 + 3 ≤ J R := by
    have h1 := Nat.pow_le_pow_left hr 3
    unfold J
    nlinarith [Nat.mul_le_mul_right (R^2) h1,show R ≤ R^2 by nlinarith]
  unfold capG
  rw [Nat.cast_pow,Nat.cast_ofNat,← pow_mul,← pow_mul,show (8:ℝ) = 2^3 by norm_num,
    ← pow_add,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) he

def badSimple (R Y : ℕ) := rareCase R Y (fun _ _ _ => 1) (fun _ _ _ => 0) (fun _ _ _ => 1)
def badSlope (R Y : ℕ) := rareCase R Y (fun u g h => g*u-carmichael u/h)
  (fun u _ h => carmichael u/h) (fun _ _ _ => 0)

end OMA.A277312
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

def shortPrimes (R n : ℕ) := n.primeFactors.filter (· ≤ Z R)
def smallExp (R : ℕ) := 6*R*J R
def baseCap (R : ℕ) := 40*R*smallExp R
def upperCap (R : ℕ) := 2 + 3*baseCap R + 800*R^2 + J R

lemma small_prime_count {n a : ℕ} (hn : 0 < n) (ha : n ≤ 2^a) :
    n.primeFactors.card ≤ a := by
  have hh : 2^n.primeFactors.card ≤ n := calc
    _ = ∏ _ ∈ n.primeFactors, 2 := by simp
    _ ≤ ∏ p ∈ n.primeFactors, p :=
      prod_le_prod' (fun _ hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    _ ≤ _ := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
  exact le_of_not_gt fun he => (Nat.pow_lt_pow_right (by decide : 1 < 2) he).not_ge (hh.trans ha)

lemma short_mono {m n : ℕ} (h : m ∣ n) (hn : n ≠ 0) (R : ℕ) :
    shortPrimes R m ⊆ shortPrimes R n :=
  filter_subset_filter _ (Nat.primeFactors_mono h hn)

lemma large_support {R Y A B C r n : ℕ} (hr : 1 ≤ r) (hy : r ≤ Y)
    (hz : Z R ^ J R ≤ r) (he : (A*r+B) ≡ C [MOD n])
    (hc : J R ≤ ((shortPrimes R n).filter (fun p => ¬p ∣ A)).card) :
    r ∈ rareLine Y (J R) A B C := by
  obtain ⟨s,hs,hc'⟩ := exists_subset_card_eq hc
  let f := fun t : Finset ℕ => ∏ p ∈ t, p
  have hm {t : Finset ℕ} (ht : t ∈ s.powerset) : t ⊆ n.primeFactors :=
    fun _ h => (mem_filter.mp (mem_filter.mp (hs (mem_powerset.mp ht h))).1).1
  have hi : Set.InjOn f ↑s.powerset := by
    intro t ht u hu he'
    unfold f at he'
    rw [← Nat.primeFactors_prod (fun p hp => Nat.prime_of_mem_primeFactors (hm ht hp)),
      ← Nat.primeFactors_prod (fun p hp => Nat.prime_of_mem_primeFactors (hm hu hp)),he']
  have hsub : s.powerset.image f ⊆ (Icc 1 Y).filter (goodD A B C r) := by
    intro d hd
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hd
    have htd := mem_powerset.mp ht
    have hd0 : 0 < f t := prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors (hm ht hp)).pos)
    have hd : f t ≤ r := calc
      _ ≤ (Z R)^t.card := prod_le_pow_card t id _ fun p hp =>
        (mem_filter.mp (mem_filter.mp (hs (htd hp))).1).2
      _ ≤ (Z R)^J R := Nat.pow_le_pow_right (by unfold Z; positivity)
        ((card_le_card htd).trans_eq hc')
      _ ≤ _ := hz
    have hdiv : f t ∣ n :=
      (prod_dvd_prod_of_subset _ _ id (hm ht)).trans (Nat.prod_primeFactors_dvd n)
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hd0,hd.trans hy⟩,hd,?_,he.of_dvd hdiv⟩
    apply Nat.coprime_prod_left_iff.mpr
    intro p hp
    exact (Nat.prime_of_mem_primeFactors (hm ht hp)).coprime_iff_not_dvd.mpr
      (mem_filter.mp (hs (htd hp))).2
  have hcard := card_le_card hsub
  rw [card_image_of_injOn hi,card_powerset,hc'] at hcard
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hr,hy⟩,hcard⟩

lemma rare_mem {R Y k u r g h : ℕ} {A B C : ℕ → ℕ → ℕ → ℕ}
    (hk : 0 < k) (hy : k ≤ Y) (hu : 0 < u) (hg : g ∈ Icc 1 (capG R))
    (hh : h ∈ Icc 1 (capG R)) (hd : u*r ∣ k)
    (hr : r ∈ rareLine Y (J R) (A u g h) (B u g h) (C u g h)) :
    k ∈ rareCase R Y A B C := by
  have hux := (Nat.le_of_dvd hk ((dvd_mul_right u r).trans hd)).trans hy
  refine mem_biUnion.mpr ⟨g,hg,mem_biUnion.mpr ⟨h,hh,mem_biUnion.mpr ⟨u,mem_Icc.mpr
    ⟨hu,hux⟩,mem_biUnion.mpr ⟨r,hr,?_⟩⟩⟩⟩
  exact mem_image.mpr ⟨k-1,mem_filter.mpr ⟨mem_range.mpr (by omega),
    by rwa [Nat.sub_add_cancel hk]⟩,by omega⟩

lemma pred_support {R Y k r : ℕ} (hR : 1 ≤ R) (hk : 0 < k) (hy : k ≤ Y)
    (hb : k ∉ badSimple R Y) (hp : Nat.Prime r) (hd : r ∣ k) :
    (shortPrimes R (r-1)).card ≤ smallExp R := by
  have hr := hp.one_lt
  by_cases hz : Z R ^ J R ≤ r
  · have h1 : J R ≤ smallExp R :=
      Nat.le_mul_of_pos_left _ (by omega : 0 < 6*R)
    by_contra! hc
    have he : (1*r+0) ≡ 1 [MOD (r-1)] := by
      rw [one_mul,add_zero]
      exact Nat.ModEq.symm ((Nat.modEq_iff_dvd' hr.le).mpr (dvd_refl _))
    have h2 : 1 ∈ Icc 1 (capG R) := mem_Icc.mpr ⟨le_rfl,by exact Nat.one_le_pow _ _ (by decide)⟩
    apply hb
    refine rare_mem hk hy (by decide : 0 < 1) h2 h2 (by simpa using hd : 1*r ∣ k) ?_
    refine large_support hr.le ((Nat.le_of_dvd hk hd).trans hy) hz he ?_
    have hf : (shortPrimes R (r-1)).filter (fun p => ¬p ∣ 1) = shortPrimes R (r-1) :=
      filter_eq_self.mpr (fun _ h => (Nat.prime_of_mem_primeFactors (mem_filter.mp h).1).not_dvd_one)
    rw [hf]
    omega
  · have he : Z R ^ J R = 2^smallExp R := by rw [Z,← pow_mul]; rfl
    rw [he] at hz
    exact (card_filter_le ..).trans (small_prime_count (by omega) (by omega))

lemma short_mul {R a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (shortPrimes R (a*b)).card ≤ (shortPrimes R a).card + (shortPrimes R b).card := by
  unfold shortPrimes
  rw [Nat.primeFactors_mul ha.ne' hb.ne',filter_union]
  exact card_union_le ..

lemma short_prod {R H : ℕ} {s : Finset ℕ} {f : ℕ → ℕ}
    (h : ∀ p ∈ s, 0 < f p ∧ (shortPrimes R (f p)).card ≤ H) :
    (shortPrimes R (s.prod f)).card ≤ s.card * H := by
  induction s using Finset.induction_on with
  | empty => simp [shortPrimes]
  | @insert p s hp ih =>
    have h' := fun q hq => h q (mem_insert_of_mem hq)
    obtain ⟨ha,hb⟩ := h p (mem_insert_self ..)
    rw [prod_insert hp,card_insert_of_notMem hp,add_mul,one_mul,add_comm]
    exact (short_mul ha (prod_pos fun q hq => (h' q hq).1)).trans (Nat.add_le_add hb (ih h'))

structure Ordinary (R Y k : ℕ) : Prop where
  hr : 1 ≤ R
  hs : Squarefree k
  ho : Odd k
  hy : k ≤ Y
  hc : k.primeFactors.card ≤ 40*R
  hov : k ∉ overlap Y (threshold R)
  h1 : k ∉ badSimple R Y
  h2 : k ∉ badSlope R Y

lemma Ordinary.lam_support {R Y k m : ℕ} (h : Ordinary R Y k) (hd : m ∣ k) :
    (shortPrimes R (carmichael m)).card ≤ baseCap R := by
  have hp : ∀ q ∈ m.primeFactors, 0 < carmichael q ∧
      (shortPrimes R (carmichael q)).card ≤ smallExp R := by
    intro q hq
    have hdq := (Nat.dvd_of_mem_primeFactors hq).trans hd
    have hq' := Nat.prime_of_mem_primeFactors hq
    have hq2 : q ≠ 2 := by
      have ho := Nat.odd_iff.mp h.ho
      rintro rfl; omega
    refine ⟨lam_pos hq'.pos,?_⟩
    rw [lam_prime hq' hq2]
    exact pred_support h.hr (Nat.pos_of_ne_zero h.hs.ne_zero) h.hy h.h1 hq' hdq
  have hs := h.hs.squarefree_of_dvd hd
  rw [sqfree_lcm hs]
  refine (card_le_card (short_mono (lcm_dvd_prod ..)
    (prod_pos (fun q hq => (hp q hq).1)).ne' R)).trans ?_
  exact (short_prod hp).trans (Nat.mul_le_mul_right _
    ((card_le_card (Nat.primeFactors_mono hd h.hs.ne_zero)).trans h.hc))

end OMA.A277312
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

lemma Ordinary.odd_of_dvd {R Y k q : ℕ} (h : Ordinary R Y k) (hd : q ∣ k) : q ≠ 2 := by
  have ho := Nat.odd_iff.mp h.ho
  rintro rfl
  omega

lemma Ordinary.gcd_cap {R Y k m q : ℕ} (h : Ordinary R Y k)
    (hd : m*q ∣ k) (hp : q.Prime) :
    Nat.gcd (carmichael m) (q-1) ≤ capG R := by
  have hdm := (dvd_mul_right ..).trans hd
  have hdq := (dvd_mul_left ..).trans hd
  have hs := h.hs.squarefree_of_dvd hd
  have hq : q ∈ k.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hdq,h.hs.ne_zero⟩
  have h0 : 0 < q-1 := by have := hp.one_lt; omega
  have ht (p : ℕ) (hpm : p ∈ m.primeFactors) :
      Nat.gcd (q-1) (carmichael p) ≤ threshold R := by
    have hpk := Nat.primeFactors_mono hdm h.hs.ne_zero hpm
    have hne : q ≠ p := by
      intro he
      subst p
      exact disjoint_left.mp (Nat.coprime_of_squarefree_mul hs).disjoint_primeFactors hpm
        (by simp [hp.primeFactors])
    rw [lam_prime (Nat.prime_of_mem_primeFactors hpk)
      (h.odd_of_dvd (Nat.dvd_of_mem_primeFactors hpk))]
    exact le_of_not_gt fun hg => h.hov (mem_overlap (Nat.pos_of_ne_zero h.hs.ne_zero)
      h.hy hq hpk hne hg)
  have hn := (card_le_card (Nat.primeFactors_mono hdm h.hs.ne_zero)).trans h.hc
  rw [Nat.gcd_comm,sqfree_lcm hs.of_mul_left]
  refine le_trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ h0)
    (Nat.gcd_dvd_gcd_of_dvd_right _ (lcm_dvd_prod ..))) ((gcd_prod_bound h0 ht).trans ?_)
  refine (Nat.pow_le_pow_right (by unfold threshold; positivity : 0 < threshold R) hn).trans ?_
  rw [threshold,← pow_mul,capG,show 20*R*(40*R) = 800*R^2 by ring]

lemma lam_le_self {m : ℕ} (hm : 0 < m) : carmichael m ≤ m :=
  (Nat.le_of_dvd (Nat.totient_pos.mpr hm) (carmichael_dvd_totient m)).trans (Nat.totient_le m)

lemma Ordinary.slope_support {R Y k m g : ℕ} (h : Ordinary R Y k) (hd : m ∣ k)
    (hm : 1 < m) (hg : g ∈ Icc 1 (capG R)) :
    (shortPrimes R (g*m-carmichael m)).card ≤ baseCap R + 800*R^2 + J R := by
  obtain ⟨hg1,hgcap⟩ := mem_Icc.mp hg
  have hL := lam_lt hm
  have hp : 0 < g*m - carmichael m := by have := Nat.le_mul_of_pos_left m hg1; omega
  by_cases hq : ∃ r ∈ m.primeFactors, Z R ^ J R ≤ r
  · obtain ⟨r,hr,hz⟩ := hq
    obtain ⟨u,hu⟩ := Nat.dvd_of_mem_primeFactors hr
    rw [mul_comm] at hu
    subst m
    have hdu := (dvd_mul_right ..).trans hd
    have hdr := (dvd_mul_left ..).trans hd
    have hk := Nat.pos_of_ne_zero h.hs.ne_zero
    have hu0 := Nat.pos_of_dvd_of_pos hdu hk
    have hrp := Nat.prime_of_mem_primeFactors hr
    let d := Nat.gcd (carmichael u) (r-1)
    let l := carmichael u/d
    have hdpos : 0 < d := Nat.gcd_pos_of_pos_left _ (lam_pos hu0)
    have hdL : d ∣ carmichael u := Nat.gcd_dvd_left ..
    have hdl : d*l = carmichael u := Nat.mul_div_cancel' hdL
    have hlpos : 0 < l := Nat.div_pos (Nat.le_of_dvd (lam_pos hu0) hdL) hdpos
    have hld : l ∣ carmichael u := by rw [← hdl]; exact dvd_mul_left ..
    have hlc := (card_le_card (short_mono hld (lam_pos hu0).ne' R)).trans (h.lam_support hdu)
    have hg' : l ≤ g*u := (Nat.div_le_self _ _).trans
      ((lam_le_self hu0).trans (Nat.le_mul_of_pos_left _ hg1))
    let A := g*u-l
    let b := g*(u*r)-carmichael (u*r)
    have he : b = A*r+l := by
      have hL' : carmichael (u*r) = l*(r-1) := by
        rw [carmichael_mul (Nat.coprime_of_squarefree_mul (h.hs.squarefree_of_dvd hd)),
          lam_prime hrp (h.odd_of_dvd hdr)]
        apply Nat.eq_of_mul_eq_mul_left hdpos
        rw [show d = Nat.gcd (carmichael u) (r-1) from rfl,Nat.gcd_mul_lcm,← mul_assoc,hdl]
      have hh : g*(u*r) = A*r + l + l*(r-1) := by
        rw [← mul_assoc,show g*u = A+l from (Nat.sub_add_cancel hg').symm,add_mul,
          Nat.mul_sub,mul_one]
        have := Nat.le_mul_of_pos_right l hrp.pos
        omega
      unfold b
      rw [hh,hL',Nat.add_sub_cancel]
    have hcount : ((shortPrimes R b).filter (fun p => ¬p ∣ A)).card < J R := by
      by_contra! hbad
      apply h.h2
      refine rare_mem hk h.hy hu0 hg (mem_Icc.mpr ⟨hdpos,h.gcd_cap hd hrp⟩) hd ?_
      refine large_support hrp.pos ((Nat.le_of_dvd hk hdr).trans h.hy) hz ?_ hbad
      exact Nat.modEq_zero_iff_dvd.mpr (show b ∣ A*r+l by rw [he])
    have hsub : shortPrimes R b ⊆ shortPrimes R l ∪
        (shortPrimes R b).filter (fun p => ¬p ∣ A) := by
      intro p hp
      by_cases hpa : p ∣ A
      · obtain ⟨hp',hz'⟩ := mem_filter.mp hp
        have hpb := Nat.dvd_of_mem_primeFactors hp'
        rw [he] at hpb
        have hpl := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hpa r)).mpr hpb
        exact mem_union_left _ (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
          ⟨Nat.prime_of_mem_primeFactors hp',hpl,hlpos.ne'⟩,hz'⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hp,hpa⟩)
    exact ((card_le_card hsub).trans (card_union_le ..)).trans
      (Nat.add_le_add (hlc.trans (Nat.le_add_right ..)) hcount.le)
  · push Not at hq
    have hcard := (card_le_card (Nat.primeFactors_mono hd h.hs.ne_zero)).trans h.hc
    have hm' : m ≤ 2^baseCap R := calc
      m = ∏ q ∈ m.primeFactors, q :=
        (Nat.prod_primeFactors_of_squarefree (h.hs.squarefree_of_dvd hd)).symm
      _ ≤ (Z R ^ J R)^m.primeFactors.card := prod_le_pow_card m.primeFactors id _
        fun q h => (hq q h).le
      _ ≤ (Z R ^ J R)^(40*R) :=
        Nat.pow_le_pow_right (by unfold Z; positivity) hcard
      _ = _ := by unfold Z baseCap smallExp; rw [← pow_mul,← pow_mul,mul_comm _ (40*R)]; ring_nf
    apply le_trans (card_filter_le ..)
    apply small_prime_count hp
    refine (Nat.sub_le _ _).trans ((Nat.mul_le_mul hgcap hm').trans ?_)
    rw [capG,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

lemma Ordinary.total_support {R Y k m g : ℕ} (h : Ordinary R Y k) (hd : m ∣ k)
    (hm : 2 < m) (hg : g ∈ Icc 1 (capG R)) (hdg : g ∣ carmichael m) :
    (shortPrimes R (2*g*(g*m-carmichael m)*carmichael m)).card ≤ upperCap R := by
  have h1 := h.lam_support hd
  have h2 := h.slope_support hd (by omega) hg
  have hg0 : 0 < g := (mem_Icc.mp hg).1
  have h3 := (card_le_card (short_mono hdg (lam_pos (by omega : 0 < m)).ne' R)).trans h1
  have h4 : (shortPrimes R 2).card ≤ 2 :=
    (card_filter_le ..).trans (small_prime_count (by decide) (by decide))
  have hb : 0 < g*m-carmichael m := by
    have := Nat.le_mul_of_pos_left m hg0
    have := lam_lt (show 1 < m by omega)
    omega
  have h5 := short_mul (R := R) (a := 2) (by decide) hg0
  have h6 := short_mul (R := R) (by positivity : 0 < 2*g) hb
  have h7 := short_mul (R := R) (by positivity : 0 < 2*g*(g*m-carmichael m))
    (lam_pos (by omega : 0 < m))
  unfold upperCap
  omega

end OMA.A277312
namespace OMA.A277312
open OMA.TotientPrimePairs Finset Filter Real ArithmeticFunction

lemma ratio_tail {s : Finset ℕ} {M : ℕ} (hM : 0 < M)
    (hs : ∀ p ∈ s, p.Prime ∧ M < p) (hcard : s.card ≤ 10*M) :
    ∏ p ∈ s, (primeEulerFactor p)⁻¹ ≤ Real.exp 10 := by
  calc
    _ ≤ ∏ _p ∈ s, Real.exp ((M:ℝ)⁻¹) := by
      apply Finset.prod_le_prod
      · intro p hp
        exact (inv_pos.mpr (primeEulerFactor_bounds (hs p hp).1).1).le
      intro p hp
      have hp1 : (M:ℝ)+1 ≤ p := by exact_mod_cast (hs p hp).2
      have hp2 : 0 < (p:ℝ)-1 := by
        have : (0:ℝ) < M := by positivity
        linarith
      have hp0 : 0 < (p:ℝ) := by linarith
      calc
        _ = ((p:ℝ)-1)⁻¹ + 1 := by unfold primeEulerFactor; field_simp; ring
        _ ≤ (M:ℝ)⁻¹ + 1 := by gcongr; linarith
        _ ≤ _ := Real.add_one_le_exp _
    _ ≤ _ := by
      rw [prod_const, ← Real.exp_nat_mul, Real.exp_le_exp, ← div_eq_mul_inv]
      exact (div_le_iff₀ (by positivity : (0:ℝ) < M)).mpr (by exact_mod_cast hcard)

noncomputable def sharpW (R : ℕ) := Real.exp 24 * (1 + Real.log (upperCap R + 2 : ℕ))

lemma sharp_ratio {R n : ℕ} (hn : 0 < n) (hu : n ≤ sizeR R ^ 5)
    (hs : (shortPrimes R n).card ≤ upperCap R)
    (hl : Real.log (sizeR R) ≤ (2:ℝ)^(5*R)) : ratio n ≤ sharpW R := by
  let M := upperCap R + 2
  let t := shortPrimes R n
  have hZ : 0 < Z R := by unfold Z; positivity
  have hcard : n.primeFactors.card ≤ 10 * Z R := by
    have hh := Real.log_le_log (by positivity : (0:ℝ) < n)
      (by exact_mod_cast hu : (n:ℝ) ≤ (sizeR R:ℝ)^5)
    rw [Real.log_pow] at hh
    have hz : (2:ℝ)^(5*R) ≤ Z R := by
      unfold Z
      rw [Nat.cast_pow,Nat.cast_ofNat]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num at hh
    have h : (n.primeFactors.card:ℝ) ≤ 10 * (Z R:ℝ) := by
      nlinarith [primeCard hn,Real.log_two_gt_d9,Nat.cast_nonneg (α:=ℝ) n.primeFactors.card]
    exact_mod_cast h
  have h1 := ratio_tail (s := n.primeFactors.filter (fun p => ¬p ≤ Z R)) hZ
    (fun p hp => ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1,
      lt_of_not_ge (mem_filter.mp hp).2⟩) ((card_filter_le ..).trans hcard)
  have hM : 2 ≤ M := by unfold M; omega
  have h2 := ratio_tail (s := t.filter (fun p => ¬p ≤ M)) (by omega : 0 < M)
    (fun p hp => ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp (mem_filter.mp hp).1).1,
      lt_of_not_ge (mem_filter.mp hp).2⟩)
    ((card_filter_le ..).trans (hs.trans (by unfold M; omega)))
  have h3 : ∏ p ∈ t.filter (· ≤ M), (primeEulerFactor p)⁻¹ ≤
      Real.exp 4 * (1 + Real.log M) := by
    refine le_trans ?_ (primeEulerProduct_le hM)
    apply prod_le_prod_of_subset_of_one_le
    · intro p hp
      exact Nat.mem_primesLE.mpr ⟨(mem_filter.mp hp).2,Nat.prime_of_mem_primeFactors
        (mem_filter.mp (mem_filter.mp hp).1).1⟩
    · intro p hp
      exact (inv_pos.mpr (primeEulerFactor_bounds (Nat.prime_of_mem_primeFactors
        (mem_filter.mp (mem_filter.mp hp).1).1)).1).le
    · intro p hp _
      obtain ⟨h1,h2⟩ := primeEulerFactor_bounds (Nat.mem_primesLE.mp hp).2
      exact (one_le_inv₀ h1).mpr h2
  have hn1 : 0 ≤ 1+Real.log M := by linarith [log_nat_nonneg M]
  have hh : (∏ p ∈ t, (primeEulerFactor p)⁻¹) ≤
      Real.exp 4 * (1+Real.log M) * Real.exp 10 := by
    rw [← prod_filter_mul_prod_filter_not _ (fun p => p ≤ M)]
    exact mul_le_mul h3 h2 (prod_nonneg fun _ hp =>
      (inv_pos.mpr (primeEulerFactor_bounds (Nat.prime_of_mem_primeFactors
        (mem_filter.mp (mem_filter.mp hp).1).1)).1).le) (by positivity)
  rw [ratio,← prod_filter_mul_prod_filter_not _ (fun p => p ≤ Z R)]
  refine (mul_le_mul hh h1 (prod_nonneg fun _ hp =>
    (inv_pos.mpr (primeEulerFactor_bounds (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)).1).le)
    (by positivity)).trans ?_
  unfold sharpW
  rw [show (24:ℝ) = 4+10+10 by norm_num,Real.exp_add,Real.exp_add]
  unfold M
  exact le_of_eq (by ring)

lemma sharpW_upper {R : ℕ} (hr : 1 ≤ R) (hl : 1 ≤ Real.log R) :
    sharpW R ≤ (2020*Real.exp 24) * Real.log R := by
  have h : upperCap R + 2 ≤ 2000*R^7 := by
    unfold upperCap baseCap smallExp J
    nlinarith [Nat.pow_le_pow_right hr (show 5 ≤ 7 by decide),
      Nat.pow_le_pow_right hr (show 2 ≤ 7 by decide),
      show 1 ≤ R^7 from one_le_pow₀ hr]
  have hh := Real.log_le_log (by positivity : 0 < ((upperCap R + 2 : ℕ):ℝ))
    (by exact_mod_cast h : ((upperCap R + 2 : ℕ):ℝ) ≤ 2000*(R:ℝ)^7)
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at hh
  norm_num only [Nat.cast_ofNat] at hh
  unfold sharpW
  rw [mul_comm 2020,mul_assoc]
  have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2000)
  exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
end OMA.A277312
namespace OMA.A277312
open OMA.TotientPrimePairs Finset Real Nat ArithmeticFunction

def capped (X R m : ℕ) := (divs X m).filter (· ≤ capG R)

end OMA.A277312
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

noncomputable def raiseBy (R : ℕ) := ⌊(R:ℝ)/(1000 * Real.log R)⌋₊

structure High (R : ℕ) : Prop where
  hr : 4 ≤ R
  hl : 1 ≤ Real.log R
  h1 : 1 ≤ raiseBy R
  h2 : 1000 * Real.log R * raiseBy R ≤ R
  h3 : (R:ℝ) ≤ 2000 * Real.log R * raiseBy R
  hu : Real.log (sizeR R) ≤ 2^(5*R)

lemma high_top : ∀ᶠ R : ℕ in atTop, High R := by
  filter_upwards [eventually_ge_atTop 4,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1),
    log_error (c := 1/200) (by norm_num) 0,log_size_upper] with R hr hl hb hu
  change 1 ≤ Real.log R at hl
  have hd : (0:ℝ) < 1000*Real.log R := by linarith
  have h1 : 1 ≤ raiseBy R := Nat.floor_pos.mpr ((le_div_iff₀ hd).mpr (by linarith))
  have h2 := (le_div_iff₀ hd).mp (Nat.floor_le (by positivity :
    0 ≤ (R:ℝ)/(1000 * Real.log R)))
  have h3 := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one ((R:ℝ)/(1000 * Real.log R)))
  unfold raiseBy at *
  exact ⟨hr,hl,h1,by unfold raiseBy; linarith,by unfold raiseBy; linarith,hu⟩

end OMA.A277312
namespace OMA.A277312
open OMA.TotientPrimePairs Finset Real Nat ArithmeticFunction

lemma fix_constant {g b m L V : ℕ} (hL : 0 < L) (he : g*m = b+L) :
    ∃ c D : ℕ, g*c = b+D ∧ ∀ p ∈ goodPrimes (2*g*b) V,
      (¬p ∣ g ∧ ¬p ∣ b ∧ ¬p ∣ D) ∧
      ((p ∣ L → p ∣ c) ∧ (¬p ∣ L → c ≡ m [MOD p])) := by
  let P := modulus (2*g*b*L) V
  have hp0 : 0 < P := Nat.pos_of_ne_zero (modulus_sqfree _ _).ne_zero
  have ht := Nat.totient_pos.mpr hp0
  have hcp : P.Coprime L := by
    apply Nat.coprime_of_dvd
    intro p hp hd hpl
    have hh : p ∈ goodPrimes (2*g*b*L) V := by
      rw [← good_factors]
      exact Nat.mem_primeFactors.mpr ⟨hp,hd,hp0.ne'⟩
    exact (good_mem hh).2.2 (dvd_mul_of_dvd_right hpl _)
  let c := m * L^(Nat.totient P)
  have hmc : m ≤ c := Nat.le_mul_of_pos_right _ (by positivity)
  have hd : b ≤ g*c := le_trans (by omega : b ≤ g*m) (Nat.mul_le_mul_left _ hmc)
  let D := g*c-b
  have heq : g*c = b + D := by unfold D; omega
  refine ⟨c,D,heq,?_⟩
  intro p hp
  obtain ⟨hpr,hle,hn⟩ := good_mem hp
  have hnd := hn
  simp only [hpr.dvd_mul,not_or] at hnd
  have hdiv (h : p ∣ L) : p ∣ c :=
    dvd_mul_of_dvd_right (dvd_pow h ht.ne') _
  have hmod (h : ¬p ∣ L) : c ≡ m [MOD p] := by
    have hpm : p ∈ goodPrimes (2*g*b*L) V := mem_filter.mpr
      ⟨Nat.mem_primesLE.mpr ⟨hle,hpr⟩,fun hd => (hpr.dvd_mul.mp hd).elim hn h⟩
    rw [← good_factors] at hpm
    have hpow := Nat.ModEq.pow_totient hcp.symm
    simpa only [mul_one] using (hpow.of_dvd (Nat.dvd_of_mem_primeFactors hpm)).mul_left m
  refine ⟨⟨hnd.1.2,hnd.2,?_⟩,hdiv,hmod⟩
  intro hD
  by_cases hl : p ∣ L
  · have hc : p ∣ g*c := dvd_mul_of_dvd_right (hdiv hl) _
    rw [heq] at hc
    exact hnd.2 ((Nat.dvd_add_iff_left hD).mpr hc)
  · have hh := (hmod hl).mul_left g
    rw [heq,he] at hh
    have hd' := Nat.ModEq.add_left_cancel (Nat.ModEq.refl b) hh
    exact hl ((hd'.dvd_iff (dvd_refl _)).mp hD)

end OMA.A277312
namespace OMA.A277312
open OMA.TotientPrimePairs Finset Real Nat ArithmeticFunction

lemma multiple_weight {L d : ℕ} (hL : 0 < L) (hd : 0 < d) :
    ∑ g ∈ L.divisors.filter (d ∣ ·), (g:ℝ)⁻¹ ≤ ratio L / d := by
  let A := L.divisors.filter (d ∣ ·)
  have hm (g : ℕ) (hg : g ∈ A) : d * (g/d) = g := Nat.mul_div_cancel' (mem_filter.mp hg).2
  have hs : A.image (· / d) ⊆ L.divisors := by
    intro x hx
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hx
    have hg' : g/d ∣ g := ⟨d,by rw [mul_comm,hm g hg]⟩
    exact Nat.mem_divisors.mpr ⟨hg'.trans (Nat.dvd_of_mem_divisors (mem_filter.mp hg).1),hL.ne'⟩
  have hi : Set.InjOn (· / d) (A : Set ℕ) := by
    intro x hx y hy he
    exact (hm x hx).symm.trans ((congrArg (d * ·) he).trans (hm y hy))
  rw [le_div_iff₀ (by positivity),sum_mul]
  apply le_trans _ (divsum hL)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity))
  rw [sum_image hi]
  apply sum_le_sum
  intro g hg
  have hd' : (d:ℝ) ≠ 0 := by positivity
  rw [Nat.cast_div (mem_filter.mp hg).2 hd',inv_div,mul_comm,div_eq_mul_inv]

noncomputable def increment (p : ℕ) := (primeEulerFactor p)⁻¹ ^ 2 - 1

lemma increment_nn {p : ℕ} (hp : p.Prime) : 0 ≤ increment p := by
  obtain ⟨h,h'⟩ := primeEulerFactor_bounds hp
  exact sub_nonneg.mpr (one_le_pow₀ ((one_le_inv₀ h).mpr h'))

lemma avg_ratio {L : ℕ} (hL : 0 < L) :
    ∑ g ∈ L.divisors, ratio g ^ 2 * (g:ℝ)⁻¹ ≤
      ratio L * ∏ p ∈ L.primeFactors, (1 + increment p / (p:ℝ)) := by
  classical
  let f (s : Finset ℕ) := ∏ p ∈ s, increment p
  let d (s : Finset ℕ) := ∏ p ∈ s, p
  have hf (s : Finset ℕ) (hs : s ∈ L.primeFactors.powerset) : 0 ≤ f s :=
    prod_nonneg fun _ hp => increment_nn (Nat.prime_of_mem_primeFactors (mem_powerset.mp hs hp))
  have h1 (g : ℕ) (hg : g ∈ L.divisors) :
      ratio g ^ 2 * (g:ℝ)⁻¹ ≤ ∑ s ∈ L.primeFactors.powerset,
        if d s ∣ g then f s * (g:ℝ)⁻¹ else 0 := by
    have he : ratio g ^ 2 = ∑ s ∈ g.primeFactors.powerset, f s := by
      rw [ratio,← prod_pow]
      conv_rhs => unfold f; rw [← prod_one_add]
      exact prod_congr rfl fun p _ => by unfold increment; ring
    rw [he,sum_mul,← sum_filter]
    apply sum_le_sum_of_subset_of_nonneg
    · intro s hs
      have hsub := mem_powerset.mp hs
      exact mem_filter.mpr ⟨mem_powerset.mpr (hsub.trans (Nat.primeFactors_mono
        (Nat.dvd_of_mem_divisors hg) hL.ne_zero)),
        (prod_dvd_prod_of_subset _ _ _ hsub).trans (Nat.prod_primeFactors_dvd _)⟩
    · exact fun s hs _ => mul_nonneg (hf s (mem_filter.mp hs).1) (by positivity)
  refine (sum_le_sum h1).trans ?_
  rw [sum_comm,prod_one_add,mul_sum]
  apply sum_le_sum
  intro s hs
  have hd : 0 < d s := prod_pos fun _ hp =>
    (Nat.prime_of_mem_primeFactors (mem_powerset.mp hs hp)).pos
  rw [← sum_filter,← mul_sum,prod_div_distrib,← Nat.cast_prod]
  exact (mul_le_mul_of_nonneg_left (multiple_weight hL hd) (hf s hs)).trans
    (le_of_eq (by unfold f d; ring))

end OMA.A277312
namespace OMA.A277312
open OMA.TotientPrimePairs Finset Real Nat ArithmeticFunction

lemma increment_bound {p : ℕ} (hp : p.Prime) :
    increment p / (p:ℝ) ≤ 8 * (1 / ((p:ℝ)*p)) := by
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h0 : (0:ℝ) < p := by linarith
  have h1 : (0:ℝ) < (p:ℝ)-1 := by linarith
  unfold increment primeEulerFactor
  rw [show (1 - (p:ℝ)⁻¹) = ((p:ℝ)-1)/p by field_simp,inv_div]
  field_simp
  nlinarith [sq_nonneg ((p:ℝ)-2)]

theorem avg_ratio_uniform {L : ℕ} (hL : 0 < L) :
    ∑ g ∈ L.divisors, ratio g ^ 2 * (g:ℝ)⁻¹ ≤ ratio L * Real.exp 8 := by
  apply (avg_ratio hL).trans
  apply mul_le_mul_of_nonneg_left _ (ratio_pos L).le
  have hs : L.primeFactors ⊆ Icc 2 L := fun p hp => mem_Icc.mpr
    ⟨(Nat.prime_of_mem_primeFactors hp).two_le,Nat.le_of_mem_primeFactors hp⟩
  have hu := (sum_le_sum_of_subset_of_nonneg hs (f:=fun x : ℕ => 1/((x:ℝ)*x))
    (fun _ _ _ => by positivity)).trans (sum_inv_sq_Icc_le (by decide : 2 ≤ 2))
  norm_num only [Nat.cast_ofNat,show (2:ℝ)-1 = 1 by norm_num,div_one] at hu
  calc
    _ ≤ ∏ p ∈ L.primeFactors, Real.exp (8 * (1 / ((p:ℝ)*p))) := by
      apply prod_le_prod
      · intro p hp
        have := increment_nn (Nat.prime_of_mem_primeFactors hp)
        positivity
      intro p hp
      rw [add_comm]
      exact (add_le_add_left (increment_bound (Nat.prime_of_mem_primeFactors hp)) 1).trans
        (Real.add_one_le_exp _)
    _ ≤ Real.exp 8 := by
      rw [← Real.exp_sum,← mul_sum]
      apply Real.exp_le_exp.mpr
      linarith
end OMA.A277312
namespace OMA.A277312
open OMA.TotientPrimePairs Finset Real Nat ArithmeticFunction

noncomputable def trimmed (b L : ℕ) : ℝ :=
  ∏ p ∈ b.primeFactors.filter (fun p => ¬p ∣ L), (primeEulerFactor p)⁻¹

lemma ratio_split {m b g L : ℕ} (hg : 0 < g) (hb : 0 < b) (h2 : 2 ∣ g)
    (hd : g ∣ L) (he : g*m = b+L) (hc : m.Coprime L) :
    ratio (2*g*b) = ratio g * trimmed b L := by
  have hs : (2*g*b).primeFactors =
      g.primeFactors ∪ b.primeFactors.filter (fun p => ¬p ∣ L) := by
    ext r
    constructor
    · intro hr
      obtain ⟨hpr,hrd,_⟩ := Nat.mem_primeFactors.mp hr
      have hh : r ∣ g ∨ r ∣ b := by
        rcases hpr.dvd_mul.mp hrd with h | h
        · exact Or.inl ((hpr.dvd_mul.mp h).elim (fun h => h.trans h2) id)
        exact Or.inr h
      by_cases hl : r ∣ L
      · have hrg : r ∣ g := by
          rcases hh with h | h
          · exact h
          have ha : r ∣ g*m := by rw [he]; exact Nat.dvd_add h hl
          exact (hpr.dvd_mul.mp ha).resolve_right (fun hrm =>
            hpr.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hrm hl))
        exact mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hpr,hrg,hg.ne'⟩)
      · have hrb := hh.resolve_left (fun h => hl (h.trans hd))
        exact mem_union_right _ (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpr,hrb,hb.ne'⟩,hl⟩)
    · intro hr
      rcases mem_union.mp hr with h | h
      · exact Nat.primeFactors_mono (dvd_mul_of_dvd_left (dvd_mul_left g 2) b) (by positivity) h
      exact Nat.primeFactors_mono (dvd_mul_left b (2*g)) (by positivity) (mem_filter.mp h).1
  have hdis : Disjoint g.primeFactors (b.primeFactors.filter (fun p => ¬p ∣ L)) :=
    disjoint_left.mpr fun p hp h => (mem_filter.mp h).2 ((Nat.dvd_of_mem_primeFactors hp).trans hd)
  rw [ratio,hs,prod_union hdis]
  rfl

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
open OMA.TotientPrimePairs Finset Real ArithmeticFunction

def expanded (U : Finset ℕ) (m : ℕ) : Finset (Finset ℕ) :=
  ((carmichael m).primeFactors ∩ U).powerset.image fun s => m.primeFactors ∪ s

lemma expanded_bounds {U s : Finset ℕ} {m : ℕ} (hs : s ∈ expanded U m) :
    m.primeFactors ⊆ s ∧ s ⊆ m.primeFactors ∪ (carmichael m).primeFactors ∧
    s ⊆ m.primeFactors ∪ U := by
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hs
  have h := mem_powerset.mp ht
  exact ⟨subset_union_left,union_subset_union (Subset.refl _) (h.trans inter_subset_left),
    union_subset_union (Subset.refl _) (h.trans inter_subset_right)⟩

lemma expanded_disjoint {A U : Finset ℕ} (ha : ∀ m ∈ A, Cyclic m) :
    (A : Set ℕ).PairwiseDisjoint (expanded U) := by
  intro m hm n hn hne
  apply disjoint_left.mpr
  intro s hsm hsn
  have h := expanded_bounds hsm
  have h' := expanded_bounds hsn
  exact hne ((ha m hm).unique (ha n hn) (h.1.trans h'.2.1) (h'.1.trans h.2.1))

lemma expanded_sum {m : ℕ} (hm : Cyclic m) (U : Finset ℕ) (f : ℕ → ℝ) :
    ∑ s ∈ expanded U m, ∏ p ∈ s, f p =
      (∏ p ∈ m.primeFactors, f p) *
      ∏ p ∈ (carmichael m).primeFactors ∩ U, (1 + f p) := by
  let A := ((carmichael m).primeFactors ∩ U).powerset
  have hd (s : Finset ℕ) (hs : s ∈ A) : Disjoint m.primeFactors s :=
    hm.cop.disjoint_primeFactors.mono_right ((mem_powerset.mp hs).trans inter_subset_left)
  have hi : Set.InjOn (fun s => m.primeFactors ∪ s) (A : Set (Finset ℕ)) := by
    intro s hs t ht he
    dsimp only at he
    ext p
    by_cases hp : p ∈ m.primeFactors
    · simp [disjoint_left.mp (hd s hs) hp,disjoint_left.mp (hd t ht) hp]
    · have he' : p ∈ m.primeFactors ∪ s ↔ p ∈ m.primeFactors ∪ t := by rw [he]
      simpa [hp] using he'
  rw [expanded,sum_image hi,prod_one_add,mul_sum]
  exact sum_congr rfl fun s hs => prod_union (hd s hs)

lemma cyclic_weight {A U : Finset ℕ} (ha : ∀ m ∈ A, Cyclic m ∧ m.primeFactors ⊆ U)
    (f : ℕ → ℝ) (hf : ∀ p, 0 ≤ f p) :
    (∑ m ∈ A, (∏ p ∈ m.primeFactors, f p) *
      ∏ p ∈ (carmichael m).primeFactors ∩ U, (1 + f p)) ≤ ∏ p ∈ U, (1 + f p) := by
  have hsub : A.biUnion (expanded U) ⊆ U.powerset := by
    intro s hs
    obtain ⟨m,hm,hs⟩ := mem_biUnion.mp hs
    exact mem_powerset.mpr ((expanded_bounds hs).2.2.trans
      (union_subset (ha m hm).2 (Subset.refl _)))
  rw [prod_one_add]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ =>
    prod_nonneg fun p _ => hf p))
  rw [sum_biUnion (expanded_disjoint fun m hm => (ha m hm).1)]
  exact le_of_eq (sum_congr rfl fun m hm => (expanded_sum (ha m hm).1 U f).symm)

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

lemma cross_ne {l k : ℕ} [NeZero l] (hc : l.Coprime k)
    {χ : DirichletCharacter ℂ l} (hχ : χ ≠ 1) (ψ : DirichletCharacter ℂ k) :
    cross χ ψ ≠ 1 := by
  intro h
  have h' : χ.changeLevel (l.dvd_mul_right k) = (ψ⁻¹).changeLevel (k.dvd_mul_left l) := by
    rw [map_inv]
    exact eq_inv_of_mul_eq_one_left h
  have hh := χ.factorsThrough_gcd (ψ⁻¹) h'
  rw [hc.gcd_eq_one] at hh
  obtain ⟨hd,φ,he⟩ := hh
  apply hχ
  rw [he,level_one φ,map_one]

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

lemma pair_lb {k l : ℕ} [NeZero k] [NeZero l] (hc : l.Coprime k)
    {χ : DirichletCharacter ℂ l} (hχ : χ ≠ 1) (ψ : DirichletCharacter ℂ k)
    {t : ℝ} (ht : 1 < t) {Q : ℝ} (hl : (l:ℝ) ≤ Q) (hk : (k:ℝ) ≤ Q) :
    1 ≤ (1 + 1/(t-1)) * ‖value χ t‖ * ‖value ψ t‖ * Q^2 := by
  have hq : 0 < Q := lt_of_lt_of_le (by exact_mod_cast NeZero.pos l : (0:ℝ) < l) hl
  have h1 : 0 < 1+1/(t-1) := by
    have : 0 < t-1 := by linarith
    positivity
  have hχ' := value_pos χ ht
  have hψ' := value_pos ψ ht
  have htr := Real.log_le_log (value_pos _ ht) (value_trivial (1 : DirichletCharacter ℂ 1) ht)
  have hu (φ : DirichletCharacter ℂ k) :
      Real.log ‖value (cross χ φ) t‖ ≤ Real.log (Q^2) := by
    apply Real.log_le_log (value_pos _ ht)
    refine (value_bound (cross_ne hc hχ φ) ht).trans ?_
    rw [Nat.cast_mul,sq]
    exact mul_le_mul hl hk (by positivity) hq.le
  conv_lhs => rw [← Real.exp_zero]
  apply (Real.le_log_iff_exp_le (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul h1.ne' hχ'.ne']
  linarith only [htr,hu ψ,hu (ψ⁻¹),log_positive_pair χ ψ ht]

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

lemma one_sound {Q : ℝ} (hq : 2 ≤ Q) {l k : ℕ} [NeZero l] [NeZero k]
    (hl : (l:ℝ) ≤ Q) (hk : (k:ℝ) ≤ Q) (hc : l.Coprime k) :
    Sound Q l ∨ Sound Q k := by
  by_contra! h
  obtain ⟨χ,hχ,hx⟩ := small_value hq hl h.1
  obtain ⟨ψ,_,hy⟩ := small_value hq hk h.2
  have hq0 : 0 < Q := by linarith
  have h16 : 1 ≤ Q^16 := one_le_pow₀ (by linarith)
  have h1 : 1+1/(testPoint Q-1) ≤ 2*Q^16 := by
    rw [testPoint,add_sub_cancel_left,one_div,one_div,inv_inv]
    linarith
  have h2 := pair_lb hc hχ ψ (test_gt hq) hl hk
  have ht : 0 < testPoint Q - 1 := by linarith [test_gt hq]
  refine h2.not_gt (lt_of_le_of_lt ?_ (show (2*Q^16)*(2/Q^12)*(2/Q^12)*Q^2 < 1 from ?_))
  · gcongr
  field_simp
  nlinarith [pow_le_pow_left₀ (by norm_num) hq 6]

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

lemma single_exception {Q : ℝ} (hq : 2 ≤ Q) :
    ∃ e : ℕ, ∀ l : ℕ, l.Prime → (l:ℝ) ≤ Q → l ≠ e → Sound Q l := by
  by_cases h : ∃ e : ℕ, e.Prime ∧ (e:ℝ) ≤ Q ∧ ¬ Sound Q e
  · obtain ⟨e,he,hQ,hn⟩ := h
    refine ⟨e,fun l hl hle hne => ?_⟩
    have : NeZero e := ⟨he.ne_zero⟩
    have : NeZero l := ⟨hl.ne_zero⟩
    exact (one_sound hq hle hQ ((Nat.coprime_primes hl he).mpr hne)).resolve_right hn
  exact ⟨0,fun l hl hle _ => by_contra fun h' => h ⟨l,hl,hle,h'⟩⟩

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

noncomputable def fee (A : Finset ℕ) :=
  ∏ p ∈ A, (primeEulerFactor p)⁻¹

lemma fee_pos {A : Finset ℕ} (ha : ∀ p ∈ A, Nat.Prime p) : 0 < fee A :=
  prod_pos fun p hp => inv_pos.mpr (primeEulerFactor_bounds (ha p hp)).1

lemma fee_mono {A B : Finset ℕ} (h : A ⊆ B) (hb : ∀ p ∈ B, Nat.Prime p) :
    fee A ≤ fee B := by
  apply prod_le_prod_of_subset_of_one_le h
  · exact fun p hp => (inv_pos.mpr (primeEulerFactor_bounds (hb p (h hp))).1).le
  intro p hp _
  obtain ⟨h1,h2⟩ := primeEulerFactor_bounds (hb p hp)
  exact (one_le_inv₀ h1).mpr h2

lemma fee_upper {A : Finset ℕ} (ha : ∀ p ∈ A, Nat.Prime p) :
    fee A ≤ Real.exp (2 + mass A) := by
  let f := fun p : ℕ => 2 * (1/((p:ℝ)*p)) + 1/(p:ℝ)
  have hs : A ⊆ Icc 2 (A.sup id) :=
    fun p hp => mem_Icc.mpr ⟨(ha p hp).two_le,le_sup (f:=id) hp⟩
  have hu := (sum_le_sum_of_subset_of_nonneg hs (f:=fun x : ℕ => 1/((x:ℝ)*x))
    (fun _ _ _ => by positivity)).trans (sum_inv_sq_Icc_le (by decide : 2 ≤ 2))
  norm_num only [Nat.cast_ofNat,show (2:ℝ)-1 = 1 by norm_num,div_one] at hu
  calc
    _ ≤ ∏ p ∈ A, Real.exp (f p) := by
      apply prod_le_prod (fun p hp => (inv_pos.mpr (primeEulerFactor_bounds (ha p hp)).1).le)
      intro p hp
      have h2 : (2:ℝ) ≤ p := by exact_mod_cast (ha p hp).two_le
      have h1 : 0 < (p:ℝ) - 1 := by linarith
      have h0 : (0:ℝ) < p := by linarith
      apply le_trans _ (Real.add_one_le_exp _)
      unfold primeEulerFactor f
      rw [show (1 - (p:ℝ)⁻¹) = ((p:ℝ)-1)/p by field_simp,inv_div]
      field_simp
      linarith
    _ ≤ _ := by
      rw [← Real.exp_sum,Real.exp_le_exp]
      unfold f mass
      rw [sum_add_distrib,← mul_sum]
      linarith only [hu]

lemma small_prime (R : ℕ) : ∀ p ∈ smallMods R, Nat.Prime p :=
  fun _ hp => (small_mem.mp hp).1

lemma small_lower {R : ℕ} (hr : 2 ≤ R.sqrt) :
    Real.log R.sqrt ≤ 2 * fee (smallMods R) := by
  classical
  let A := smallMods R
  let P := Nat.primesLE R.sqrt
  have hP : ∀ p ∈ P, Nat.Prime p := fun p hp => (Nat.mem_primesLE.mp hp).2
  have hsub : A ⊆ P := filter_subset _ _
  obtain ⟨e,he⟩ := single_exception (by exact_mod_cast hr : (2:ℝ) ≤ R.sqrt)
  have h : P \ A ⊆ {e} := by
    intro p hp
    obtain ⟨hm,hn⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hle,hpr⟩ := Nat.mem_primesLE.mp hm
    exact mem_singleton.mpr (by
      by_contra hne
      exact hn (small_mem.mpr ⟨hpr,hle,he p hpr (by exact_mod_cast hle) hne⟩))
  have hd : fee (P \ A) ≤ 2 := by
    by_cases hb : (P \ A).Nonempty
    · obtain ⟨p,hp⟩ := hb
      have heq : P \ A = {p} := by
        have he' := mem_singleton.mp (h hp)
        exact Subset.antisymm (by simpa [he'] using h) (singleton_subset_iff.mpr hp)
      rw [heq,fee,prod_singleton,primeEulerFactor]
      have h2 : (2:ℝ) ≤ p := by exact_mod_cast (hP p (Finset.mem_sdiff.mp hp).1).two_le
      have h3 := inv_anti₀ (by norm_num : (0:ℝ)<2) h2
      apply (inv_le_iff_one_le_mul₀ (by linarith : (0:ℝ) < 1-(p:ℝ)⁻¹)).mpr
      linarith
    rw [not_nonempty_iff_eq_empty.mp hb,fee,prod_empty]
    norm_num
  have hx : fee (P \ A) * fee A = fee P := prod_sdiff hsub
  exact (primeEulerProduct_ge _).trans (hx.ge.trans
    (mul_le_mul_of_nonneg_right hd (fee_pos (small_prime R)).le))

noncomputable def feeCost := (16160:ℝ) * Real.exp 24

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

def evenCap (X R m : ℕ) := (capped X R m).filter (2 ∣ ·)

end OMA.A277312
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

lemma scale_top : Tendsto scale atTop atTop := by
  refine tendsto_atTop.2 fun R => ?_
  filter_upwards [eventually_gt_atTop (sizeR R)] with x hx
  by_contra! hc
  have := (scale_le x).trans (size_mono hc.le)
  omega

lemma adjacent_log {R : ℕ} (hr : 1 ≤ R) :
    Real.log (sizeR R) ≤ 32 * Real.log (sizeR (R-1)) := by
  rw [(log_sizes R).2,(log_sizes (R-1)).2,level_prev hr,Nat.cast_pow,Real.log_pow]
  unfold exponentR
  rw [Nat.sub_add_cancel hr]
  push_cast
  have hR : (1:ℝ) ≤ R := by exact_mod_cast hr
  nlinarith [log_nat_nonneg (levelR (R-1))]

def gapPrime (k : ℕ) := k - carmichael k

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

lemma mass_sides {X : ℕ} (hx : 0 < X) :
    Real.log X ≤ mass (Icc 1 X) ∧ mass (Icc 1 X) ≤ 1+Real.log X := by
  simp only [mass,one_div]
  exact ⟨(Real.log_le_log (by positivity : (0:ℝ) < X)
    (Nat.cast_le.mpr (Nat.le_succ X))).trans (Aux.log_add_one_le_sum_inv _),inv_interval X⟩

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

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

variable {c : ℕ → ℝ}

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

variable {c : ℕ → ℝ}

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma general_root {n X B : ℕ} (hn : 0 < n) (hx : B^(n*2) ≤ X) :
    ∃ v : ℕ, B ≤ v ∧ v^n ≤ X.sqrt ∧ X < (v+1)^(n*2) := by
  have h0 : n*2 ≠ 0 := by omega
  let v := (n*2).nthRoot X
  have h : ∀ a, a ≤ v ↔ a^(n*2) ≤ X := fun _ => Nat.le_nthRoot_iff h0
  refine ⟨v,(h B).mpr hx,Nat.le_sqrt.mpr ?_,lt_of_not_ge (fun h' =>
    (Nat.lt_succ_self v).not_ge ((h (v+1)).mpr h'))⟩
  have hh := (h v).mp le_rfl
  rwa [pow_mul,sq] at hh

lemma general_root_log {n X v : ℕ} (hx : 0 < X) (hv : 2 ≤ v)
    (hu : X < (v+1)^(n*2)) :
    Real.log X ≤ (4*(n:ℝ)) * Real.log v := by
  have hv' : v+1 ≤ v^2 := by nlinarith
  have h : X ≤ v^(2*(n*2)) := hu.le.trans
    ((Nat.pow_le_pow_left hv' _).trans_eq (pow_mul v 2 (n*2)).symm)
  have hl := Real.log_le_log (Nat.cast_pos.mpr hx : (0:ℝ)<X) (Nat.cast_le.mpr h)
  rw [Nat.cast_pow,Real.log_pow,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat] at hl
  linarith only [hl]

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

open OMA.TotientPrimePairs Nat
open scoped ArithmeticFunction.omega

-- The interval sieve and its remainder estimate are adapted from
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c660daf760d1c8aed5f8ff31efbf604df996df5e/proofs/oeis-a301587.R1.H2.lean#L1669-L1767
lemma sieve_shift (a : ℕ) {g V N : ℕ} (hV : 2 ≤ V) (hg : 0 < g) :
    (((range N).filter (fun n => (modulus g V).Coprime
      (linearPair g 0 a 1 n))).card : ℝ) ≤
      2 * N * ratio g / Real.log (V : ℝ) + (V : ℝ)^640 := by
  let F := linearPair g 0 a 1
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
    obtain ⟨r,hr,hr'⟩ := linear_root_nat (c:=a) hp (good_mem (hmem p hp hd)).2.2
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
        exact linearPair_periodic g 0 a 1 d n (n%d) (by simp [Nat.ModEq])
      have hRcard : R.card = ∏ p ∈ d.primeFactors, K p := by
        rw [residues_card_crt F (linearPair_periodic g 0 a 1) hdsq]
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

lemma ratio_one_val : ratio 1 = 1 := by simp [ratio]

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

open scoped Topology
open DirichletCharacter
variable {D : ℕ} [NeZero D] {χ : DirichletCharacter ℂ D}

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

open scoped Topology
open DirichletCharacter
variable {D : ℕ} [NeZero D] {χ : DirichletCharacter ℂ D}

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

open scoped Topology
open DirichletCharacter
variable {D : ℕ} [NeZero D] {χ : DirichletCharacter ℂ D}

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

open scoped Topology
open DirichletCharacter
variable {D : ℕ} [NeZero D] {χ : DirichletCharacter ℂ D}

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

open scoped Topology
open DirichletCharacter
variable {D : ℕ} [NeZero D] {χ : DirichletCharacter ℂ D}

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

open scoped Topology
open DirichletCharacter
variable {D : ℕ} [NeZero D] {χ : DirichletCharacter ℂ D}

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

lemma primeErr_nn (n : ℕ) : 0 ≤ primeErr n := by
  have h : 0 ≤ vonMangoldt n := vonMangoldt_nonneg
  unfold primeErr
  split <;> positivity

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

open scoped Topology
open DirichletCharacter
variable {D : ℕ} [NeZero D] {χ : DirichletCharacter ℂ D}

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

open scoped Topology
open DirichletCharacter
variable {D : ℕ} [NeZero D] {χ : DirichletCharacter ℂ D}

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

noncomputable def signLog (p : ℕ) := Real.log p / p

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma sizeR_log_large (R : ℕ) : 16 ≤ Real.log (sizeR R) := by
  simpa only [show (2:ℝ)^4 = 16 by norm_num] using (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2)
    (by omega : 4 ≤ 4*(R+1))).trans (log_size_low R)

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

open scoped Topology
open DirichletCharacter
variable {D : ℕ} [NeZero D] {χ : DirichletCharacter ℂ D}

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

open scoped Topology
open DirichletCharacter
variable {D : ℕ} [NeZero D] {χ : DirichletCharacter ℂ D}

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

lemma rare_uniform (A B C : ℕ → ℕ → ℕ → ℕ) :
    ∀ᶠ R in atTop, ∀ Y : ℕ, 2 ≤ Y → Y ≤ sizeR R →
    ((rareCase R Y A B C).card:ℝ) ≤ Y / Real.log (sizeR R)^2 := by
  filter_upwards [small_power,log_size_upper,log_size_top.eventually (eventually_ge_atTop 1),
    eventually_ge_atTop 1] with R h hu hl hR Y hY hy
  have h0 : 0 < Y := by have := block_lower hR; have := level_ge R; omega
  let L := Real.log (sizeR R)
  have hL : 0 < L := by unfold L; linarith
  have hlg : 0 ≤ 1 + Real.log Y := by linarith [log_nat_nonneg Y]
  have hh : 1 + Real.log Y ≤ 2*L := by
    have hh := Real.log_le_log (by positivity : 0 < (Y:ℝ)) (by exact_mod_cast hy : (Y:ℝ) ≤ sizeR R)
    unfold L; linarith
  refine (rareCase_count R Y A B C).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ (capG R:ℝ)^2 * (Y:ℝ) * (2*L)^3 * L^2 := by gcongr
    _ = (Y:ℝ) * ((capG R:ℝ)^2 * L^5 * 8) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_trans (by unfold L; gcongr) h) (by positivity)

lemma overlap_uniform : ∀ᶠ R in atTop, ∀ Y : ℕ, 2 ≤ Y → Y ≤ sizeR R →
    ((overlap Y (threshold R)).card:ℝ) ≤ 4 * (Y / Real.log (sizeR R)^2) ∧
    ((crowded Y R).card:ℝ) ≤ Real.exp 4 ^ 2 * 4 * (Y / Real.log (sizeR R)^2) := by
  filter_upwards [log_size_upper] with R hu Y hY hy
  let L := Real.log (sizeR R)
  have hL : 1 ≤ L := le_trans (by norm_num : (1:ℝ) ≤ 16) (sizeR_log_large R)
  have h0 : 0 < L := by linarith
  have hh : 1 + Real.log Y ≤ 2*L := by
    have hh := Real.log_le_log (by positivity : 0 < (Y:ℝ)) (by exact_mod_cast hy : (Y:ℝ) ≤ sizeR R)
    unfold L at *; linarith
  have hp : 0 ≤ 1 + Real.log Y := by linarith [log_nat_nonneg Y]
  have hpow : L^4 ≤ threshold R := by
    refine (pow_le_pow_left₀ h0.le hu _).trans ?_
    unfold threshold
    rw [← pow_mul,show 5*R*4 = 20*R by omega,Nat.cast_pow,Nat.cast_ofNat]
  have ht : (threshold R:ℝ) ≤ (2:ℝ)^(40*R) := by
    unfold threshold
    exact_mod_cast Nat.pow_le_pow_right (show 0 < 2 by decide) (show 20*R ≤ 40*R by omega)
  constructor
  · refine (overlap_count (by unfold threshold;positivity) _).trans ?_
    calc
      _ ≤ (Y:ℝ) * (2*L)^2 / L^4 := by gcongr
      _ = 4 * (Y / L^2) := by field_simp;ring
  have hc := crowded_count hY R
  rw [mul_comm,←le_div_iff₀ (by positivity)] at hc
  refine hc.trans ?_
  calc
    _ ≤ (Y:ℝ) * (Real.exp 4 * (2*L))^2 / L^4 := by
      have := hpow.trans ht
      gcongr
    _ = Real.exp 4 ^ 2 * 4 * (Y / L^2) := by field_simp;ring
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

def powerErrors (S Y : ℕ) :=
  (overlap Y (threshold S) ∪ crowded Y S) ∪ (badSimple S Y ∪ badSlope S Y)

lemma real_union_le {A B : Finset ℕ} {a b : ℝ} (h : (A.card:ℝ) ≤ a)
    (g : (B.card:ℝ) ≤ b) : ((A ∪ B).card:ℝ) ≤ a+b := by
  exact le_trans (by exact_mod_cast card_union_le A B : ((A ∪ B).card:ℝ) ≤ A.card+(B.card:ℝ))
    (add_le_add h g)

lemma power_errors : ∀ᶠ S : ℕ in atTop, ∀ Y : ℕ, 2 ≤ Y → Y ≤ sizeR S →
    ((powerErrors S Y).card:ℝ) ≤ (6 + Real.exp 4 ^ 2 * 4) * (Y / Real.log (sizeR S)^2) := by
  filter_upwards [overlap_uniform,rare_uniform (fun _ _ _ => 1) (fun _ _ _ => 0) (fun _ _ _ => 1),
    rare_uniform (fun u g h => g*u-carmichael u/h) (fun u _ h => carmichael u/h)
      (fun _ _ _ => 0)] with S ho hs hb Y hl hy
  obtain ⟨h1,h2⟩ := ho Y hl hy
  exact (real_union_le (real_union_le h1 h2)
    (real_union_le (hs Y hl hy) (hb Y hl hy))).trans_eq (by ring)
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

variable (P : ℕ → Prop)

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

variable (P : ℕ → Prop)

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

variable (P : ℕ → Prop)

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma cyclic_iff_cop {k : ℕ} (hk : 2 < k) : Cyclic k ↔ k.Coprime (carmichael k) := by
  refine ⟨Cyclic.cop,fun h =>
    ⟨Nat.squarefree_iff_prime_squarefree.mpr (fun q hq hqk => ?_),h⟩⟩
  have hd : q ∣ k := (dvd_mul_right q q).trans hqk
  apply (fun h' => hq.dvd_iff_not_coprime.mp h' (h.of_dvd_left hd))
  by_cases he : q = 2
  · subst q;exact lam_even hk
  rw [←sq] at hqk
  apply dvd_trans _ (carmichael_dvd hqk)
  rw [odd_prime_sq hq he]
  exact dvd_mul_right ..

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

variable (n : ℕ)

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

def screen (T : Finset ℕ) (m : ℕ) := ∀ p ∈ T, ¬p ∣ m
instance decScreen (T : Finset ℕ) (m : ℕ) : Decidable (screen T m) := by
  unfold screen; infer_instance

def screened (T A : Finset ℕ) := A.filter (screen T)

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma rough_square {Z n : ℕ} (hn : 1 < n) (hc : ¬n.Prime)
    (h : ∀ p, Nat.Prime p → p ∣ n → Z < p) : Z^2 < n := by
  have hp := h _ (Nat.minFac_prime hn.ne') (Nat.minFac_dvd n)
  exact (Nat.pow_lt_pow_left hp (by decide : 2 ≠ 0)).trans_le
    (Nat.minFac_sq_le_self (by omega) hc)

def primeSlice (Z Y : ℕ) := Nat.primesLE Y \ Nat.primesLE Z

lemma mem_primeSlice {Z Y p : ℕ} : p ∈ primeSlice Z Y ↔ Z < p ∧ p ≤ Y ∧ p.Prime := by
  rw [primeSlice,Finset.mem_sdiff,Nat.mem_primesLE,Nat.mem_primesLE]
  exact ⟨fun h => ⟨lt_of_not_ge (fun h' => h.2 ⟨h',h.1.2⟩),h.1⟩,
    fun h => ⟨h.2,fun h' => h.1.not_ge h'.1⟩⟩

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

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

lemma gapPrime_odd_input {m : ℕ} (ho : Odd (gapPrime m)) (hh : 1 < gapPrime m) :
    2 < m ∧ Odd m := by
  have h : 2 < m := by
    have h0 := hh.trans_le (gapPrime_le m)
    have hm := lam_pos (show 0 < m by omega)
    unfold gapPrime at hh;omega
  have hl := lam_even h
  have hm := lam_le_self (show 0 < m by omega)
  simp only [Nat.odd_iff,gapPrime] at ho ⊢
  omega

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

def earlyMiss (T : Finset ℕ) (X : ℕ) :=
  (screened T (Icc 2 X)).filter fun m => m ∉ (Icc 1 (2*m)).image gapPrime

lemma earlyMiss_iff {T : Finset ℕ} {X m : ℕ} :
    m ∈ earlyMiss T X ↔ (2 ≤ m ∧ m ≤ X) ∧ screen T m ∧
      ∀ k, 1 ≤ k → k ≤ 2*m → gapPrime k ≠ m := by
  simp only [earlyMiss,screened,mem_filter,mem_Icc,mem_image]
  grind

lemma earlyMiss_witness {T : Finset ℕ} {X p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hm : p ∈ earlyMiss T X) : ∀ k < p^2, k - carmichael k ≠ p := by
  intro k hk he
  obtain ⟨hl,ho,hs,h⟩ := witness_shape hp hp2.ne' hk he
  have hu := two_lam_lt (hp2.trans hl) ho hs h
  exact (earlyMiss_iff.mp hm).2.2 k (by omega) (by omega) he

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma earlyMiss_anti {T S : Finset ℕ} (h : T ⊆ S) (X : ℕ) :
    earlyMiss S X ⊆ earlyMiss T X := by
  intro n hn
  obtain ⟨hh,hs,ht⟩ := earlyMiss_iff.mp hn
  exact earlyMiss_iff.mpr ⟨hh,fun p hp => hs p (h hp),ht⟩
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

open DirichletCharacter

lemma signLog_nn (p : ℕ) : 0 ≤ signLog p := div_nonneg (log_nat_nonneg _) (by positivity)

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma win_log_top : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

def freeOutput (X Z : ℕ) := earlyMiss (Nat.primesLE Z) X

lemma freeOutput_mem {m X Z : ℕ} :
    m ∈ freeOutput X Z ↔ (2 ≤ m ∧ m ≤ X) ∧ (∀ p, Nat.Prime p → p ∣ m → Z < p) ∧
      ∀ k, 1 ≤ k → k ≤ 2*m → gapPrime k ≠ m := by
  rw [freeOutput,earlyMiss_iff]
  have hh : screen (Nat.primesLE Z) m ↔ ∀ p, Nat.Prime p → p ∣ m → Z < p :=
    ⟨fun h p hp hd => lt_of_not_ge fun hu => h p (Nat.mem_primesLE.mpr ⟨hu,hp⟩) hd,
      fun h p hp hd => (h p (Nat.mem_primesLE.mp hp).2 hd).not_ge (Nat.mem_primesLE.mp hp).1⟩
  rw [hh]

lemma freeOutput_anti {Z Y : ℕ} (h : Z ≤ Y) (X : ℕ) : freeOutput X Y ⊆ freeOutput X Z :=
  earlyMiss_anti (Nat.primesLE_mono h) X

lemma freeOutput_end {X m : ℕ} (hm : m ∈ freeOutput X X.sqrt) :
    Nat.Prime m ∧ X.sqrt < m := by
  obtain ⟨⟨hl,hu⟩,hs,_⟩ := freeOutput_mem.mp hm
  have h : m.Prime := by
    by_contra hn
    have hr := hs _ (Nat.minFac_prime (by omega)) (Nat.minFac_dvd m)
    exact hr.not_ge (Nat.le_sqrt'.mpr ((Nat.minFac_sq_le_self (by omega) hn).trans hu))
  exact ⟨h,hs m h dvd_rfl⟩

lemma freeOutput_empty (hf : {n : ℕ | 1 ≤ n ∧ a n = prime n ^ 2}.Finite) :
    ∀ᶠ X : ℕ in atTop, freeOutput X X.sqrt = ∅ := by
  obtain ⟨M,hM⟩ := witness_if_finite hf
  filter_upwards [sqrt_top.eventually (eventually_ge_atTop (M+2))] with X hx
  refine eq_empty_of_forall_notMem fun p hp => ?_
  obtain ⟨h,hu⟩ := freeOutput_end hp
  obtain ⟨k,hk,he⟩ := hM p (by omega) h
  exact earlyMiss_witness h (by omega) hp k hk he

def rankDrop (X p : ℕ) := freeOutput X (p-1) \ freeOutput X p

lemma rankDrop_mem {X p m : ℕ} :
    m ∈ rankDrop X p ↔ m ∈ freeOutput X (p-1) ∧ p.Prime ∧ p ∣ m := by
  rw [rankDrop,Finset.mem_sdiff]
  apply and_congr_right
  intro hm
  obtain ⟨ha,h,hk⟩ := freeOutput_mem.mp hm
  rw [freeOutput_mem,and_iff_right ha,and_iff_left hk]
  constructor
  · intro h'
    push Not at h'
    obtain ⟨l,hl,hd,hu⟩ := h'
    have := h l hl hd
    have he : l = p := by omega
    exact he ▸ And.intro hl hd
  exact fun hh h' => lt_irrefl _ (h' p hh.1 hh.2)

noncomputable def rankStock (X p : ℕ) := ((freeOutput X p).card:ℝ) + Real.sqrt X

lemma rankStock_step (X p : ℕ) :
    rankStock X (p-1) = rankStock X p + (rankDrop X p).card := by
  have he : (rankDrop X p).card + (freeOutput X p).card = (freeOutput X (p-1)).card :=
    card_sdiff_add_card_eq_card (freeOutput_anti (Nat.sub_le ..) X)
  rw [rankStock,rankStock,←he,Nat.cast_add]
  ring

lemma rankStock_pos {X : ℕ} (hx : 0 < X) (p : ℕ) : 0 < rankStock X p := by
  unfold rankStock;positivity
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma log_ratio_gap {u v : ℝ} (hv : 0 < v) (h : v ≤ u) :
    Real.log u - Real.log v ≤ (u-v)/Real.sqrt (u*v) := by
  have hu := hv.trans_le h
  have hh := Real.self_le_sinh_iff.mpr (div_nonneg
    (sub_nonneg.mpr (Real.log_le_log hv h)) (by norm_num : (0:ℝ) ≤ 2))
  rw [Real.sinh_eq,Real.exp_neg,Real.exp_half,Real.exp_sub,Real.exp_log hv,Real.exp_log hu,
    Real.sqrt_div hu.le,inv_div] at hh
  rw [Real.sqrt_mul hu.le]
  refine le_trans (b:=Real.sqrt u / Real.sqrt v - Real.sqrt v / Real.sqrt u)
    (by linarith only [hh]) ?_
  field_simp
  nlinarith only [Real.sq_sqrt hu.le,Real.sq_sqrt hv.le]

lemma rankStock_same {p : ℕ} (hp : ¬p.Prime) (X : ℕ) : rankStock X (p-1) = rankStock X p := by
  have h : rankDrop X p = ∅ := eq_empty_of_forall_notMem fun _ hm => hp (rankDrop_mem.mp hm).2.1
  simp [rankStock_step X p,h]

lemma rank_telescope (X Y : ℕ) (f : ℝ → ℝ) :
    ∑ p ∈ Nat.primesLE Y, (f (rankStock X (p-1)) - f (rankStock X p)) =
    f (rankStock X 0) - f (rankStock X Y) := by
  have hh : Nat.primesLE Y = primeSlice 0 Y := by
    ext p
    rw [Nat.mem_primesLE,mem_primeSlice]
    exact ⟨fun h => ⟨h.2.pos,h⟩,And.right⟩
  rw [hh,primeSlice_filter,sum_filter]
  have he (p : ℕ) : (if p.Prime then f (rankStock X (p-1)) - f (rankStock X p) else 0) =
      f (rankStock X (p-1)) - f (rankStock X p) := by
    split
    · rfl
    rename_i hp;rw [rankStock_same hp,sub_self]
  simp_rw [he]
  clear hh
  induction Y with
  | zero => simp
  | succ Y ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le _),Nat.add_sub_cancel,ih]
    ring

noncomputable def rankGap (X p : ℕ) :=
  (rankDrop X p).card / Real.sqrt (rankStock X (p-1)*rankStock X p)

lemma rankGap_le {X : ℕ} (hx : 0 < X) (p : ℕ) :
    Real.log (rankStock X (p-1)) - Real.log (rankStock X p) ≤ rankGap X p := by
  have h : rankStock X p ≤ rankStock X (p-1) :=
    by rw [rankStock_step];exact le_add_of_nonneg_right (by positivity)
  exact (log_ratio_gap (rankStock_pos hx p) h).trans_eq (by
    unfold rankGap
    rw [rankStock_step,add_sub_cancel_left])

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

noncomputable def primeLogSum (Y : ℕ) := ∑ p ∈ Nat.primesLE Y, Real.log p / p

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

noncomputable def rankLog (X p : ℕ) :=
  Real.log (rankStock X (p-1)) - Real.log (rankStock X p)

lemma rankLog_nn {X : ℕ} (hx : 0 < X) (p : ℕ) : 0 ≤ rankLog X p := by
  apply sub_nonneg.mpr
  apply Real.log_le_log (rankStock_pos hx p)
  rw [rankStock_step]
  exact le_add_of_nonneg_right (by positivity)

lemma rankLog_gap {X : ℕ} (hx : 0 < X) (p : ℕ) :
    (rankLog X p)^2 ≤ (rankGap X p)^2 :=
  pow_le_pow_left₀ (rankLog_nn hx p) (rankGap_le hx p) 2

lemma rankLog_tel {Z Y : ℕ} (h : Z ≤ Y) (X : ℕ) :
    (∑ p ∈ primeSlice Z Y, rankLog X p) =
      Real.log (rankStock X Z) - Real.log (rankStock X Y) := by
  rw [primeSlice,sum_sdiff_eq_sub (Nat.primesLE_mono h)]
  unfold rankLog
  rw [rank_telescope,rank_telescope]
  ring

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma rankStock_sqrt (X Y : ℕ) : Real.sqrt X ≤ rankStock X Y :=
  le_add_of_nonneg_left (Nat.cast_nonneg _)

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma rough_preimage_shape {k : ℕ} (ho : Odd (gapPrime k)) (hh : 1 < gapPrime k)
    (hc : ¬Cyclic k) :
    ∃ p, Nat.Prime p ∧ p ∣ gapPrime k ∧
      (p^2 ∣ k ∨ ∃ q, Nat.Prime q ∧ p < q ∧ p ∣ q-1 ∧ p*q ∣ k) := by
  obtain ⟨hk,ho'⟩ := gapPrime_odd_input ho hh
  by_cases hs : Squarefree k
  · obtain ⟨p,hp,hk',hl⟩ := Nat.Prime.not_coprime_iff_dvd.mp (mt (cyclic_iff_cop hk).mpr hc)
    obtain ⟨q,hq,hlt,hd⟩ := lam_parent hs (Nat.mem_primeFactors.mpr
      ⟨hp,hl,(lam_pos (by omega : 0 < k)).ne'⟩)
    have hpr := Nat.prime_of_mem_primeFactors hq
    rw [lam_prime_all hpr] at hd
    exact ⟨p,hp,Nat.dvd_sub hk' hl,Or.inr ⟨q,hpr,hlt,hd,
      ((Nat.coprime_primes hp hpr).mpr hlt.ne).mul_dvd_of_dvd_of_dvd
      hk' (Nat.dvd_of_mem_primeFactors hq)⟩⟩
  rw [Nat.squarefree_iff_prime_squarefree] at hs
  push Not at hs
  obtain ⟨p,hp,h⟩ := hs
  have hd : p ∣ k := (dvd_mul_right p p).trans h
  have hpo := Nat.odd_iff.mp (ho'.of_dvd_nat hd)
  rw [←sq] at h
  have hl : p ∣ carmichael k := by
    apply dvd_trans _ (carmichael_dvd h)
    rw [odd_prime_sq hp (by omega)]
    exact dvd_mul_right ..
  exact ⟨p,hp,Nat.dvd_sub hd hl,Or.inl h⟩

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma cyclic_input_le {k : ℕ} (h : Cyclic k) (ho : Odd (gapPrime k)) (hh : 1 < gapPrime k) :
    1 ≤ k ∧ k ≤ 2*gapPrime k := by
  obtain ⟨hk,ho'⟩ := gapPrime_odd_input ho hh
  have hn : ¬k.Prime := by
    intro hp
    rw [gapPrime,lam_prime_all hp] at hh
    omega
  have hl := two_lam_lt hk ho' h.sq hn
  unfold gapPrime;omega

open scoped Classical in
noncomputable def cyclicMiss (X Z : ℕ) := (screened (Nat.primesLE Z) (Icc 2 X)).filter
  (fun m => ∀ k, Cyclic k → gapPrime k ≠ m)

lemma cyclicMiss_mem {X Z m : ℕ} :
    m ∈ cyclicMiss X Z ↔ (2 ≤ m ∧ m ≤ X) ∧ (∀ p, Nat.Prime p → p ∣ m → Z < p) ∧
      ∀ k, Cyclic k → gapPrime k ≠ m := by
  classical
  rw [cyclicMiss,mem_filter,screened,mem_filter,mem_Icc]
  have hh : screen (Nat.primesLE Z) m ↔ ∀ p, Nat.Prime p → p ∣ m → Z < p :=
    ⟨fun h p hp hd => lt_of_not_ge fun hu => h p (Nat.mem_primesLE.mpr ⟨hu,hp⟩) hd,
      fun h p hp hd => (h p (Nat.mem_primesLE.mp hp).2 hd).not_ge (Nat.mem_primesLE.mp hp).1⟩
  rw [hh,and_assoc]

lemma cyclicMiss_prime {Z p X : ℕ} (hp : p.Prime) (hz : 2 ≤ Z) (hm : p ∈ cyclicMiss X Z) :
    p ∈ freeOutput X Z := by
  obtain ⟨hh,hs,hc⟩ := cyclicMiss_mem.mp hm
  have hp2 := hz.trans_lt (hs p hp dvd_rfl)
  refine freeOutput_mem.mpr ⟨hh,hs,fun k _ hk he => ?_⟩
  have hlt : k < p^2 := hk.trans_lt (by nlinarith)
  exact hc k ⟨(witness_shape hp hp2.ne' hlt he).2.2.1,coprime_witness hp hp2 hlt he⟩ he
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma lam_near_twice {s : ℕ} (hs : s.Prime) (h3 : 3 < s) (hq : Nat.Prime (2*s+1)) :
    carmichael (s*(2*s+1)) = s*(s-1) := by
  have h2 : 2 ∣ s-1 := by have := Nat.odd_iff.mp (hs.odd_of_ne_two (by omega));omega
  have hc : s.Coprime (s-1) := hs.coprime_iff_not_dvd.mpr
    (fun h => by have := Nat.le_of_dvd (by omega) h;omega)
  rw [carmichael_mul ((Nat.coprime_primes hs hq).mpr (by omega)),lam_prime_all hs,lam_prime_all hq,
    Nat.add_sub_cancel]
  apply Nat.dvd_antisymm
  · exact Nat.lcm_dvd (dvd_mul_left ..) (by rw [mul_comm 2];exact Nat.mul_dvd_mul_left _ h2)
  exact hc.mul_dvd_of_dvd_of_dvd ((dvd_mul_left s 2).trans (Nat.dvd_lcm_right ..))
    (Nat.dvd_lcm_left ..)

lemma gap_near_twice {s : ℕ} (hs : s.Prime) (h3 : 3 < s) (hq : Nat.Prime (2*s+1)) :
    gapPrime (s*(2*s+1)) = s*(s+2) := by
  rw [gapPrime,lam_near_twice hs h3 hq,←Nat.mul_sub,show 2*s+1-(s-1)=s+2 by omega]

lemma no_near_square {s k : ℕ} (hs : s.Prime) (h3 : 3 < s) (ho : Odd k)
    (hd : s^2 ∣ k) (h1 : s < gapPrime k) (h2 : gapPrime k < 2*s^2)
    (hk : k ≤ 2*gapPrime k) : False := by
  obtain ⟨m,rfl⟩ := hd
  have hm := Nat.odd_iff.mp (ho.of_dvd_nat (dvd_mul_left ..))
  have hu : m < 4 := Nat.lt_of_mul_lt_mul_left (a:=s^2)
    (by linarith only [hk,h2])
  have he := odd_prime_sq hs (by omega)
  rcases (show m=1 ∨ m=3 by omega) with rfl | rfl
  · rw [mul_one,gapPrime,he,Nat.mul_sub,mul_one,←sq] at h1;omega
  have hc := ((Nat.coprime_primes hs Nat.prime_three).mpr (by omega)).pow_left 2
  have hv := lam_even h3.le
  have ht : 2 ∣ carmichael (s^2) := hv.trans (carmichael_dvd (dvd_pow_self s (by decide)))
  have hl : carmichael (s^2*3) = carmichael (s^2) := by
    rw [carmichael_mul hc,lam_prime_all Nat.prime_three]
    exact Nat.dvd_antisymm (Nat.lcm_dvd dvd_rfl ht) (Nat.dvd_lcm_left ..)
  rw [gapPrime,hl,he,Nat.mul_sub,mul_one,←sq] at h2
  omega

lemma only_near_twice {s q k : ℕ} (hs : s.Prime) (h3 : 3 < s)
    (hq : q.Prime) (hlt : s < q) (hd : s ∣ q-1) (h : s*q ∣ k)
    (h2 : gapPrime k < 2*s^2) (hk : k ≤ 2*gapPrime k) (ho : Odd k) :
    q = 2*s+1 ∧ k = s*q := by
  obtain ⟨u,hu⟩ := hd
  obtain ⟨m,rfl⟩ := h
  have hm := Nat.odd_iff.mp (ho.of_dvd_nat (dvd_mul_left ..))
  have hu' : u < 4 := by
    by_contra! ht
    have hh := Nat.mul_le_mul_left s ht
    have hq' : 4*s ≤ q := by omega
    have hh' := Nat.le_mul_of_pos_right (s*q) (show 0 < m by omega)
    nlinarith only [hk,h2,hh',Nat.mul_le_mul_left s hq']
  have hu0 : u ≠ 0 := by rintro rfl;simp at hu;omega
  have he : Odd s := hs.odd_of_ne_two (by omega)
  have hq' : Odd q := hq.odd_of_ne_two (by omega)
  have hu2 : u=2 := by
    by_contra hn
    have ht := Nat.odd_iff.mp (he.mul (Nat.odd_iff.mpr (show u%2=1 by omega)))
    rw [←hu] at ht
    have := Nat.odd_iff.mp hq';omega
  have heq : q = 2*s+1 := by subst u;omega
  have hu : m < 2 := by
    by_contra! hh
    nlinarith only [hk,h2,Nat.mul_le_mul_left (s*q) hh,congrArg (fun n => s*n) heq,
      Nat.zero_le s]
  exact ⟨heq,by rw [show m=1 by omega,mul_one]⟩

lemma near_preimage {s k : ℕ} (hs : s.Prime) (h3 : 3 < s) (ho : Odd k)
    (h : s^2 ∣ k ∨ ∃ q, Nat.Prime q ∧ s < q ∧ s ∣ q-1 ∧ s*q ∣ k)
    (h1 : s < gapPrime k) (h2 : gapPrime k < 2*s^2) (hk : k ≤ 2*gapPrime k) :
    Nat.Prime (2*s+1) ∧ k = s*(2*s+1) ∧ gapPrime k = s*(s+2) := by
  rcases h with h|⟨q,hq,hlt,hd,h⟩
  · exact False.elim (no_near_square hs h3 ho h h1 h2 hk)
  obtain ⟨rfl,rfl⟩ := only_near_twice hs h3 hq hlt hd h h2 hk ho
  exact ⟨hq,rfl,gap_near_twice hs h3 hq⟩

lemma balanced_noncyclic {p r k : ℕ} (hp : p.Prime) (hr : r.Prime) (h3 : 3 < p)
    (hle : p ≤ r) (hlt : r < 2*p) (hc : ¬Cyclic k) (he : gapPrime k = p*r)
    (hk : k ≤ 2*(p*r)) :
    r=p+2 ∧ Nat.Prime (2*p+1) ∧ k=p*(2*p+1) := by
  have ho : Odd (gapPrime k) := he.symm ▸
    (hp.odd_of_ne_two (by omega)).mul (hr.odd_of_ne_two (by omega))
  have hh : 1 < gapPrime k := by rw [he];nlinarith
  have ho' := (gapPrime_odd_input ho hh).2
  obtain ⟨s,hs,hd,h⟩ := rough_preimage_shape ho hh hc
  rw [he] at hd
  have hu : s = p ∨ s = r := by
    rw [hs.dvd_mul,Nat.prime_dvd_prime_iff_eq hs hp,Nat.prime_dvd_prime_iff_eq hs hr] at hd
    exact hd
  have h1 : s < gapPrime k := by rw [he];nlinarith [show s ≤ r by omega]
  have h2 : gapPrime k < 2*s^2 := by
    rw [he]
    nlinarith only [Nat.mul_lt_mul_of_pos_left hlt hp.pos,
      Nat.pow_le_pow_left (show p ≤ s by omega) 2]
  obtain ⟨hq,hk',hg⟩ := near_preimage hs (by omega) ho' h h1 h2 (by omega)
  have he' : s=p := by
    rcases hu with hu|hu
    · exact hu
    subst s
    rw [he,mul_comm p] at hg
    have := Nat.eq_of_mul_eq_mul_left hr.pos hg;omega
  subst s
  exact ⟨Nat.eq_of_mul_eq_mul_left hp.pos (he.symm.trans hg),hq,hk'⟩
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma balanced_pair {n Z X : ℕ} (hz : 3 ≤ Z) (hx : X ≤ 2*Z^2)
    (hn : 2 ≤ n ∧ n ≤ X) (hr : ∀ p, Nat.Prime p → p ∣ n → Z < p)
    (hc : ¬n.Prime) :
    ∃ p ∈ primeSlice Z X.sqrt, ∃ r ∈ primeSlice Z (X/p), p ≤ r ∧ r < 2*p ∧ p*r = n := by
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hd : p ∣ n := Nat.minFac_dvd n
  have hpZ := hr _ hp hd
  have hs : p^2 ≤ n := Nat.minFac_sq_le_self (by omega) hc
  have hu : n < 2*p^2 := hn.2.trans_lt (hx.trans_lt
    (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hpZ (by decide)) (by decide)))
  have he : p*(n/p) = n := Nat.mul_div_cancel' hd
  have hl : p ≤ n/p := (Nat.le_div_iff_mul_le hp.pos).mpr (by rwa [←sq])
  have hu' : n/p < 2*p := Nat.lt_of_mul_lt_mul_left (a:=p) (by linarith only [hu,he])
  have hd' : n/p ∣ n := Nat.div_dvd_of_dvd hd
  have hq : (n/p).Prime := by
    by_contra h
    have hh := rough_square (by omega : 1 < n/p) h (fun _ hp hd => hr _ hp (hd.trans hd'))
    have h' : Z^2 * p < n := (Nat.mul_lt_mul_of_pos_right hh hp.pos).trans_eq
      (Nat.div_mul_cancel hd)
    exact h'.not_ge (hn.2.trans (hx.trans (by rw [mul_comm 2];exact Nat.mul_le_mul_left _ hp.two_le)))
  exact ⟨p,mem_primeSlice.mpr ⟨hpZ,Nat.le_sqrt'.mpr (hs.trans hn.2),hp⟩,n/p,
    mem_primeSlice.mpr ⟨hr _ hq hd',Nat.div_le_div_right hn.2,hq⟩,hl,hu',he⟩

def twinExceptions (Z Y : ℕ) :=
  ((primeSlice Z Y).filter fun p => (p+2).Prime ∧ (2*p+1).Prime).image (fun p => p*(p+2))

lemma balanced_miss_sub {Z X : ℕ} (hz : 3 ≤ Z) (hx : X ≤ 2*Z^2) :
    cyclicMiss X Z ⊆ freeOutput X Z ∪ twinExceptions Z X.sqrt := by
  intro n hn
  by_cases hnp : n.Prime
  · exact mem_union_left _ (cyclicMiss_prime hnp (by omega) hn)
  obtain ⟨hh,hs,hc⟩ := cyclicMiss_mem.mp hn
  by_cases h : ∀ k, 1 ≤ k → k ≤ 2*n → gapPrime k ≠ n
  · exact mem_union_left _ (freeOutput_mem.mpr ⟨hh,hs,h⟩)
  push Not at h
  obtain ⟨k,_,hk,he⟩ := h
  obtain ⟨p,hp,r,hr,hle,hlt,rfl⟩ := balanced_pair hz hx hh hs hnp
  obtain ⟨hpl,_,hpr⟩ := mem_primeSlice.mp hp
  obtain ⟨rfl,hpq,_⟩ := balanced_noncyclic hpr (mem_primeSlice.mp hr).2.2
    (by omega) hle hlt (fun h => hc k h he) he hk
  exact mem_union_right _ (mem_image.mpr ⟨p,mem_filter.mpr
    ⟨hp,(mem_primeSlice.mp hr).2.2,hpq⟩,rfl⟩)

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

noncomputable def bandEnergy (X Z : ℕ) :=
  ∑ p ∈ primeSlice Z X.sqrt, (p:ℝ)*(rankLog X p)^2

open scoped Classical in
noncomputable def unmadePairs (X Z : ℕ) :=
  (cyclicMiss X Z).filter (fun n => ¬n.Prime)

lemma bandEnergy_nn (X Z : ℕ) : 0 ≤ bandEnergy X Z := sum_nonneg fun _ _ => by positivity

lemma bandEnergy_lower {X Z : ℕ} (hz : Z ≤ X.sqrt) :
    (Real.log (rankStock X Z) - Real.log (rankStock X X.sqrt))^2 ≤
      mass (primeSlice Z X.sqrt) * bandEnergy X Z := by
  rw [←rankLog_tel hz]
  have he := sum_mul_sq_le_sq_mul_sq (primeSlice Z X.sqrt)
    (fun p => 1/Real.sqrt p) (fun p => Real.sqrt p * rankLog X p)
  have hh (p : ℕ) (hp : p ∈ primeSlice Z X.sqrt) :
      (1/Real.sqrt p) * (Real.sqrt p * rankLog X p) = rankLog X p := by
    have := (mem_primeSlice.mp hp).2.2.pos
    field_simp
  rw [sum_congr rfl hh] at he
  simpa only [div_pow,one_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),bandEnergy,mass] using he

lemma unmadePairs_bound {X Z : ℕ} (hz : 3 ≤ Z) (hu : X ≤ 2*Z^2) :
    ((unmadePairs X Z).card:ℝ) ≤ rankStock X Z := by
  classical
  have hc : (twinExceptions Z X.sqrt).card ≤ X.sqrt := by
    refine card_image_le.trans (le_trans (card_le_card (filter_subset ..)) ?_)
    have hs : primeSlice Z X.sqrt ⊆ Icc 1 X.sqrt := by
      intro p hp
      obtain ⟨_,hp,h⟩ := mem_primeSlice.mp hp
      exact mem_Icc.mpr ⟨h.pos,hp⟩
    simpa [Nat.card_Icc] using card_le_card hs
  have h : unmadePairs X Z ⊆ freeOutput X Z ∪ twinExceptions Z X.sqrt :=
    (filter_subset ..).trans (balanced_miss_sub hz hu)
  refine (Nat.cast_le.mpr ((card_le_card h).trans (card_union_le ..))).trans ?_
  rw [Nat.cast_add,rankStock]
  refine add_le_add le_rfl ((Nat.cast_le.mpr hc).trans ?_)
  exact (Real.le_sqrt (by positivity) (by positivity)).mpr
    (by exact_mod_cast Nat.le_sqrt'.mp (le_refl X.sqrt))

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

def sliceProducts (Z Y : ℕ) :=
  ((primeSlice Z Y) ×ˢ (primeSlice Z Y)).image (fun t => t.1*t.2)

lemma sliceProducts_mem {Z Y m : ℕ} :
    m ∈ sliceProducts Z Y ↔ ∃ p ∈ primeSlice Z Y, ∃ r ∈ primeSlice Z Y, p*r=m := by
  rw [sliceProducts,mem_image]
  constructor
  · rintro ⟨⟨p,r⟩,hp,rfl⟩
    exact ⟨p,(mem_product.mp hp).1,r,(mem_product.mp hp).2,rfl⟩
  rintro ⟨p,hp,r,hr,rfl⟩
  exact ⟨(p,r),mem_product.mpr ⟨hp,hr⟩,rfl⟩

lemma sorted_prime_products {p r q s : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hq : q.Prime) (hs : s.Prime) (h1 : p ≤ r) (h2 : q ≤ s) (he : p*r=q*s) :
    p=q ∧ r=s := by
  have h : p=q ∨ p=s := by
    rw [← Nat.prime_dvd_prime_iff_eq hp hq,←Nat.prime_dvd_prime_iff_eq hp hs,←hp.dvd_mul,←he]
    exact dvd_mul_right ..
  rcases h with rfl|rfl
  · exact ⟨rfl,Nat.eq_of_mul_eq_mul_left hp.pos he⟩
  rw [mul_comm q] at he
  have := Nat.eq_of_mul_eq_mul_left hp.pos he
  omega

lemma sliceProducts_count (Z Y : ℕ) :
    (primeSlice Z Y).card^2 ≤ 2*(sliceProducts Z Y).card := by
  let S := primeSlice Z Y
  let T := (S ×ˢ S).filter (fun x => x.1 ≤ x.2)
  have hs : S ×ˢ S ⊆ T ∪ T.image Prod.swap := by
    rintro ⟨p,r⟩ h
    by_cases he : p ≤ r
    · exact mem_union_left _ (mem_filter.mpr ⟨h,he⟩)
    exact mem_union_right _ (mem_image.mpr ⟨(r,p),mem_filter.mpr
      ⟨mem_product.mpr (mem_product.mp h).symm,(le_of_not_ge he)⟩,rfl⟩)
  let f := fun x : ℕ × ℕ => x.1*x.2
  have hi : Set.InjOn f T := by
    rintro ⟨p,r⟩ h ⟨q,s⟩ h' he
    obtain ⟨h,h1⟩ := mem_filter.mp h
    obtain ⟨h',h2⟩ := mem_filter.mp h'
    obtain ⟨hp,hr⟩ := mem_product.mp h
    obtain ⟨hq,hs⟩ := mem_product.mp h'
    obtain ⟨hp,hr⟩ := sorted_prime_products (mem_primeSlice.mp hp).2.2 (mem_primeSlice.mp hr).2.2
      (mem_primeSlice.mp hq).2.2 (mem_primeSlice.mp hs).2.2 h1 h2 he
    exact Prod.ext hp hr
  have h : T.card ≤ (sliceProducts Z Y).card := by
    rw [←card_image_of_injOn hi]
    exact card_le_card (image_subset_image (filter_subset ..))
  have ht := (card_le_card hs).trans (card_union_le ..)
  rw [card_product] at ht
  rw [sq,two_mul]
  exact ht.trans (Nat.add_le_add h (card_image_le.trans h))

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

open scoped Classical in
noncomputable def sliceHits (Z Y : ℕ) :=
  (Icc 1 (2*Y^2)).filter fun k => Cyclic k ∧ gapPrime k ∈ sliceProducts Z Y

lemma sliceProducts_cover {Z : ℕ} (hz : 3 ≤ Z) (Y : ℕ) :
    sliceProducts Z Y ⊆ unmadePairs (Y^2) Z ∪ (sliceHits Z Y).image gapPrime := by
  classical
  intro n hn
  obtain ⟨p,hp,r,hr,he⟩ := sliceProducts_mem.mp hn
  obtain ⟨hzp,hpy,hp'⟩ := mem_primeSlice.mp hp
  obtain ⟨hzr,hry,hr'⟩ := mem_primeSlice.mp hr
  have hl : 2 ≤ n := by rw [←he];nlinarith
  have hu : n ≤ Y^2 := by rw [←he,sq]; exact Nat.mul_le_mul hpy hry
  have ho : Odd n := by
    rw [←he]
    exact (hp'.odd_of_ne_two (by omega)).mul (hr'.odd_of_ne_two (by omega))
  by_cases h : ∃ k, Cyclic k ∧ gapPrime k = n
  · obtain ⟨k,hk,rfl⟩ := h
    obtain ⟨h1,h2⟩ := cyclic_input_le hk ho hl
    exact mem_union_right _ (mem_image.mpr ⟨k,mem_filter.mpr
      ⟨mem_Icc.mpr ⟨h1,h2.trans (Nat.mul_le_mul_left _ hu)⟩,hk,hn⟩,rfl⟩)
  refine mem_union_left _ (mem_filter.mpr ⟨cyclicMiss_mem.mpr ⟨⟨hl,hu⟩,?_,
    fun k hk he => h ⟨k,hk,he⟩⟩,?_⟩)
  · intro s hs hd
    rw [←he,hs.dvd_mul,Nat.prime_dvd_prime_iff_eq hs hp',Nat.prime_dvd_prime_iff_eq hs hr'] at hd
    omega
  intro hc
  have hd := (Nat.prime_dvd_prime_iff_eq hp' hc).mp
    (show p ∣ n by rw [←he];exact dvd_mul_right ..)
  nlinarith

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

open OMA.TotientPrimePairs Nat
open scoped ArithmeticFunction.omega

lemma shifted_roots {p g b c m L : ℕ} (hp : p.Prime) (hg : ¬p ∣ g) (hb : ¬p ∣ b)
    (hL : ¬p ∣ L) (he : g*m = b*c+L) :
    (residues (linearPair g b c m) p).card = 2 := by
  obtain ⟨r,hr,hr'⟩ := linear_root_nat (c := c) hp hg
  obtain ⟨s,hs,hs'⟩ := linear_root_nat (c := m) hp hb
  have hn : r ≠ s := by
    rintro rfl
    have hd := dvd_mul_of_dvd_right ((hr' _ hr).mpr rfl) b
    have hd' := dvd_mul_of_dvd_right ((hs' _ hr).mpr rfl) g
    apply hL
    apply (Nat.dvd_add_iff_right hd).mpr
    rw [show b*(g*r+c) + L = g*(b*r+m) by linear_combination -he]
    exact hd'
  have heq : residues (linearPair g b c m) p = {r,s} := by
    ext t
    simp only [residues, mem_filter, mem_range, linearPair, hp.dvd_mul, mem_insert, mem_singleton]
    by_cases ht : t < p
    · simp [ht,hr' t ht,hs' t ht]
    · simp [ht,show t ≠ r by omega,show t ≠ s by omega]
  simp [heq,hn]

-- The interval sieve and its remainder estimate are adapted from
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c660daf760d1c8aed5f8ff31efbf604df996df5e/proofs/oeis-a301587.R1.H2.lean#L1669-L1767
lemma shifted_sieve {g b c m L E V N : ℕ} (hV : 2 ≤ V)
    (hE : 0 < E) (he2 : 2 ∣ E) (he : g*m = b*c+L)
    (hsep : ∀ p ∈ goodPrimes E V, ¬ p ∣ g ∧ ¬ p ∣ b ∧ ¬ p ∣ L) :
    (((range N).filter (fun n => (modulus E V).Coprime
      (linearPair g b c m n))).card : ℝ) ≤
      2 * N * (ratio E)^2 / (Real.log (V : ℝ))^2 + (V : ℝ)^640 := by
  let F := linearPair g b c m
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
    exact shifted_roots hp h1 h2 h3 he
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
        exact linearPair_periodic g b c m d n (n%d) (by simp [Nat.ModEq])
      have hRcard : R.card = ∏ p ∈ d.primeFactors, K p := by
        rw [residues_card_crt F (linearPair_periodic g b c m) hdsq]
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

open OMA.TotientPrimePairs Nat

noncomputable def offsetRoot (p b m : ℕ) : ℕ :=
  if h : ∃ r : ℕ, r < p ∧ p ∣ b*r+m then h.choose else 0

lemma offsetRoot_spec {p b m : ℕ} (hp : p.Prime) (hb : ¬ p ∣ b) :
    p ∣ b*(offsetRoot p b m)+m ∧ ∀ t, p ∣ b*t+m → t%p = offsetRoot p b m := by
  obtain ⟨r,hr,h⟩ := linear_root_nat (c:=m) hp hb
  have he : ∃ r : ℕ, r < p ∧ p ∣ b*r+m := ⟨r,hr,(h _ hr).mpr rfl⟩
  rw [offsetRoot,dif_pos he,(h _ he.choose_spec.1).mp he.choose_spec.2]
  refine ⟨(h _ hr).mpr rfl,fun t ht => (h _ (Nat.mod_lt _ hp.pos)).mp ?_⟩
  have hh : b*(t%p)+m ≡ b*t+m [MOD p] :=
    ((Nat.mod_modEq t p).mul_left b).add_right m
  exact hh.dvd_iff dvd_rfl |>.mpr ht

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma W_four_top : Tendsto (fun Y : ℕ => W (4*Y)) atTop atTop := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left atTop 1 win_log_top)
  apply tendsto_atTop_mono' _ _ ht
  filter_upwards [eventually_ge_atTop 1] with Y hy
  have hh := (W_large hy).trans (W_mono hy (show Y ≤ 4*Y by omega))
  simp only [Function.comp_apply]
  linarith only [hh]

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma shiftedRoot {B : ℝ} (hb : 0 < B) : ∀ᶠ Y : ℕ in atTop,
    ∃ V : ℕ, 2 ≤ V ∧ V^1001 ≤ Y.sqrt ∧ Real.log Y ≤ 4004*Real.log V ∧
      48*B*Real.log Y ≤ (V:ℝ)^10 := by
  obtain ⟨N,hn⟩ := exists_nat_gt (48*B*4004)
  filter_upwards [eventually_ge_atTop ((N+2)^(1001*2)),eventually_gt_atTop 0] with Y h hx
  obtain ⟨V,hv,hu,hU⟩ := general_root (by decide : 0 < 1001) h
  have hv' : 2 ≤ V := by omega
  have hl := general_root_log hx hv' hU
  norm_num only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] at hl
  have hL : Real.log Y ≤ 4004*Real.log V := by linarith
  refine ⟨V,hv',hu,hL,?_⟩
  have hV : (1:ℝ) ≤ V := by exact_mod_cast (show 1 ≤ V by omega)
  have hn' : 48*B*4004 ≤ V := hn.le.trans (Nat.cast_le.mpr (by omega))
  calc
    _ ≤ 48*B*(4004*V) := by
      have ht := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hV)
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 48*B*4004*V := by ring
    _ ≤ (V:ℝ)^2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hn' (Nat.cast_nonneg _)
    _ ≤ (V:ℝ)^10 := pow_le_pow_right₀ hV (by decide)

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

open OMA.TotientPrimePairs Nat

def exactShift (N V p c g b m L : ℕ) := (range N).filter fun j =>
  Nat.gcd L (g*(p*j+c)) = g ∧ V < g*(p*j+c)+1 ∧ (g*(p*j+c)+1).Prime ∧
    V < (b*(p*j+c)+m)/p ∧ ((b*(p*j+c)+m)/p).Prime ∧ p ∣ b*(p*j+c)+m

lemma exactShift_count {g b m L V N p c : ℕ} (hp : p.Prime) (hpV : V < p)
    (hV : 2 ≤ V) (hg : 0 < g) (hb : 0 < b)
    (hL : 0 < L) (he : g*m = b+L) :
    ((exactShift N V p c g b m L).card : ℝ) ≤
      2 * N * (ratio (2*g*b))^2 / (Real.log (V : ℝ))^2 + (V : ℝ)^640 := by
  obtain ⟨C,D,heq,hsep⟩ := fix_constant (V:=V) hL he
  have hdet : (g*p)*(b*c+C) = (b*p)*(g*c+1)+p*D := by
    linear_combination p * heq
  have hnp (r : ℕ) (hr : r ∈ goodPrimes (2*g*b) V) : ¬r ∣ p := fun hd =>
    ((good_mem hr).2.1.trans_lt hpV).ne
      ((Nat.prime_dvd_prime_iff_eq (good_mem hr).1 hp).mp hd)
  have hh := shifted_sieve (E:=2*g*b) (N:=N) hV (by positivity) (by simp [mul_assoc])
    hdet (fun r hr => by
      obtain ⟨h1,h2,h3⟩ := (hsep r hr).1
      simp only [(good_mem hr).1.dvd_mul,hnp r hr,h1,h2,h3,not_false_eq_true,or_self,and_self])
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) hh
  intro j hj
  obtain ⟨hj,hgcd,hq,hpr,hu,hr',hdp⟩ := mem_filter.mp hj
  refine mem_filter.mpr ⟨hj,Nat.coprime_of_dvd ?_⟩
  intro r hr hd hdiv
  have hm : r ∈ goodPrimes (2*g*b) V := by
    rw [← good_factors]
    exact Nat.mem_primeFactors.mpr ⟨hr,hd,(modulus_sqfree _ _).ne_zero⟩
  have hle := (good_mem hm).2.1
  let t := p*j+c
  have hnq : ¬r ∣ g*t+1 := fun hd => (hle.trans_lt hq).ne ((Nat.prime_dvd_prime_iff_eq hr hpr).mp hd)
  have hnr : ¬r ∣ b*t+m := by
    intro h
    have he' : p*((b*t+m)/p) = b*t+m := Nat.mul_div_cancel' hdp
    rw [←he'] at h
    exact (hle.trans_lt hu).ne ((Nat.prime_dvd_prime_iff_eq hr hr').mp
      ((hr.dvd_mul.mp h).resolve_left (hnp r hm)))
  have he' : linearPair (g*p) (b*p) (g*c+1) (b*c+C) j = (g*t+1)*(b*t+C) := by
    unfold linearPair t;ring
  rw [he'] at hdiv
  have hdc := (hr.dvd_mul.mp hdiv).resolve_left hnq
  obtain ⟨⟨hng,hnb,_⟩,hdc',hcm⟩ := hsep r hm
  by_cases hdL : r ∣ L
  · have hbt := (Nat.dvd_add_iff_left (hdc' hdL)).mpr hdc
    apply hng
    rw [← hgcd]
    exact Nat.dvd_gcd hdL (dvd_mul_of_dvd_right ((hr.dvd_mul.mp hbt).resolve_left hnb) _)
  · exact hnr ((((hcm hdL).add_left (b*t)).dvd_iff (dvd_refl _)).mp hdc)

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma High.fee_sq {R : ℕ} (hr : High R) (hs : High (R^2)) :
    sharpW (R^2) ≤ (2*feeCost) * OMA.A277312.fee (smallMods R) := by
  have h : 2 ≤ R.sqrt := Nat.le_sqrt.mpr hr.hr
  refine (sharpW_upper (by have := hs.hr;omega) hs.hl).trans ?_
  rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat]
  unfold feeCost
  linarith only [mul_le_mul_of_nonneg_left (log_sqrt h) (Real.exp_pos 24).le,
    mul_le_mul_of_nonneg_left (small_lower h) (Real.exp_pos 24).le]

lemma High.trimmed_sq {R L b E : ℕ} (hr : High R) (hS : High (R^2))
    (hl : smallMods R ⊆ L.primeFactors) (hL : L ∣ E) (hb : b ∣ E)
    (he : 0 < E) (hu : ratio E ≤ sharpW (R^2)) :
    OMA.A277312.trimmed b L ≤ 2*feeCost := by
  let A := b.primeFactors.filter (fun p => ¬p ∣ L)
  have hd : Disjoint A (smallMods R) :=
    disjoint_left.mpr fun _ hp h => (mem_filter.mp hp).2 (Nat.dvd_of_mem_primeFactors (hl h))
  have hs : A ∪ smallMods R ⊆ E.primeFactors :=
    union_subset ((filter_subset _ _).trans (Nat.primeFactors_mono hb he.ne'))
      (hl.trans (Nat.primeFactors_mono hL he.ne'))
  apply le_of_mul_le_mul_right _ (fee_pos (small_prime R))
  have hm := fee_mono hs (fun _ h => Nat.prime_of_mem_primeFactors h)
  rw [OMA.A277312.fee,prod_union hd] at hm
  exact hm.trans (hu.trans (hr.fee_sq hS))

lemma Ordinary.trim_sq {R k X Y m g : ℕ} (hr : High R) (hS : High (R^2)) (hX : 2 ≤ X) (hm : 2 < m)
    (hd : g ∈ divs X m) (hgcap : g ≤ capG (R^2)) (ho : Ordinary (R^2) Y k) (hdm : m ∣ k)
    (hsize : X ≤ sizeR (R^2)) (hs : smallMods R ⊆ (carmichael m).primeFactors) :
    trimmed (g*m-carmichael m) (carmichael m) ≤ 2*feeCost := by
  obtain ⟨hgd,hmg⟩ := mem_filter.mp hd
  have hg := Nat.pos_of_mem_divisors hgd
  have hL := lam_pos (show 0 < m by omega)
  have hl := lam_lt (show 1 < m by omega)
  let b := g*m - carmichael m
  have hb : 0 < b := by have := Nat.le_mul_of_pos_left m hg; omega
  have hE : 2*g*b*carmichael m ≤ X^5 := by
    have hg' := (Nat.le_mul_of_pos_left g (show 0 < m by omega)).trans hmg
    have hm' := (Nat.le_mul_of_pos_right m hg).trans hmg
    have hb' : b ≤ X := (Nat.sub_le _ _).trans ((mul_comm g m).le.trans hmg)
    calc
      _ ≤ X*X*X*X := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hX hg') hb') (hl.le.trans hm')
      _ = X^4 := by ring
      _ ≤ X^5 := Nat.pow_le_pow_right (by omega) (by decide)
  have hsg := ho.total_support hdm hm (mem_Icc.mpr ⟨hg,hgcap⟩) (Nat.dvd_of_mem_divisors hgd)
  have hp : 0 < 2*g*b*carmichael m := by positivity
  exact hr.trimmed_sq hS hs (dvd_mul_left ..) (dvd_mul_of_dvd_left (dvd_mul_left ..) _) hp
    (sharp_ratio hp (hE.trans (Nat.pow_le_pow_left hsize _)) hsg hS.hu)

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

open OMA.TotientPrimePairs Nat
lemma lamFee_mass {M : ℕ} (hm : 2 ≤ M) {A : Finset ℕ}
    (ha : A ⊆ Icc 1 M) (hc : ∀ m ∈ A, Cyclic m) :
    ∑ m ∈ A, (m:ℝ)⁻¹ * ratio (carmichael m) ≤ Real.exp 8 * (1+Real.log M) := by
  let f := fun p : ℕ => ((p-1:ℕ):ℝ)⁻¹
  have hf (p : ℕ) : 0 ≤ f p := by unfold f;positivity
  have hpr (p : ℕ) (hp : p.Prime) : 1 + f p = (primeEulerFactor p)⁻¹ := by
    have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hx : (0:ℝ) < p := by linarith
    have hy : (0:ℝ) < p-1 := by linarith
    unfold f primeEulerFactor
    rw [Nat.cast_sub hp.one_lt.le,Nat.cast_one,show (1 - (p:ℝ)⁻¹) = ((p:ℝ)-1)/p by field_simp,
      inv_div]
    field_simp
    ring
  have hs (m : ℕ) (hm : m ≤ M) : m.primeFactors ⊆ Nat.primesLE M := fun p hp =>
    Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primeFactors hp).trans hm,Nat.prime_of_mem_primeFactors hp⟩
  have hu := cyclic_weight (A:=A) (U:=Nat.primesLE M)
    (fun m h => ⟨hc m h,hs m (mem_Icc.mp (ha h)).2⟩) f hf
  refine le_trans ?_ (hu.trans ?_)
  · apply sum_le_sum
    intro m h
    obtain ⟨h1,h2⟩ := mem_Icc.mp (ha h)
    rw [inter_eq_left.mpr (hs _ ((lam_le_self h1).trans h2))]
    refine mul_le_mul ?_ ?_ (ratio_pos _).le (prod_nonneg fun p _ => hf _)
    · have he : (m:ℝ)⁻¹ = ∏ p ∈ m.primeFactors, (p:ℝ)⁻¹ := by
        rw [prod_inv_distrib,←Nat.cast_prod,prod_primeFactors_of_squarefree (hc m h).sq]
      rw [he]
      apply prod_le_prod (fun _ _ => by positivity)
      intro p hp
      have hpp := (Nat.prime_of_mem_primeFactors hp).two_le
      exact inv_anti₀ (by exact_mod_cast (show 0 < p-1 by omega) : (0:ℝ) < ↑(p-1:ℕ))
        (by exact_mod_cast Nat.sub_le p 1)
    exact le_of_eq (prod_congr rfl fun p hp => (hpr p (Nat.prime_of_mem_primeFactors hp)).symm)
  · have hh (p : ℕ) (hp : p ∈ Nat.primesLE M) := (Nat.mem_primesLE.mp hp).2
    refine le_trans (le_of_eq (show _ = fee (Nat.primesLE M) from
      prod_congr rfl fun p hp => hpr p (hh p hp))) ((fee_upper hh).trans ?_)
    have hl := log_nat_nonneg M
    rw [← Real.exp_log (show 0 < 1+Real.log M by positivity),← Real.exp_add]
    exact Real.exp_le_exp.mpr (by unfold mass;linarith only [prime_mass_upper hm])
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

noncomputable def shiftCost := (2*feeCost)^2 * Real.exp 8

lemma evenCap_cost {R X m : ℕ} (hm : 2 < m) :
    ∑ g ∈ evenCap X R m, ratio g ^ 2 * (g:ℝ)⁻¹ ≤ ratio (carmichael m) * Real.exp 8 := by
  refine le_trans ?_ (avg_ratio_uniform (lam_pos (by omega : 0 < m)))
  exact sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans
    ((filter_subset _ _).trans (filter_subset _ _))) fun _ _ _ => by positivity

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

noncomputable def sliceScale (Y : ℕ) := scale (2*Y^2)

lemma sliceScale_top : Tendsto sliceScale atTop atTop :=
  scale_top.comp (tendsto_atTop_mono (f:=fun n : ℕ => n) (g:=fun n : ℕ => 2*n^2)
    (fun n => by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) n]) tendsto_id)

lemma sliceScale_sq_top : Tendsto (fun Y => (sliceScale Y)^2) atTop atTop :=
  tendsto_atTop_mono (fun _ => Nat.le_self_pow (by decide : 2 ≠ 0) _) sliceScale_top

lemma sliceScale_le {Y : ℕ} (hy : 1 ≤ Y) :
    4*Y ≤ sizeR (sliceScale Y) ∧ 2*Y^2 ≤ sizeR (sliceScale Y) := by
  have h : 2*(2*Y^2) ≤ sizeR (sliceScale Y) := scale_le (2*Y^2)
  constructor <;> nlinarith

lemma sliceScale_log {Y : ℕ} (hy : 4 ≤ Y) (hr : 1 ≤ sliceScale Y) :
    Real.log (sizeR (sliceScale Y)) ≤ 96*Real.log Y := by
  have hh := scale_lt (p:=2*Y^2) (R:=sliceScale Y) rfl hr
  have hl := Real.log_le_log (by have := block_lower hr;have := level_ge (sliceScale Y); exact_mod_cast (by omega : 0 < sizeR (sliceScale Y - 1)))
    (Nat.cast_le.mpr hh.le : (sizeR (sliceScale Y-1):ℝ) ≤ (↑(2*(2*Y^2):ℕ):ℝ))
  rw [show 2*(2*Y^2) = 4*Y^2 by ring,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,
    Real.log_mul (by norm_num) (by positivity),Real.log_pow,Nat.cast_ofNat] at hl
  have h4 := Real.log_le_log (by norm_num : (0:ℝ)<4)
    (by exact_mod_cast hy : (4:ℝ) ≤ Y)
  linarith only [adjacent_log hr,hl,h4]

lemma sliceScale_pow {Y : ℕ} (hy : 1 ≤ Y) (hr : High (sliceScale Y)) :
    (Real.log Y)^2 ≤ Real.log (sizeR ((sliceScale Y)^2)) := by
  have hl := Real.log_le_log (Nat.cast_pos.mpr hy : (0:ℝ)<Y)
    (Nat.cast_le.mpr ((show Y ≤ 4*Y by omega).trans (sliceScale_le hy).1))
  refine (pow_le_pow_left₀ (log_nat_nonneg Y) (hl.trans hr.hu) 2).trans
    (le_trans ?_ (log_size_low _))
  rw [←pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (by have := hr.hr;nlinarith)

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

lemma fragile_small :
    ∀ᶠ Y : ℕ in atTop, ∀ M ≤ sizeR (sliceScale Y),
      mass (fragileCof (sliceScale Y) M) * W (4*Y)^4 ≤ Real.log Y := by
  let C : ℝ := 14 * Real.exp 14
  filter_upwards [eventually_ge_atTop 4,sliceScale_top.eventually fragile_mass,
    sliceScale_top.eventually W_linear,sliceScale_top.eventually (eventually_ge_atTop 1),
    (tendsto_natCast_atTop_atTop (R:=ℝ) |>.comp sliceScale_top).eventually
      (eventually_ge_atTop (96*Real.exp 5*C^4))] with Y hy hm hw hr hc M hM
  let R := sliceScale Y
  have h1 : W (4*Y) ≤ C*R := (W_mono (by omega) (sliceScale_le (by omega : 1 ≤ Y)).1).trans hw
  change 96*Real.exp 5*C^4 ≤ (R:ℝ) at hc
  have h2 : 96*Real.exp 5*C^4 ≤ (R:ℝ)^6 := by
    exact le_trans hc (le_self_pow₀ (by exact_mod_cast hr) (by decide))
  have hR : 0 < (R:ℝ) := by exact_mod_cast hr
  have h3 := hm M hM
  refine (mul_le_mul h3 (pow_le_pow_left₀ (W_pos (by omega : 1 ≤ 4*Y)).le h1 4)
    (by positivity) ((mass_nonneg _).trans h3)).trans ?_
  have hl := sliceScale_log hy hr
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl
    (show 0 ≤ Real.exp 5 / (R:ℝ)^10 by positivity)) (show 0 ≤ (C * (R:ℝ))^4 by positivity)).trans ?_
  field_simp
  linarith only [mul_le_mul_of_nonneg_right h2 (log_nat_nonneg Y)]

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

def narrowIndices (Z Y N V p c g b m L : ℕ) :=
  (exactShift N V p c g b m L).filter fun j =>
    (b*(p*j+c)+m)/p ∈ Ioc Z Y

lemma narrowIndices_step {Z Y N V p c g b m L j i : ℕ} (hp : 0 < p)
    (hm : 0 < m) (hg : 0 < g) (hb : m*g ≤ 2*b)
    (hj : j ∈ narrowIndices Z Y N V p c g b m L)
    (hi : j+i ∈ narrowIndices Z Y N V p c g b m L) :
    i ∈ exactShift (2*(Y-Z)/(m*g)+1) V p (p*j+c) g b m L := by
  obtain ⟨hj,hj'⟩ := mem_filter.mp hj
  obtain ⟨hi,hi'⟩ := mem_filter.mp hi
  obtain ⟨_,hh⟩ := mem_filter.mp hi
  have hZ := (mem_Ioc.mp hj').1
  have hY := (mem_Ioc.mp hi').2
  have he : (b*(p*(j+i)+c)+m)/p = (b*(p*j+c)+m)/p + b*i := by
    rw [show b*(p*(j+i)+c)+m = (b*(p*j+c)+m)+p*(b*i) by ring,Nat.add_mul_div_left _ _ hp]
  refine mem_filter.mpr ⟨mem_range.mpr ?_,?_⟩
  · rw [Nat.lt_succ_iff,Nat.le_div_iff_mul_le (by positivity)]
    have h : b*i ≤ Y-Z := by omega
    linarith only [Nat.mul_le_mul_left i hb,Nat.mul_le_mul_left 2 h]
  rw [show p*i+(p*j+c)=p*(j+i)+c by ring]
  exact hh

lemma narrowIndices_count {Z Y N V p c g b m L : ℕ} (hp : Nat.Prime p) (hpV : V < p)
    (hV : 2 ≤ V) (hg : 0 < g) (hb : 0 < b) (hm : 0 < m) (hmb : m*g ≤ 2*b)
    (hL : 0 < L) (he : g*m = b+L) :
    ((narrowIndices Z Y N V p c g b m L).card : ℝ) ≤
      2 * (↑(2*(Y-Z)/(m*g)+1:ℕ):ℝ) * (ratio (2*g*b))^2 /
        (Real.log (V : ℝ))^2 + (V : ℝ)^640 := by
  let S := narrowIndices Z Y N V p c g b m L
  by_cases hs : S.Nonempty
  · let j := S.min' hs
    have hj := min'_mem S hs
    refine le_trans (Nat.cast_le.mpr ?_) (exactShift_count (c:=p*j+c) hp hpV hV hg hb hL he)
    apply card_le_card_of_injOn (fun n : ℕ => n-j)
    · intro n hn
      have hn' : j ≤ n := min'_le S n hn
      exact narrowIndices_step hp.pos hm hg hmb hj (by rwa [Nat.add_sub_of_le hn'])
    intro n hn k hk h
    have h1 : j ≤ n := min'_le S n hn
    have h2 : j ≤ k := min'_le S k hk
    dsimp at h
    omega
  change (S.card:ℝ) ≤ _
  rw [not_nonempty_iff_eq_empty.mp hs,card_empty,Nat.cast_zero]
  positivity
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

noncomputable def narrowRow (Z T N p V m g : ℕ) : Finset ℕ :=
  let L := carmichael m
  let b := g*m-L
  let c := offsetRoot p b m
  (narrowIndices Z T N V p c g b m L).image fun j => m*(g*p*j+(g*c+1))

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

open OMA.TotientPrimePairs Nat

lemma narrowRow_mem {p X V m g q r t : ℕ} (hp : p.Prime) (hp' : m^2 < p)
    (hg : g ∈ divs X m) (hm : 2 < m)
    (hq : q.Prime) (hqV : V < q) (hr : r.Prime) (hrV : V < r)
    (hgc : Nat.gcd (carmichael m) (q-1) = g) (he : g*t+1=q) (h : (g*m-carmichael m)*t+m=p*r) {Z T : ℕ} (hrT : r ∈ Ioc Z T) (hk : m*q ≤ X*p) :
    m*q ∈ narrowRow Z T (X/(m*g)+1) p V m g := by
  let b := g*m-carmichael m
  let c := offsetRoot p b m
  let j := t/p
  have hgd := (mem_filter.mp hg).1
  have hg' := Nat.pos_of_mem_divisors hgd
  have hL := lam_pos (by omega : 0 < m)
  have hLm := lam_lt (by omega : 1 < m)
  have hgm : g ≤ m := (Nat.le_of_dvd hL (Nat.dvd_of_mem_divisors hgd)).trans hLm.le
  have hb : 0 < b := by unfold b;have := Nat.le_mul_of_pos_left m hg';omega
  have hbp : b < p := (Nat.sub_le ..).trans_lt ((Nat.mul_le_mul_right m hgm).trans_lt
    (by rwa [←sq]))
  have hc := offsetRoot_spec (m:=m) hp (fun h => hbp.not_ge (Nat.le_of_dvd hb h))
  have ht : c+p*j=t := by
    have hh := hc.2 t (show p ∣ b*t+m from h.symm ▸ dvd_mul_right p r)
    unfold c j
    rw [←hh,Nat.mod_add_div]
  have hq' : g*p*j+(g*c+1)=q := by rw [←he,←ht];ring
  have hr' : b*j+(b*c+m)/p=r := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    rw [mul_add,Nat.mul_div_cancel' hc.1,←h,←ht]
    unfold b;ring
  have hj : j < X/(m*g)+1 := by
    rw [Nat.lt_succ_iff,Nat.le_div_iff_mul_le (Nat.mul_pos (by omega) hg')]
    apply Nat.le_of_mul_le_mul_right _ hp.pos
    refine le_trans ?_ hk
    rw [←hq']
    nlinarith only [Nat.zero_le (m*(g*c+1))]
  have ht' : p*j+c=t := by rw [add_comm];exact ht
  refine mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hj,?_⟩,?_⟩,congrArg (m*·) hq'⟩
  swap
  · change (b*(p*j+c)+m)/p ∈ Ioc Z T
    change b*t+m=p*r at h
    rwa [ht',h,Nat.mul_div_cancel_left r hp.pos]
  change Nat.gcd (carmichael m) (g*(p*j+c)) = g ∧ V < g*(p*j+c)+1 ∧
    (g*(p*j+c)+1).Prime ∧ V < (b*(p*j+c)+m)/p ∧
    ((b*(p*j+c)+m)/p).Prime ∧ p ∣ b*(p*j+c)+m
  have h1 : g*t=q-1 := by omega
  change b*t+m=p*r at h
  rw [ht',h,Nat.mul_div_cancel_left r hp.pos,he]
  exact ⟨by rw [h1,hgc],hqV,hq,hrV,hr,dvd_mul_right ..⟩

lemma narrowRow_of_hit {p X V m q r : ℕ} (hp : p.Prime) (hp' : m^2 < p)
    (hm : 2 < m) (hm2 : m^2 ≤ X)
    (hq : q.Prime) (hqV : V < q) (hr : r.Prime) (hrV : V < r)
    (hs : Squarefree (m*q)) (h : gapPrime (m*q) = p*r) {Z T : ℕ} (hrT : r ∈ Ioc Z T) (hk : m*q ≤ X*p) :
    ∃ g ∈ divs X m, g = Nat.gcd (carmichael m) (q-1) ∧ m*q ∈ narrowRow Z T (X/(m*g)+1) p V m g := by
  let L := carmichael m
  let g := Nat.gcd L (q-1)
  have hL : 0 < L := lam_pos (by omega)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hL
  have hl : L < m := lam_lt (by omega)
  have hgm : m*g ≤ X := by
    exact (Nat.mul_le_mul_left m ((Nat.gcd_le_left _ hL).trans hl.le)).trans (by rwa [←sq])
  have hgd : g ∈ divs X m := mem_filter.mpr
    ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left ..,hL.ne'⟩,hgm⟩
  obtain ⟨t,ht⟩ : g ∣ q-1 := Nat.gcd_dvd_right ..
  have ht' : g*t+1=q := by have := hq.two_le;omega
  have hlt : carmichael (m*q) = L*t := by
    rw [carmichael_mul (Nat.coprime_of_squarefree_mul hs),lam_prime_all hq]
    apply Nat.eq_of_mul_eq_mul_left hg
    calc
      g * Nat.lcm (carmichael m) (q-1) = L * (q-1) := Nat.gcd_mul_lcm ..
      _ = g * (L*t) := by rw [ht]; ring
  refine ⟨g,hgd,rfl,narrowRow_mem hp hp' hgd hm hq hqV hr hrV rfl ht' ?_ hrT hk⟩
  let b := g*m - L
  have hb : b + L = g*m := Nat.sub_add_cancel (hl.le.trans (Nat.le_mul_of_pos_left _ hg))
  have hh : m*q = b*t+m + L*t := by
    rw [← ht']
    rw [mul_add,mul_one, ← mul_assoc, mul_comm m g, ← hb]; ring
  rw [gapPrime,hlt,hh,Nat.add_sub_cancel] at h
  exact h

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma largeDivisors_mass {D L : ℕ} (hd : 0 < D) (hl : 0 < L)
    {A : Finset ℕ} (ha : A ⊆ L.divisors) (hh : ∀ g ∈ A, D < g) :
    (∑ g ∈ A, (g:ℝ)⁻¹) * Real.log D ≤ ratio L * ∑ r ∈ L.primeFactors, logShare r := by
  let S := smoothPart D L.primeFactors
  have hdis : Disjoint A S := disjoint_left.mpr fun g h h' =>
    (hh g h).not_ge (smoothPart_spec.mp h').1.2
  have hs : A ∪ S ⊆ smoothPart (D+L) L.primeFactors := by
    intro g hg
    apply smoothPart_spec.mpr
    rcases mem_union.mp hg with h|h
    · have hg' := Nat.dvd_of_mem_divisors (ha h)
      exact ⟨⟨Nat.pos_of_mem_divisors (ha h),(Nat.le_of_dvd hl hg').trans (by omega)⟩,
        Nat.primeFactors_mono hg' hl.ne'⟩
    obtain ⟨⟨h1,h2⟩,h3⟩ := smoothPart_spec.mp h
    exact ⟨⟨h1,by omega⟩,h3⟩
  have h1 : (∑ g ∈ A, (g:ℝ)⁻¹) + smoothMass D L.primeFactors ≤ ratio L := by
    unfold smoothMass
    rw [←sum_union hdis]
    exact (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans
      (smooth_bounds (by omega : 0 < D+L) _ (fun _ => Nat.prime_of_mem_primeFactors)).1
  linarith only [mul_le_mul_of_nonneg_right h1 (log_nat_nonneg D),smooth_approx (n:=L) hd]

lemma largeDivisors_cap {R L : ℕ} (hr : High R) (hl : 0 < L) (hu : L ≤ sizeR R)
    {A : Finset ℕ} (ha : A ⊆ L.divisors) (hh : ∀ g ∈ A, capG (R^2) < g) :
    (∑ g ∈ A, (g:ℝ)⁻¹) * (R:ℝ)^3 ≤ ratio L := by
  have hR : 1 ≤ R := le_trans (by decide) hr.hr
  have h1 := (largeDivisors_mass (by unfold capG;positivity) hl ha hh).trans
    (mul_le_mul_of_nonneg_left (cost_le_scale hR hl hu hr.hu) (ratio_pos _).le)
  unfold capG at h1
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at h1
  push_cast at h1
  have h2 : 0 ≤ ∑ g ∈ A, (g:ℝ)⁻¹ := sum_nonneg fun _ _ => by positivity
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 20*(R:ℝ))
  linarith only [h1,mul_le_mul_of_nonneg_left (show (1:ℝ)/2 ≤ Real.log 2 by
    linarith [Real.log_two_gt_d9]) (show 0 ≤ (∑ g ∈ A, (g:ℝ)⁻¹)*(R:ℝ)^4 by positivity),
    mul_nonneg h2 (show 0 ≤ (R:ℝ)^4 by positivity)]
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma mults_sub5 {X Y : ℕ} (h : X ≤ Y) (d : ℕ) : mults X d ⊆ mults Y d :=
  image_subset_image (filter_subset_filter _ (range_mono h))

lemma overlap_sub5 {X Y : ℕ} (h : X ≤ Y) (H : ℕ) : overlap X H ⊆ overlap Y H := by
  intro k hk
  obtain ⟨d,hd,hk⟩ := mem_biUnion.mp hk
  obtain ⟨u,hu,hk⟩ := mem_biUnion.mp hk
  obtain ⟨v,hv,hk⟩ := mem_biUnion.mp hk
  exact mem_biUnion.mpr ⟨d,Icc_subset_Icc_right h hd,mem_biUnion.mpr
    ⟨u,Icc_subset_Icc_right h hu,mem_biUnion.mpr
      ⟨v,Icc_subset_Icc_right h hv,mults_sub5 h _ hk⟩⟩⟩

lemma rareCase_sub {X Y : ℕ} (h : X ≤ Y) (R : ℕ) (A B C : ℕ → ℕ → ℕ → ℕ) :
    rareCase R X A B C ⊆ rareCase R Y A B C := by
  intro k hk
  obtain ⟨g,hg,hk⟩ := mem_biUnion.mp hk
  obtain ⟨t,ht,hk⟩ := mem_biUnion.mp hk
  obtain ⟨u,hu,hk⟩ := mem_biUnion.mp hk
  obtain ⟨v,hv,hk⟩ := mem_biUnion.mp hk
  obtain ⟨h1,h2⟩ := mem_filter.mp hv
  exact mem_biUnion.mpr ⟨g,hg,mem_biUnion.mpr ⟨t,ht,mem_biUnion.mpr
    ⟨u,Icc_subset_Icc_right h hu,mem_biUnion.mpr
      ⟨v,mem_filter.mpr ⟨Icc_subset_Icc_right h h1,
        h2.trans (card_le_card (filter_subset_filter _ (Icc_subset_Icc_right h)))⟩,
        mults_sub5 h _ hk⟩⟩⟩⟩

lemma powerErrors_sub {X Y : ℕ} (h : X ≤ Y) (R : ℕ) : powerErrors R X ⊆ powerErrors R Y :=
  union_subset_union (union_subset_union (overlap_sub5 h _)
    (filter_subset_filter _ (Icc_subset_Icc_right h)))
    (union_subset_union (rareCase_sub h _ _ _ _) (rareCase_sub h _ _ _ _))
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma mass_by_counts {M : ℕ} (hm : 1 ≤ M) (P : ℕ → Prop) [DecidablePred P]
    {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ x : ℕ, 1 ≤ x → x ≤ M → (((Icc 1 x).filter P).card:ℝ) ≤ C*x) :
    mass ((Icc 1 M).filter P) ≤ C*(1+Real.log M) := by
  let f (n : ℕ) := if P n then 1/(n:ℝ) else 0
  have hr (x : ℕ) : rawSum f x = (((Icc 1 x).filter P).card:ℝ) := by
    unfold rawSum f
    simp only [ite_mul, zero_mul, ←sum_filter]
    have he : ∀ n ∈ (Icc 1 x).filter P, (1:ℝ)/n*n = 1 := by
      intro n hn
      have hn0 : 0 < n := (mem_Icc.mp (mem_filter.mp hn).1).1
      field_simp
    rw [sum_congr rfl he,sum_const,nsmul_eq_mul,mul_one]
  have hu (x : ℕ) (hx : 1 ≤ x) (hxm : x ≤ M) :
      partialRem f x ≤ C*(mass (Icc 1 x)-1) := by
    induction x,hx using Nat.le_induction with
    | base => simp [partialRem,recSum,rawSum,mass]
    | succ x hx ih =>
      have h1 : rawSum f x / (x*↑(x+1:ℕ)) ≤ C*(1/↑(x+1:ℕ)) := by
        rw [hr]
        exact (div_le_div_of_nonneg_right (h x hx (by omega)) (by positivity)).trans_eq
          (by field_simp)
      have ht := ih (by omega)
      rw [partial_step f hx,mass,sum_Icc_succ_top (by omega)]
      unfold mass at ht
      linarith only [h1,ht]
  have hh := hu M hm le_rfl
  rw [partialRem,hr] at hh
  have he : recSum f M = mass ((Icc 1 M).filter P) := by rw [mass,sum_filter];rfl
  rw [he] at hh
  have h1 := (div_le_iff₀ (by positivity : (0:ℝ) < M)).mpr (h _ hm le_rfl)
  linarith only [h1,hh,mul_le_mul_of_nonneg_left (mass_sides hm).2 hc]
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

def defectiveCof (S M : ℕ) := (Icc 1 M).filter fun m => 3 ≤ m ∧ m ∈ powerErrors S m

lemma defectiveCof_mass :
    ∀ᶠ S : ℕ in atTop, ∀ M : ℕ, 1 ≤ M → M ≤ sizeR S →
      mass (defectiveCof S M) ≤ (6 + Real.exp 4 ^ 2 * 4) / Real.log (sizeR S)^2 * (1+Real.log M) := by
  filter_upwards [power_errors] with S h M hm hu
  refine mass_by_counts hm _ (by positivity) ?_
  intro x hx hxm
  by_cases hx' : 2 ≤ x
  · have hs : defectiveCof S x ⊆ powerErrors S x := by
      intro m h
      obtain ⟨hi,_,h⟩ := mem_filter.mp h
      exact powerErrors_sub (mem_Icc.mp hi).2 S h
    exact (Nat.cast_le.mpr (card_le_card hs)).trans ((h x hx' (hxm.trans hu)).trans_eq (by ring))
  rw [show x = 1 by omega]
  simp only [Icc_self,filter_singleton,show ¬ 3 ≤ (1:ℕ) by decide,false_and,
    if_false,card_empty,Nat.cast_zero,Nat.cast_one,mul_one]
  positivity

lemma defectiveCof_small :
    ∀ᶠ Y : ℕ in atTop, ∀ M : ℕ, 1 ≤ M → M ≤ Y →
      mass (defectiveCof ((sliceScale Y)^2) M) * W (4*Y)^4 ≤ Real.log Y := by
  let C := (6 + Real.exp 4 ^ 2 * 4)
  have hc : 0 < C := by unfold C; positivity
  have ht : Tendsto (fun Y : ℕ => 4*Y) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ 4*n;omega) tendsto_id
  filter_upwards [eventually_ge_atTop 4,sliceScale_sq_top.eventually defectiveCof_mass,
    sliceScale_top.eventually high_top,ht.eventually (W_eventual 4 (show 0 < 4*C by positivity)),
    win_log_top.eventually (eventually_ge_atTop 1)] with Y hy h hr hw hl M hm hM
  have hsize := ((show M ≤ 4*Y by omega).trans (sliceScale_le (by omega : 1 ≤ Y)).1).trans
    (size_mono (Nat.le_self_pow (by decide : 2 ≠ 0) _))
  have h1 := sliceScale_pow (by omega : 1 ≤ Y) hr
  have h2 : Real.log (4*Y:ℕ) ≤ 2*Real.log Y := by
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) (by positivity)]
    linarith only [Real.log_le_log (by norm_num : (0:ℝ)<4) (by exact_mod_cast hy : (4:ℝ) ≤ Y)]
  have h3 : 1+Real.log M ≤ 2*Real.log Y := by
    linarith only [hl,Real.log_le_log (Nat.cast_pos.mpr hm : (0:ℝ) < M) (Nat.cast_le.mpr hM)]
  have h4 : Real.log Y ≤ Real.log (sizeR ((sliceScale Y)^2)) := le_trans (by nlinarith) h1
  have hp := show 0 < Real.log Y by linarith
  have h5 : 2*C*W (4*Y)^4 ≤ Real.log (sizeR ((sliceScale Y)^2))^2 := by
    change 4*C*W (4*Y)^4 ≤ Real.log (4*Y:ℕ) at hw
    linarith only [hw,h2,h4,(le_self_pow₀ (hl.trans h4) (by decide : 2 ≠ 0))]
  refine (mul_le_mul_of_nonneg_right (h M hm hsize) (show 0 ≤ W (4*Y)^4 by positivity)).trans ?_
  change C / _ * _ * _ ≤ _
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (pow_pos (hp.trans_le h4) 2)]
  linarith only [mul_le_mul_of_nonneg_left h3 (show 0 ≤ C*W (4*Y)^4 by positivity),
    mul_le_mul_of_nonneg_left h5 hp.le]
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

def evenDivs (X m : ℕ) := (divs X m).filter (2 ∣ ·)

set_option maxHeartbeats 800000 in
lemma narrowRow_basic {p V : ℕ} (hp : Nat.Prime p) (hpV : V < p) {X m g Z T N : ℕ} (heq : X = 2*(T-Z)) (hX : 2 ≤ X) (hV : 2 ≤ V) (hm : 2 < m)
    (hd : g ∈ evenDivs X m) :
    ((narrowRow Z T N p V m g).card:ℝ) ≤
      (4 * X * (ratio (2*g*(g*m-carmichael m))) ^ 2 / (Real.log V)^2) * (m:ℝ)⁻¹ *
        (g:ℝ)⁻¹ + (V:ℝ)^640 := by
  obtain ⟨hd,h2⟩ := mem_filter.mp hd
  obtain ⟨hgd,hmg⟩ := mem_filter.mp hd
  have hg := Nat.pos_of_mem_divisors hgd
  have hL := lam_pos (show 0 < m by omega)
  have hl := lam_lt (show 1 < m by omega)
  let b := g*m - carmichael m
  have hgm : g*m = b + carmichael m := (Nat.sub_add_cancel
    (hl.le.trans (Nat.le_mul_of_pos_left m hg))).symm
  have hb : 0 < b := by have := Nat.le_mul_of_pos_left m hg; omega
  have hN : ((X/(m*g)+1:ℕ):ℝ) * (m*g:ℝ) ≤ 2 * (X:ℝ) := by
    have hh : (X/(m*g)+1)*(m*g) ≤ 2*X := by
      rw [add_mul,one_mul]; have := Nat.div_mul_le_self X (m*g); omega
    exact_mod_cast hh
  have hm0 : 0 < m := by omega
  have hge : 2 ≤ g := Nat.le_of_dvd hg h2
  have hmb : m*g ≤ 2*b := by
    linarith only [Nat.mul_le_mul_right m hge,hgm,hl]
  unfold narrowRow
  refine le_trans (Nat.cast_le.mpr card_image_le)
    ((show _ ≤ 2 * (↑(X/(m*g)+1:ℕ):ℝ) * (ratio (2*g*b))^2 / (Real.log V)^2 +
        (V:ℝ)^640 by
        rw [heq]
        exact narrowIndices_count hp hpV hV hg hb hm0 hmb hL hgm).trans (add_le_add_left ?_ _))
  have hv0 := Real.log_pos (by exact_mod_cast hV : (1:ℝ) < V)
  have hh := mul_le_mul_of_nonneg_right hN (sq_nonneg (ratio (2*g*b)))
  unfold b at hh ⊢
  field_simp
  nlinarith only [hh]
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

noncomputable def rowCharge (m g : ℕ) :=
  (ratio (2*g*(g*m-carmichael m)))^2 * (g:ℝ)⁻¹

lemma rowCharge_rough {X m : ℕ} (hX : 2 ≤ X) (hm : 2 < m)
    {A : Finset ℕ} (ha : A ⊆ divs X m) :
    (∑ g ∈ A, rowCharge m g) ≤ W X ^ 2 * ∑ g ∈ A, (g:ℝ)⁻¹ := by
  rw [mul_sum]
  apply sum_le_sum
  intro g hg
  obtain ⟨hgd,hmg⟩ := mem_filter.mp (ha hg)
  have hg0 := Nat.pos_of_mem_divisors hgd
  have hl := lam_lt (show 1 < m by omega)
  have hb : 0 < g*m-carmichael m := by have := Nat.le_mul_of_pos_left m hg0; omega
  have he : 2*g*(g*m-carmichael m) ≤ X^5 := by
    have hg' := (Nat.le_mul_of_pos_left g (show 0 < m by omega)).trans hmg
    have hb' : g*m-carmichael m ≤ X := (Nat.sub_le _ _).trans ((mul_comm g m).le.trans hmg)
    exact (Nat.mul_le_mul (Nat.mul_le_mul hX hg') hb').trans
      ((show X*X*X = X^3 by ring).le.trans (Nat.pow_le_pow_right (by omega) (by decide)))
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (ratio_pos _).le
    (ratio_bound (by omega) (by positivity) he) 2) (by positivity)

lemma rowCharge_crude {X m : ℕ} (hX : 2 ≤ X) (hm : 2 < m) (h : m ≤ X) :
    (∑ g ∈ evenDivs X m, rowCharge m g) ≤ W X ^ 3 := by
  have ha : evenDivs X m ⊆ divs X m := filter_subset .. 
  refine (rowCharge_rough hX hm ha).trans ?_
  rw [pow_succ (W X) 2]
  exact mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg ha
    (fun _ _ _ => by positivity)).trans (divs_count hX hm h)) (sq_nonneg _)

lemma rowCharge_fine {R X m : ℕ} (hr : High R) (hs : High (R^2)) (hX : 2 ≤ X)
    (hm : 2 < m) (hsize : X ≤ sizeR (R^2)) (ho : Ordinary (R^2) m m) (hf : FullMod R m) :
    (∑ g ∈ evenCap X (R^2) m, rowCharge m g) ≤ shiftCost * ratio (carmichael m) := by
  have h1 : ∀ g ∈ evenCap X (R^2) m, rowCharge m g ≤
      (2*feeCost)^2 * (ratio g ^ 2 * (g:ℝ)⁻¹) := by
    intro g hg
    obtain ⟨hd,h2⟩ := mem_filter.mp hg
    obtain ⟨hd,hgcap⟩ := mem_filter.mp hd
    have ht := ho.trim_sq hr hs hX hm hd hgcap (dvd_refl _) hsize hf.support
    obtain ⟨hgd,hmg⟩ := mem_filter.mp hd
    have hg0 := Nat.pos_of_mem_divisors hgd
    have hl := lam_lt (show 1 < m by omega)
    let b := g*m - carmichael m
    have hgm : g*m = b + carmichael m := (Nat.sub_add_cancel
      (hl.le.trans (Nat.le_mul_of_pos_left m hg0))).symm
    have hb : 0 < b := by have := Nat.le_mul_of_pos_left m hg0; omega
    have he : ratio (2*g*b) ≤ ratio g * (2*feeCost) := by
      rw [ratio_split hg0 hb h2 (Nat.dvd_of_mem_divisors hgd) hgm hf.cyc.cop]
      exact mul_le_mul_of_nonneg_left ht (ratio_pos _).le
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (ratio_pos _).le he 2)
      (show 0 ≤ (g:ℝ)⁻¹ by positivity)).trans_eq (by ring)
  refine (sum_le_sum h1).trans ?_
  rw [←mul_sum]
  exact (mul_le_mul_of_nonneg_left (evenCap_cost hm) (sq_nonneg _)).trans_eq
    (by unfold shiftCost;ring)
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma W_cap_sq :
    ∀ᶠ R : ℕ in atTop, ∀ X : ℕ, 1 ≤ X → X ≤ sizeR R → W X ^ 2 ≤ (R:ℝ)^3 := by
  filter_upwards [W_linear, (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop ((14*Real.exp 14)^2))] with R hw hr X hx hu
  exact (pow_le_pow_left₀ (W_pos hx).le ((W_mono hx hu).trans hw) 2).trans
    (by rw [mul_pow];linarith only [mul_le_mul_of_nonneg_right hr (sq_nonneg (R:ℝ))])

lemma rowCharge_cap {R X m : ℕ} (hr : High R) (hs : High (R^2)) (hX : 2 ≤ X)
    (hm : 2 < m) (h : m ≤ X) (hsize : X ≤ sizeR R) (hw : W X ^ 2 ≤ (R:ℝ)^3)
    (ho : Ordinary (R^2) m m) (hf : FullMod R m) :
    (∑ g ∈ evenDivs X m, rowCharge m g) ≤ (shiftCost+1) * ratio (carmichael m) := by
  let A := (evenDivs X m).filter fun g => ¬g ≤ capG (R^2)
  have ha : A ⊆ divs X m := (filter_subset _ _).trans (filter_subset _ _)
  have hh := largeDivisors_cap hr (lam_pos (show 0 < m by omega))
    ((lam_le_self (by omega)).trans (h.trans hsize)) (ha.trans (filter_subset _ _))
    (fun g hg => lt_of_not_ge (mem_filter.mp hg).2)
  have ht : (∑ g ∈ A, rowCharge m g) ≤ ratio (carmichael m) := by
    refine (rowCharge_rough hX hm ha).trans ?_
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hw (sum_nonneg fun _ _ => by positivity)).trans hh
  have hc : ((evenDivs X m).filter fun g => g ≤ capG (R^2)) = evenCap X (R^2) m := by
    ext; simp only [evenDivs,evenCap,capped,mem_filter]; tauto
  rw [←sum_filter_add_sum_filter_not (evenDivs X m) (fun g => g ≤ capG (R^2)),hc,
    add_mul,one_mul]
  exact add_le_add (rowCharge_fine hr hs hX hm
    (hsize.trans (size_mono (Nat.le_self_pow (by decide : 2 ≠ 0) _))) ho hf) ht

noncomputable def flawed (R M : ℕ) := defectiveCof (R^2) M ∪ fragileCof R M

lemma flawed_regular {R M m : ℕ} (hr : 1 ≤ R) (hm : m ∈ Icc 3 M)
    (hc : Cyclic m) (h : m ∉ flawed R M) : Ordinary (R^2) m m ∧ FullMod R m := by
  have h3 := (mem_Icc.mp hm).1
  have hi : m ∈ Icc 1 m := mem_Icc.mpr ⟨by omega,le_rfl⟩
  rw [flawed,mem_union,not_or] at h
  have he : m ∉ powerErrors (R^2) m := fun he =>
    h.1 (mem_filter.mpr ⟨(Icc_subset_Icc_left (by decide : 1 ≤ 3)) hm,h3,he⟩)
  simp only [powerErrors,mem_union,not_or] at he
  exact ⟨⟨one_le_pow₀ hr,hc.sq,hc.odd h3,le_rfl,
    le_of_not_gt (fun hu => he.1.2 (mem_filter.mpr ⟨hi,hc.sq,hu⟩)),he.1.1,he.2.1,he.2.2⟩,
    (full_or_fragile hr hm hc).resolve_right h.2⟩

lemma flawed_small :
    ∀ᶠ Y : ℕ in atTop, ∀ M : ℕ, 1 ≤ M → M ≤ Y →
      mass (flawed (sliceScale Y) M) * W (4*Y)^4 ≤ 2*Real.log Y := by
  filter_upwards [defectiveCof_small,fragile_small,eventually_ge_atTop 1] with Y hd hf hy M hm hM
  have hs := hf M ((show M ≤ 4*Y by omega).trans (sliceScale_le hy).1)
  unfold flawed
  refine (mul_le_mul_of_nonneg_right (mass_union_le ..) (by positivity :
    0 ≤ W (4*Y)^4)).trans ?_
  linarith only [hs,hd M hm hM]

lemma flawed_weak {B : ℝ} (hb : 0 < B) :
    ∀ᶠ Y : ℕ in atTop, ∀ M : ℕ, 1 ≤ M → M ≤ Y →
      B * (mass (flawed (sliceScale Y) M) * W (4*Y)^3) ≤ Real.log Y := by
  filter_upwards [flawed_small,W_four_top.eventually (eventually_ge_atTop (2*B))]
    with Y hh hw M hm hu
  have hp : 0 < W (4*Y) := by linarith
  have hn := mass_nonneg (flawed (sliceScale Y) M)
  linarith only [hh M hm hu,mul_le_mul_of_nonneg_right hw (mul_nonneg hn (pow_nonneg hp.le 3))]
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

noncomputable def bandCharge (X : ℕ) (A : Finset ℕ) :=
  ∑ m ∈ A, (m:ℝ)⁻¹ * ∑ g ∈ evenDivs X m, rowCharge m g

noncomputable def bandCost := (shiftCost+1)*Real.exp 8

lemma bandCost_pos : 0 < bandCost := by
  unfold bandCost shiftCost feeCost;positivity

lemma bandCharge_le {Y R X M : ℕ} (hr : High R) (hs : High (R^2)) (hX : 2 ≤ X)
    (hm : 2 ≤ M) (h : M ≤ X) (hsize : X ≤ sizeR R) (hXY : X ≤ 4*Y)
    (hw : W X ^ 2 ≤ (R:ℝ)^3) {A : Finset ℕ} (ha : A ⊆ Icc 3 M) (hc : ∀ m ∈ A, Cyclic m) :
    bandCharge X A ≤ bandCost * (1+Real.log M) + mass (flawed R M) * W (4*Y)^3 := by
  have h1 (m : ℕ) (hm' : m ∈ A) :
      (m:ℝ)⁻¹ * (∑ g ∈ evenDivs X m, rowCharge m g) ≤
      (shiftCost+1)*((m:ℝ)⁻¹ * ratio (carmichael m)) +
        (if m ∈ flawed R M then (m:ℝ)⁻¹ * W (4*Y)^3 else 0) := by
    obtain ⟨hl,hu⟩ := mem_Icc.mp (ha hm')
    by_cases hb : m ∈ flawed R M
    · rw [if_pos hb]
      have h2 := ratio_pos (carmichael m)
      have h3 : 0 < shiftCost := by unfold shiftCost feeCost;positivity
      exact le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_left
        ((rowCharge_crude hX hl (hu.trans h)).trans
          (pow_le_pow_left₀ (W_pos (by omega)).le (W_mono (by omega) hXY) 3)) (by positivity))
    rw [if_neg hb,add_zero,mul_left_comm (shiftCost+1)]
    obtain ⟨ho,hf⟩ := flawed_regular (by have := hr.hr;omega) (ha hm') (hc m hm') hb
    exact mul_le_mul_of_nonneg_left (rowCharge_cap hr hs hX hl (hu.trans h) hsize hw ho hf)
      (by positivity)
  refine (sum_le_sum h1).trans ?_
  rw [sum_add_distrib,←mul_sum,←sum_filter,←sum_mul]
  apply add_le_add
  · have hu := lamFee_mass hm (ha.trans (Icc_subset_Icc_left (by decide : 1 ≤ 3))) hc
    rw [bandCost,mul_assoc]
    exact mul_le_mul_of_nonneg_left hu (by unfold shiftCost;positivity)
  · have h2 : A.filter (· ∈ flawed R M) ⊆ flawed R M := fun _ hh => (mem_filter.mp hh).2
    have hh := mass_mono h2
    simp only [mass,one_div] at hh ⊢
    exact mul_le_mul_of_nonneg_right hh (pow_nonneg (W_pos (by omega)).le _)

lemma bandCharge_small {B : ℝ} (hb : 0 < B) :
    ∀ᶠ Y : ℕ in atTop, ∀ X M : ℕ, 2 ≤ M → M ≤ X → X ≤ 4*Y → M ≤ Y →
      ∀ A ⊆ Icc 3 M, (∀ m ∈ A, Cyclic m) →
      2*B*bandCost*(1+Real.log M) ≤ Real.log Y →
      B*bandCharge X A ≤ Real.log Y := by
  filter_upwards [eventually_ge_atTop 1,sliceScale_top.eventually high_top,
    sliceScale_sq_top.eventually high_top,sliceScale_top.eventually W_cap_sq,
    flawed_weak (show 0 < 2*B by positivity)] with Y hy hr hs hw hf X M hm hx hY hM A ha hc h
  have hsz := hY.trans (sliceScale_le hy).1
  have h1 := bandCharge_le hr hs (hm.trans hx) hm hx hsz hY (hw X (by omega) hsz) ha hc
  linarith only [h,hf M (by omega) hM,mul_le_mul_of_nonneg_left h1 hb.le]
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma bandRows_fiber {p V : ℕ} (hp : Nat.Prime p) (hpV : V < p) {X m : ℕ} {Z T : ℕ} (heq : X = 2*(T-Z)) (hX : 2 ≤ X) (hV : 2 ≤ V) (hm : 2 < m) 
    (hτ : (divs X m).card ≤ V^350) :
    (((evenDivs X m).biUnion (fun g => narrowRow Z T (4*T/(m*g)+1) p V m g)).card : ℝ) ≤
    (4 * X / (Real.log V)^2) * ((m:ℝ)⁻¹ * ∑ g ∈ evenDivs X m, rowCharge m g) + (V:ℝ)^990 := by
  refine le_trans (Nat.cast_le.mpr card_biUnion_le) ?_
  rw [Nat.cast_sum]

  refine (sum_le_sum (fun g hd => narrowRow_basic (N:=4*T/(m*g)+1) hp hpV heq hX hV hm hd)).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  apply add_le_add
  · rw [mul_sum,mul_sum]
    exact le_of_eq (sum_congr rfl fun g _ => by unfold rowCharge;ring)
  · have hc : ((evenDivs X m).card:ℝ) ≤ (V:ℝ)^350 := by
      exact_mod_cast ((card_filter_le _ _).trans hτ : (evenDivs X m).card ≤ V^350)
    exact (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (V:ℝ)^640)).trans
      (le_of_eq (by rw [←pow_add]))

lemma bandRows_union {p X V : ℕ} (hp : p.Prime) (hpV : V^2 < p) {Z T : ℕ} (heq : X = 2*(T-Z)) (hX : 2 ≤ X) (hV : 2 ≤ V)
    (hx : V^1001 ≤ X) {A : Finset ℕ} (ha : A ⊆ Icc 3 V)
    :
    ((A.biUnion fun m => (evenDivs X m).biUnion (fun g => narrowRow Z T (4*T/(m*g)+1) p V m g)).card : ℝ) ≤
    4 * X * bandCharge X A / (Real.log V)^2 + (X:ℝ)/(V:ℝ)^10 := by
  have hV0 : 0 < V := by omega

  refine le_trans (Nat.cast_le.mpr card_biUnion_le) ?_
  rw [Nat.cast_sum]
  have hstep (m : ℕ) (hm : m ∈ A) :
      (((evenDivs X m).biUnion (fun g => narrowRow Z T (4*T/(m*g)+1) p V m g)).card : ℝ) ≤
        (4 * X / (Real.log V)^2) * ((m:ℝ)⁻¹ * ∑ g ∈ evenDivs X m, rowCharge m g) + (V:ℝ)^990 := by
    obtain ⟨hl,hu⟩ := mem_Icc.mp (ha hm)
    have h := hu.trans ((Nat.le_self_pow (by decide : 1001 ≠ 0) V).trans hx)
    have hv := (Nat.le_self_pow (by decide : 2 ≠ 0) V).trans_lt hpV
    apply bandRows_fiber hp hv heq hX hV hl
    have ht : divs X m ⊆ Icc 1 V := by
      intro g hg
      have hd := (mem_filter.mp hg).1
      exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,
        (Nat.le_of_dvd (lam_pos (by omega)) (Nat.dvd_of_mem_divisors hd)).trans
          ((lam_lt (by omega : 1 < m)).le.trans hu)⟩
    exact (card_le_card ht).trans (by simp [Nat.card_Icc]; exact Nat.le_self_pow (by decide) _)
  refine (sum_le_sum hstep).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  apply _root_.add_le_add
  · exact le_of_eq (by unfold bandCharge;ring)
  · have hc : (A).card ≤ X / V^1000 :=
      (card_le_card ha).trans (by
        rw [Nat.card_Icc]
        have hv : V ≤ X/V^1000 := (Nat.le_div_iff_mul_le (by positivity)).mpr (by rwa [mul_comm,←pow_succ])
        omega)
    have hh : ((A).card:ℝ) * (V:ℝ)^1000 ≤ X := by
      exact_mod_cast (Nat.le_div_iff_mul_le (by positivity)).mp hc
    rw [le_div_iff₀ (by positivity), mul_assoc, ← pow_add]
    exact hh

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

open scoped Classical in
noncomputable def bandCut (Z Y : ℕ) (A : Finset ℕ) :=
  (sliceHits Z Y).filter fun k => ∃ m ∈ A, ∃ q : ℕ, Nat.Prime q ∧ k=m*q

lemma bandCut_cover {Z Y V X : ℕ} (hy : Y ≤ 2*Z) (hy' : Z ≤ Y)
    (hv : 2 ≤ V) (hz : V^2 ≤ Z) (hu : V^1001 ≤ X)
    {A : Finset ℕ} (ha : A ⊆ Icc 3 V) :
    bandCut Z Y A ⊆ (primeSlice Z Y).biUnion fun p => A.biUnion fun m =>
      (evenDivs X m).biUnion fun g => narrowRow Z Y (4*Y/(m*g)+1) p V m g := by
  classical
  intro k hk
  obtain ⟨hk,m,hm,q,hq,rfl⟩ := mem_filter.mp hk
  obtain ⟨hi,hc,h⟩ := mem_filter.mp hk
  obtain ⟨_,hk'⟩ := mem_Icc.mp hi
  obtain ⟨p,hp,r,hr,he⟩ := sliceProducts_mem.mp h
  obtain ⟨hml,hmu⟩ := mem_Icc.mp (ha hm)
  obtain ⟨hpl,hpy,hpr⟩ := mem_primeSlice.mp hp
  obtain ⟨hrl,hry,hrr⟩ := mem_primeSlice.mp hr
  have hb := hz
  have hvp : V < p := (Nat.le_self_pow (by decide : 2 ≠ 0) V).trans_lt (hb.trans_lt hpl)
  have hvr : V < r := (Nat.le_self_pow (by decide : 2 ≠ 0) V).trans_lt (hb.trans_lt hrl)
  have hvq : V < q := by
    by_contra! h'
    have hh := (Nat.mul_le_mul hmu h').trans_lt (Nat.mul_lt_mul_of_lt_of_le hvp hvr.le (by omega))
    exact hh.not_ge (he.le.trans (gapPrime_le _))
  have hm2 : m^2 < p := (Nat.pow_le_pow_left hmu 2).trans_lt (hb.trans_lt hpl)
  have hx : 2*Y^2 ≤ 4*Y*p := by
    have ht : Y ≤ 2*p := by omega
    nlinarith only [Nat.mul_le_mul_left Y ht]

  obtain ⟨g,hg,hge,hrow⟩ := narrowRow_of_hit hpr hm2 hml (by omega) hq hvq hrr hvr
    hc.sq he.symm (mem_Ioc.mpr ⟨hrl,hry⟩) (hk'.trans hx)
  have h2 : 2 ∣ g := by
    rw [hge]
    exact Nat.dvd_gcd (lam_even hml)
      (by have := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega));omega)
  have hgd := (mem_filter.mp hg).1
  have hm0 := lam_pos (show 0 < m by omega)
  have hgm : g ≤ V := (Nat.le_of_dvd hm0 (Nat.dvd_of_mem_divisors hgd)).trans
    ((lam_lt (by omega : 1 < m)).le.trans hmu)
  have hmg : m*g ≤ X := (Nat.mul_le_mul hmu hgm).trans
    ((by rw [sq] : V*V ≤ V^2).trans ((Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 1001)).trans hu))
  exact mem_biUnion.mpr ⟨p,hp,mem_biUnion.mpr
    ⟨m,hm,mem_biUnion.mpr ⟨g,mem_filter.mpr ⟨mem_filter.mpr ⟨hgd,hmg⟩,h2⟩,hrow⟩⟩⟩

lemma bandCut_count {Z Y V X : ℕ} (hy : Y ≤ 2*Z) (hy' : Z ≤ Y)
    (hv : 2 ≤ V) (hz : V^2 ≤ Z) (hu : V^1001 ≤ X) (he : X = 2*(Y-Z))
    {A : Finset ℕ} (ha : A ⊆ Icc 3 V) :
    ((bandCut Z Y A).card:ℝ) ≤ ((primeSlice Z Y).card:ℝ)*
      (4*X*bandCharge X A/(Real.log V)^2 + (X:ℝ)/(V:ℝ)^10) := by
  refine (Nat.cast_le.mpr (card_le_card (bandCut_cover hy hy' hv hz hu ha))).trans
    ((card_biUnion_real ..).trans ?_)
  rw [←nsmul_eq_mul,←sum_const]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hl,_,hp⟩ := mem_primeSlice.mp hp
  have hX := (Nat.le_self_pow (by decide : 1001 ≠ 0) V).trans hu
  exact bandRows_union hp (hz.trans_lt hl) he (by omega) hv hu ha
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma bandCut_numeric {N X U A V H L B P : ℝ}
    (hb : 0 < B) (hv : 0 < V) (hx : 0 ≤ X) (hl : 0 < L) (hh : 0 < H)
    (hn : 0 ≤ N) (hN : X ≤ 8*N*H) (hP : N^2 ≤ 2*P)
    (hL : H ≤ 4004*L) (hV : 48*B*H ≤ V^10) (hA : 128*B*4004^2*A ≤ H)
    (hu : U ≤ N*(4*X*A/L^2 + X/V^10)) : B*U ≤ P := by
  have h1 : 128*B*H*A ≤ L^2 := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < 4004^2 by norm_num)
    linarith only [mul_le_mul_of_nonneg_left hA hh.le,pow_le_pow_left₀ hh.le hL 2]
  have h2 : 32*B*H*(4*X*A/L^2) ≤ X := by
    rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left h1 hx]
  have h3 : 32*B*H*(X/V^10) ≤ X := by
    rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hV hx,
      show 0 ≤ B*H*X by positivity]
  apply le_of_mul_le_mul_right _ hh
  linarith only [mul_le_mul_of_nonneg_right hu (show 0 ≤ B*H by positivity),
    mul_le_mul_of_nonneg_left (add_le_add h2 h3) hn,
    mul_le_mul_of_nonneg_right hN hn,mul_le_mul_of_nonneg_right hP hh.le]

noncomputable def cycleRange (M : ℕ) := cyclicInputs M ∩ Icc 3 M

lemma cycleRange_sub (M : ℕ) : cycleRange M ⊆ Icc 3 M := inter_subset_right

lemma bandCut_cycle (Z Y M : ℕ) : bandCut Z Y (Icc 3 M) = bandCut Z Y (cycleRange M) := by
  classical
  ext k
  simp only [bandCut,mem_filter]
  apply and_congr_right
  intro hk
  obtain ⟨_,hc,_⟩ := mem_filter.mp hk
  constructor
  · rintro ⟨m,hm,q,hq,rfl⟩
    have hd := dvd_mul_right m q
    have hcm : Cyclic m := ⟨hc.sq.squarefree_of_dvd hd,hc.cop.of_dvd hd (carmichael_dvd hd)⟩
    obtain ⟨h1,h2⟩ := mem_Icc.mp hm
    exact ⟨m,mem_inter.mpr ⟨cyclic_mem.mpr ⟨⟨by omega,h2⟩,hcm⟩,hm⟩,q,hq,rfl⟩
  rintro ⟨m,hm,h⟩
  exact ⟨m,cycleRange_sub _ hm,h⟩
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

structure DenseBand (Z Y : ℕ) : Prop where
  hz : Z ≤ Y
  hy : Y ≤ 2*Z
  hwidth : Y.sqrt ≤ 2*(Y-Z)
  dense : (↑(Y-Z:ℕ):ℝ) ≤ 4*((primeSlice Z Y).card:ℝ)*Real.log Y

noncomputable def cutFactor (B : ℝ) := 4004 + 2*(128*B*4004^2)*bandCost

lemma cutFactor_large {B : ℝ} (hb : 0 < B) : 4004 ≤ cutFactor B := by
  have := bandCost_pos
  unfold cutFactor;exact le_add_of_nonneg_right (by positivity)

lemma DenseBand.size {Y Z V : ℕ} (h : DenseBand Z Y) (hy : 32 ≤ Y)
    (hv : 2 ≤ V) (hu : V^1001 ≤ Y.sqrt) : V^2 ≤ Z := by
  have h2 := Nat.le_sqrt'.mp (le_refl Y.sqrt)
  have ht : 2*Y.sqrt ≤ Y := by nlinarith
  have hz : Y.sqrt ≤ Z := by have := h.hy;omega
  exact (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 1001)).trans (hu.trans hz)

theorem bandCut_uniform {B : ℝ} (hb : 0 < B) :
    ∀ᶠ Y : ℕ in atTop, ∀ Z : ℕ, DenseBand Z Y → ∀ M : ℕ, 2 ≤ M →
      cutFactor B*(1+Real.log M) ≤ Real.log Y →
      B*((bandCut Z Y (Icc 3 M)).card:ℝ) ≤ ((sliceProducts Z Y).card:ℝ) := by
  filter_upwards [shiftedRoot hb,bandCharge_small (show 0 < 128*B*4004^2 by positivity),
    eventually_ge_atTop 32] with Y hr hc hy Z hz M hm hM
  obtain ⟨V,hv,hu,hl,hv'⟩ := hr
  have hm0 := log_nat_nonneg M
  have hmV : M ≤ V := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    linarith only [mul_le_mul_of_nonneg_right (cutFactor_large hb)
      (show 0 ≤ 1+Real.log M by positivity),hl,hM]
  let X := 2*(Y-Z)
  have hvX : V^1001 ≤ X := hu.trans hz.hwidth
  have hvY := hu.trans (Nat.sqrt_le_self _)
  have hh := Nat.le_self_pow (by decide : 1001 ≠ 0) V
  have hsize : X ≤ 4*Y := by unfold X;omega
  have ha := hc X M hm (by omega) hsize (by omega) (cycleRange M) (cycleRange_sub M)
    (fun _ hm => (cyclic_mem.mp (mem_inter.mp hm).1).2)
    (by unfold cutFactor at hM;linarith only [hM,hm0])
  rw [bandCut_cycle]
  have hN : (X:ℝ) ≤ 8*((primeSlice Z Y).card:ℝ)*Real.log Y := by
    unfold X;rw [Nat.cast_mul,Nat.cast_ofNat];linarith only [hz.dense]
  have hP : ((primeSlice Z Y).card:ℝ)^2 ≤ 2*((sliceProducts Z Y).card:ℝ) := by
    exact_mod_cast sliceProducts_count Z Y
  exact bandCut_numeric hb (by positivity) (by positivity)
    (Real.log_pos (by exact_mod_cast (show 1 < V by omega)))
    (Real.log_pos (by exact_mod_cast (show 1 < Y by omega)))
    (by positivity) hN hP hl hv' ha
    (bandCut_count hz.hy hz.hz hv (hz.size hy hv hu) hvX rfl
      ((cycleRange_sub M).trans (Icc_subset_Icc_right hmV)))
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma root_band {J : ℕ} {B : ℝ} (hb : 0 < B) (hj : 0 < J) (he : 2*cutFactor B ≤ (J:ℝ)) :
    ∀ᶠ Y : ℕ in atTop, 2 ≤ J.nthRoot Y ∧ cutFactor B * (1+Real.log (J.nthRoot Y)) ≤ Real.log Y := by
  obtain ⟨N,hn⟩ := (win_log_top.eventually (eventually_ge_atTop 1) |>.and
    (eventually_ge_atTop 2)).exists
  filter_upwards [eventually_ge_atTop (N^J)] with Y h
  have hm := (Nat.le_nthRoot_iff hj.ne').mpr h
  have h2 := hn.2.trans hm
  refine ⟨h2,?_⟩
  have hL : 1 ≤ Real.log (J.nthRoot Y) := hn.1.trans
    (Real.log_le_log (by have := hn.2;positivity) (Nat.cast_le.mpr hm))
  have hp := (Nat.le_nthRoot_iff hj.ne').mp (le_refl (J.nthRoot Y))
  have hl := Real.log_le_log (Nat.cast_pos.mpr (pow_pos (by omega : 0 < J.nthRoot Y) J))
    (Nat.cast_le.mpr hp : (↑((J.nthRoot Y)^J:ℕ):ℝ) ≤ Y)
  rw [Nat.cast_pow,Real.log_pow] at hl
  have h0 : 0 ≤ cutFactor B := le_trans (by norm_num) (cutFactor_large hb)
  linarith only [hl,mul_le_mul_of_nonneg_left hL h0,
    mul_le_mul_of_nonneg_right he (log_nat_nonneg (J.nthRoot Y))]

theorem bandCut_small {B : ℝ} (hb : 0 < B) :
    ∃ J : ℕ, 0 < J ∧ ∀ᶠ Y : ℕ in atTop, ∀ Z : ℕ, DenseBand Z Y →
      B*((bandCut Z Y (Icc 3 (J.nthRoot Y))).card:ℝ) ≤ ((sliceProducts Z Y).card:ℝ) := by
  obtain ⟨J,hJ⟩ := exists_nat_gt (2*cutFactor B)
  have hj : 0 < J := Nat.cast_pos (α:=ℝ) |>.mp (by linarith [cutFactor_large hb])
  refine ⟨J,hj,?_⟩
  filter_upwards [root_band hb hj hJ.le,bandCut_uniform hb] with Y h hf Z hz
  exact hf Z hz _ h.1 h.2

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

noncomputable def criticalWidth (K : ℝ) (Y : ℕ) := ⌈K * Real.sqrt Y * Real.log Y⌉₊
noncomputable def criticalStart (K : ℝ) (Y : ℕ) := Y - criticalWidth K Y

lemma criticalWidth_lower (K : ℝ) (Y : ℕ) :
    K * Real.sqrt Y * Real.log Y ≤ (criticalWidth K Y : ℝ) := Nat.le_ceil _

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

structure WidthOK (K : ℝ) (Y : ℕ) : Prop where
  hk : 1 ≤ K
  hy : 32 ≤ Y
  hl : 1 ≤ Real.log Y
  hp : 1 ≤ criticalWidth K Y
  hq : 4 * criticalWidth K Y ≤ Y
  hs : Real.sqrt Y ≤ (criticalWidth K Y:ℝ)
  hu : (criticalWidth K Y:ℝ) ≤ 2*K*Real.sqrt Y*Real.log Y

lemma widthOK_top {K : ℝ} (hk : 1 ≤ K) : ∀ᶠ Y : ℕ in atTop, WidthOK K Y := by
  have hk0 : 0 < K := by linarith
  filter_upwards [eventually_ge_atTop 32,win_log_top.eventually (eventually_ge_atTop 1),
    sqrt_beats_log (show 0 < 8*K by positivity)] with Y hy hl h
  have hs : 1 ≤ Real.sqrt Y := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ Y by omega))
  have hm : Real.sqrt Y ≤ K*Real.sqrt Y*Real.log Y :=
    (le_mul_of_one_le_left (by positivity) hk).trans (le_mul_of_one_le_right (by positivity) hl)
  have hh := hm.trans (criticalWidth_lower K Y)
  have hu : (criticalWidth K Y:ℝ) ≤ 2*K*Real.sqrt Y*Real.log Y := by
    unfold criticalWidth
    linarith only [hs,hm,Nat.ceil_lt_add_one (by positivity : 0 ≤ K*Real.sqrt Y*Real.log Y)]
  refine ⟨hk,hy,hl,by exact_mod_cast hs.trans hh,?_,hh,hu⟩
  have he := Real.sq_sqrt (Nat.cast_nonneg Y)
  have hq : 4*(criticalWidth K Y:ℝ) ≤ Y := by
    linarith only [he,hu,mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg (Y:ℝ))]
  exact_mod_cast hq

lemma WidthOK.bounds {K : ℝ} {Y : ℕ} (h : WidthOK K Y) :
    3 ≤ criticalStart K Y ∧ criticalStart K Y < Y ∧ Y ≤ 2*criticalStart K Y ∧
      Y^2 ≤ 2*(criticalStart K Y)^2 ∧ Y-criticalStart K Y = criticalWidth K Y := by
  have hy := h.hy
  have hp := h.hp
  have hq := h.hq
  unfold criticalStart
  refine ⟨by omega,by omega,by omega,?_,by omega⟩
  have hz : 3*Y ≤ 4*(Y - criticalWidth K Y) := by omega
  nlinarith [Nat.pow_le_pow_left hz 2]
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma critical_log {K : ℝ} {Y : ℕ} (hy : WidthOK K Y) :
    (criticalWidth K Y:ℝ)/Y ≤ Real.log Y - Real.log (criticalStart K Y) := by
  have hz := hy.bounds.1
  have hy0 := hy.hy
  have he : (criticalStart K Y:ℝ) + (criticalWidth K Y:ℝ) = Y := by
    exact_mod_cast (show criticalStart K Y + criticalWidth K Y = Y by
      have := hy.bounds.2.2.2.2;have := hy.bounds.2.1;omega)
  have hh := Real.log_le_sub_one_of_pos (by positivity : 0 < (criticalStart K Y:ℝ)/Y)
  rw [Real.log_div (by positivity) (by positivity)] at hh
  have ht : (criticalStart K Y:ℝ)/Y + (criticalWidth K Y:ℝ)/Y = 1 := by
    rw [←add_div,he,div_self (by positivity)]
  linarith only [hh,ht]

lemma critical_sum {K : ℝ} {Y : ℕ} (hy : WidthOK K Y)
    (hc : 4*((primeSlice (criticalStart K Y) Y).card:ℝ)*Real.log Y ≤ (criticalWidth K Y:ℝ)) :
    primeLogSum Y ≤ primeLogSum (criticalStart K Y) + (criticalWidth K Y:ℝ)/Y/2 := by
  have hy0 := hy.hy
  let Z := criticalStart K Y
  have hz : Z < Y := hy.bounds.2.1
  have he : primeLogSum Y - primeLogSum Z =
      ∑ p ∈ primeSlice Z Y, Real.log p / p := by
    rw [primeSlice,sum_sdiff_eq_sub (Nat.primesLE_mono hz.le)]
    rfl
  have hh : ∀ p ∈ primeSlice Z Y, Real.log p / p ≤ 2*Real.log Y / Y := by
    intro p hp
    obtain ⟨hl,hu,hp⟩ := mem_primeSlice.mp hp
    have hp' := hp.pos
    have h := Real.log_le_log (by positivity : 0 < (p:ℝ)) (Nat.cast_le.mpr hu)
    have hl' : (Y:ℝ) ≤ 2*p := by
      exact_mod_cast (show Y ≤ 2*p by have := hy.bounds.2.2.1;unfold Z at hl;omega)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul h hl' (Nat.cast_nonneg _) (log_nat_nonneg _)]
  have hu := sum_le_sum hh
  rw [←he,sum_const,nsmul_eq_mul,←mul_div_assoc] at hu
  have ht : ((primeSlice Z Y).card:ℝ)*(2*Real.log Y)/Y ≤ (criticalWidth K Y:ℝ)/Y/2 := by
    rw [div_right_comm,div_le_div_iff_of_pos_right (by positivity)]
    unfold Z
    linarith only [hc]
  unfold Z at *
  linarith only [hu,ht]

theorem dense_critical {K : ℝ} (hk : 1 ≤ K) :
    ∃ᶠ Y : ℕ in atTop, (criticalWidth K Y:ℝ) < 4*((primeSlice (criticalStart K Y) Y).card:ℝ)*Real.log Y := by
  by_contra! h
  obtain ⟨N,hn⟩ := eventually_atTop.1 (h.and (widthOK_top hk))
  let C := primeLogSum (N+256)
  have ht (Y : ℕ) : primeLogSum Y ≤ C + Real.log Y/2 := by
    induction Y using Nat.strong_induction_on with
    | h Y ih =>
      by_cases hy : Y ≤ N+256
      · exact (sum_le_sum_of_subset_of_nonneg (Nat.primesLE_mono hy)
          (fun p _ _ => signLog_nn p)).trans (le_add_of_nonneg_right
          (div_nonneg (log_nat_nonneg _) (by norm_num)))
      obtain ⟨hc,hw⟩ := hn Y (by omega)
      linarith only [ih _ hw.bounds.2.1,critical_log hw,critical_sum hw hc]
  obtain ⟨Y,hy,hh⟩ := ((eventually_gt_atTop 0).and
    (win_log_top.eventually (eventually_gt_atTop (2*(C+1+(∑' n : ℕ, primeErr n)))))).exists
  have hh' := ht Y
  unfold primeLogSum at hh'
  linarith only [prime_log_lower hy,hh,hh']

lemma WidthOK.sqrt_le {K : ℝ} {Y : ℕ} (h : WidthOK K Y) : Y.sqrt ≤ criticalWidth K Y := by
  have hs : (Y.sqrt:ℝ) ≤ Real.sqrt Y :=
    (Real.le_sqrt (by positivity) (by positivity)).mpr
      (by exact_mod_cast Nat.le_sqrt'.mp (le_refl Y.sqrt))
  exact_mod_cast hs.trans h.hs

theorem critical_dense {K : ℝ} (hk : 1 ≤ K) :
    ∃ᶠ Y : ℕ in atTop, DenseBand (criticalStart K Y) Y := by
  apply ((dense_critical hk).and_eventually (widthOK_top hk)).mono
  rintro Y ⟨hc,hw⟩
  obtain ⟨_,hl,hu,_,he⟩ := hw.bounds
  exact ⟨hl.le,hu,by have := hw.sqrt_le;omega,by rw [he];exact hc.le⟩

lemma critical_products {K : ℝ} {Y : ℕ} (h : WidthOK K Y)
    (hd : DenseBand (criticalStart K Y) Y) :
    K^2 * Y ≤ 32*((sliceProducts (criticalStart K Y) Y).card:ℝ) := by
  have hh := hd.dense
  rw [h.bounds.2.2.2.2] at hh
  have hl := lt_of_lt_of_le zero_lt_one h.hl
  have hk := h.hk
  have hn := le_of_mul_le_mul_right ((criticalWidth_lower K Y).trans hh) hl
  have hp : ((primeSlice (criticalStart K Y) Y).card:ℝ)^2 ≤
      2*((sliceProducts (criticalStart K Y) Y).card:ℝ) := by
    exact_mod_cast sliceProducts_count (criticalStart K Y) Y
  have h2 := pow_le_pow_left₀ (by positivity) hn 2
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)] at h2
  linarith only [hp,h2]
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

open OMA.TotientPrimePairs

lemma primeSlice_shift {Z V : ℕ} (hv : 2 ≤ V) (hvz : V ≤ Z) (N : ℕ) :
    ((primeSlice Z (Z+N)).card:ℝ) ≤ 2*N / Real.log V + (V:ℝ)^640 := by
  have hc : (primeSlice Z (Z+N)).card ≤
      ((range N).filter (fun n => (modulus 1 V).Coprime (linearPair 1 0 (Z+1) 1 n))).card := by
    apply card_le_card_of_injOn (fun p => p-(Z+1))
    · intro p hp
      obtain ⟨hl,hu,hp⟩ := mem_primeSlice.mp hp
      refine mem_filter.mpr ⟨mem_range.mpr (by dsimp;omega),?_⟩
      simp only [linearPair,zero_mul,zero_add,mul_one,one_mul]
      rw [Nat.sub_add_cancel (by omega)]
      exact coprime_big hp (by omega)
    · intro p hp q hq he
      have := (mem_primeSlice.mp hp).1
      have := (mem_primeSlice.mp hq).1
      dsimp at he
      omega
  simpa only [ratio_one_val,mul_one] using
    (Nat.cast_le (α:=ℝ) |>.mpr hc).trans (sieve_shift (Z+1) hv (by decide : 0 < 1))

noncomputable def largeSlice (K : ℝ) (Y : ℕ) :=
  primeSlice (criticalStart K Y) (criticalStart K Y + 3*criticalWidth K Y)

lemma largeSlice_bound {K : ℝ} (hk : 1 ≤ K) : ∀ᶠ Y : ℕ in atTop,
    ((largeSlice K Y).card:ℝ) ≤ 50000*K*Real.sqrt Y := by
  filter_upwards [shiftedRoot (by norm_num : (0:ℝ)<1),widthOK_top hk] with Y h hw
  obtain ⟨V,hv,hu,hl,_⟩ := h
  have hvz : V ≤ criticalStart K Y := by
    have h1 : V ≤ V^1001 := Nat.le_self_pow (by decide) _
    have := hw.sqrt_le
    have := hw.hq
    unfold criticalStart
    omega
  have h1 : (V:ℝ)^640 ≤ Real.sqrt Y := by
    have h2 := (Nat.pow_le_pow_right (by omega : 0 < V) (by decide : 640 ≤ 1001)).trans hu
    exact (Real.le_sqrt (by positivity) (by positivity)).mpr
      (by exact_mod_cast Nat.le_sqrt'.mp h2)
  have hv' : 0 < Real.log V := Real.log_pos (by exact_mod_cast (show 1 < V by omega))
  refine (primeSlice_shift hv hvz (3*criticalWidth K Y)).trans ?_
  have h2 : 2*((3*criticalWidth K Y:ℕ):ℝ) / Real.log V ≤ 48048*K*Real.sqrt Y := by
    apply (div_le_iff₀ hv').mpr
    push_cast
    linarith only [hw.hu,mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ K*Real.sqrt Y)]
  linarith only [h1,h2,mul_le_mul_of_nonneg_right hk (Real.sqrt_nonneg Y),
    show 0 ≤ K*Real.sqrt Y by positivity]

lemma critical_sub {K : ℝ} {Y : ℕ} (h : WidthOK K Y) :
    primeSlice (criticalStart K Y) Y ⊆ largeSlice K Y := by
  intro p hp
  obtain ⟨hl,hu,hp⟩ := mem_primeSlice.mp hp
  exact mem_primeSlice.mpr ⟨hl,by have := h.bounds.2.2.2.2; omega,hp⟩

lemma critical_mass {K : ℝ} {Y : ℕ} (h : WidthOK K Y)
    (hc : ((largeSlice K Y).card:ℝ) ≤ 50000*K*Real.sqrt Y) :
    mass (primeSlice (criticalStart K Y) Y)*Real.sqrt Y ≤ 100000*K := by
  have hy := h.hy
  have h1 := sum_le_sum (s:=primeSlice (criticalStart K Y) Y)
    (f:=fun p : ℕ => (1:ℝ)/p) (g:=fun _ => (2:ℝ)/Y) (by
      intro p hp
      obtain ⟨hl,hu,hp⟩ := mem_primeSlice.mp hp
      have := hp.pos
      rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
      exact_mod_cast (show Y ≤ 2*p by have := h.bounds.2.2.1;omega))
  rw [sum_const,nsmul_eq_mul,←mul_div_assoc] at h1
  have hu := (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card (critical_sub h))).trans hc
  unfold mass
  refine (mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)).trans ?_
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have hh := mul_le_mul_of_nonneg_right hu (Real.sqrt_nonneg Y)
  rw [mul_assoc (50000*K),←sq,Real.sq_sqrt (Nat.cast_nonneg _)] at hh
  linarith only [hh]
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma WidthOK.expand {K : ℝ} {Y : ℕ} (h : WidthOK K Y) :
    Y^2 ≤ criticalStart K Y * (criticalStart K Y + 3*criticalWidth K Y) ∧
    criticalStart K Y + 3*criticalWidth K Y < criticalStart K Y ^ 2 := by
  obtain ⟨hz,hl,_,_,he⟩ := h.bounds
  have hh : 3*criticalWidth K Y ≤ criticalStart K Y := by have := h.hq;omega
  have he' : Y = criticalStart K Y + criticalWidth K Y := by omega
  constructor
  · calc
      _ = (criticalStart K Y + criticalWidth K Y)^2 := congrArg (·^2) he'
      _ ≤ _ := by nlinarith
  nlinarith

lemma critical_rank_sub {K : ℝ} {Y p : ℕ} (h : WidthOK K Y)
    (hp : p ∈ primeSlice (criticalStart K Y) Y) :
    rankDrop (Y^2) p ⊆ insert p ((largeSlice K Y).image (p*·)) := by
  intro n hn
  obtain ⟨hn,hp',m,rfl⟩ := rankDrop_mem.mp hn
  obtain ⟨⟨hl,hu⟩,hs,_⟩ := freeOutput_mem.mp hn
  by_cases hm : m = 1
  · simp [hm]
  have hz := (mem_primeSlice.mp hp).1
  have hu' : m ≤ criticalStart K Y + 3*criticalWidth K Y :=
    le_of_mul_le_mul_left ((Nat.mul_le_mul_right m hz.le).trans
      (hu.trans h.expand.1)) (show 0 < criticalStart K Y by have := h.bounds.1;omega)
  have ha := hs _ (Nat.minFac_prime hm) (dvd_mul_of_dvd_right (Nat.minFac_dvd m) p)
  have hmp : m.Prime := by
    by_contra hc
    have : criticalStart K Y ^ 2 ≤ m :=
      (Nat.pow_le_pow_left (show criticalStart K Y ≤ m.minFac by omega) 2).trans
        (Nat.minFac_sq_le_self (Nat.pos_of_dvd_of_pos (dvd_mul_left m p) (show 0 < p*m by omega)) hc)
    exact (hu'.trans_lt h.expand.2).not_ge this
  have ha := hs m hmp (dvd_mul_left ..)
  exact mem_insert_of_mem (mem_image.mpr ⟨m,mem_primeSlice.mpr ⟨by omega,hu',hmp⟩,rfl⟩)

lemma critical_rank_count {K : ℝ} {Y p : ℕ} (h : WidthOK K Y)
    (hc : ((largeSlice K Y).card:ℝ) ≤ 50000*K*Real.sqrt Y)
    (hp : p ∈ primeSlice (criticalStart K Y) Y) :
    ((rankDrop (Y^2) p).card:ℝ) ≤ 50001*K*Real.sqrt Y := by
  have ha := (card_le_card (critical_rank_sub h hp)).trans (card_insert_le ..)
  have hb : ((rankDrop (Y^2) p).card:ℝ) ≤ ((largeSlice K Y).card:ℝ)+1 := by
    exact_mod_cast ha.trans (Nat.add_le_add_right card_image_le 1)
  have hh : 1 ≤ Real.sqrt Y := (Real.one_le_sqrt).mpr
    (by exact_mod_cast (show 1 ≤ Y by have := h.hy;omega))
  linarith only [hb,hc,one_le_mul_of_one_le_of_one_le h.hk hh]
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma rankLog_charge {X p : ℕ} {C : ℝ} (hx : 0 < X)
    (hc : (p:ℝ)*(rankDrop X p).card ≤ C) :
    (p:ℝ)*(rankLog X p)^2 ≤ (-C/rankStock X (p-1)) - (-C/rankStock X p) := by
  refine (mul_le_mul_of_nonneg_left (rankLog_gap hx p) (Nat.cast_nonneg _)).trans ?_
  have h1 := rankStock_pos hx (p-1)
  have h2 := rankStock_pos hx p
  rw [rankGap,div_pow,Real.sq_sqrt (by positivity)]
  field_simp
  have he := congrArg (fun t : ℝ => C*t) (rankStock_step X p)
  linarith only [he,mul_le_mul_of_nonneg_right hc
    (Nat.cast_nonneg (α:=ℝ) (rankDrop X p).card)]

lemma sqrt_nat_square (Y : ℕ) : (Y^2).sqrt = Y := by
  have hx := Nat.le_sqrt'.mp (le_refl (Y^2).sqrt)
  exact le_antisymm (by nlinarith) (Nat.le_sqrt'.mpr le_rfl)

lemma rank_floor (Y Z : ℕ) : (Y:ℝ) ≤ rankStock (Y^2) Z := by
  have hh := rankStock_sqrt (Y^2) Z
  have he : ((Y^2:ℕ):ℝ) = (Y:ℝ)^2 := by norm_cast
  rwa [he,Real.sqrt_sq (Nat.cast_nonneg _)] at hh

lemma bandEnergy_cap {Y Z : ℕ} {C : ℝ} (hy : 0 < Y) (hz : Z ≤ Y) (hc : 0 ≤ C)
    (hh : ∀ p ∈ primeSlice Z Y, ((rankDrop (Y^2) p).card:ℝ) ≤ C) :
    bandEnergy (Y^2) Z ≤ C := by
  have hx : 0 < Y^2 := by positivity
  have ht := sum_le_sum (s:=primeSlice Z Y) (fun p hp => rankLog_charge hx
    (mul_le_mul (Nat.cast_le.mpr (mem_primeSlice.mp hp).2.1)
      (hh p hp) (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
  rw [primeSlice,sum_sdiff_eq_sub (Nat.primesLE_mono hz),sum_sdiff_eq_sub (Nat.primesLE_mono hz),
    rank_telescope (Y^2) Y (fun t => -((Y:ℝ)*C)/t),
    rank_telescope (Y^2) Z (fun t => -((Y:ℝ)*C)/t)] at ht
  have hpos := rankStock_pos hx Z
  have h1 : 0 ≤ (Y:ℝ)*C/rankStock (Y^2) Z := by positivity
  have h2 : (Y:ℝ)*C/rankStock (Y^2) Y ≤ C := by
    rw [div_le_iff₀ (rankStock_pos hx _),mul_comm]
    exact mul_le_mul_of_nonneg_left (rank_floor ..) hc
  rw [bandEnergy,sqrt_nat_square,primeSlice,sum_sdiff_eq_sub (Nat.primesLE_mono hz)]
  simp only [neg_div] at ht
  linarith only [ht,h1,h2]

theorem critical_energy_cap {K : ℝ} (hk : 1 ≤ K) : ∀ᶠ Y : ℕ in atTop,
    bandEnergy (Y^2) (criticalStart K Y) ≤ 50001*K*Real.sqrt Y := by
  filter_upwards [widthOK_top hk,largeSlice_bound hk] with Y hw hc
  exact bandEnergy_cap (by have := hw.hy;omega) hw.bounds.2.1.le (by positivity)
    (fun _ hp => critical_rank_count hw hc hp)
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma critical_energy {K t : ℝ} {Y : ℕ} (hy : WidthOK K Y)
    (hc : ((largeSlice K Y).card:ℝ) ≤ 50000*K*Real.sqrt Y)
    (ht : 0 ≤ t)
    (hr : Real.exp t * rankStock (Y^2) Y ≤ rankStock (Y^2) (criticalStart K Y)) :
    t^2*Real.sqrt Y ≤ 100000*K*bandEnergy (Y^2) (criticalStart K Y) := by
  have hp := rankStock_pos (show 0 < Y^2 by have := hy.hy;positivity) Y
  have hl := Real.log_le_log (by positivity) hr
  rw [Real.log_mul (by positivity) hp.ne',Real.log_exp] at hl
  have h := bandEnergy_lower (X:=Y^2) (Z:=criticalStart K Y)
    (by rw [sqrt_nat_square];exact hy.bounds.2.1.le)
  rw [sqrt_nat_square] at h
  have hh := (pow_le_pow_left₀ ht (le_sub_iff_add_le.mpr hl) 2).trans h
  linarith only [mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg Y),
    mul_le_mul_of_nonneg_right (critical_mass hy hc) (bandEnergy_nn (Y^2) (criticalStart K Y))]

lemma rank_end_eventually (hf : {n : ℕ | 1 ≤ n ∧ a n = prime n ^ 2}.Finite) :
    ∀ᶠ Y : ℕ in atTop, rankStock (Y^2) Y = Y := by
  filter_upwards [(tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).eventually (freeOutput_empty hf)]
    with Y h
  rw [sqrt_nat_square] at h
  have he : ((Y^2:ℕ):ℝ) = (Y:ℝ)^2 := by norm_cast
  rw [rankStock,h,card_empty,Nat.cast_zero,zero_add,he,Real.sqrt_sq (Nat.cast_nonneg _)]

theorem critical_forced (hf : {n : ℕ | 1 ≤ n ∧ a n = prime n ^ 2}.Finite)
    {K : ℝ} (hk : 1 ≤ K) : ∀ᶠ Y : ℕ in atTop,
    2*Y ≤ (unmadePairs (Y^2) (criticalStart K Y)).card →
    Real.sqrt Y ≤ 400000*K*bandEnergy (Y^2) (criticalStart K Y) := by
  filter_upwards [widthOK_top hk,largeSlice_bound hk,rank_end_eventually hf] with Y hy hc he hh
  have hu : (2:ℝ)*Y ≤ ((unmadePairs (Y^2) (criticalStart K Y)).card:ℝ) := by exact_mod_cast hh
  have ht : Real.exp (1/2) ≤ 2 := by
    exact (Real.exp_le_exp.mpr (show 1/2 ≤ Real.log 2 by linarith only [Real.log_two_gt_d9])).trans_eq
      (Real.exp_log (by norm_num))
  have h : Real.exp (1/2)*rankStock (Y^2) Y ≤ rankStock (Y^2) (criticalStart K Y) := by
    rw [he]
    exact (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _)).trans
      (hu.trans (unmadePairs_bound hy.bounds.1 hy.bounds.2.2.2.1))
  linarith only [critical_energy hy hc (by norm_num) h]

theorem main_of_critical {K : ℝ} (hk : 1 ≤ K)
    (h : ∃ᶠ Y : ℕ in atTop, 2*Y ≤ (unmadePairs (Y^2) (criticalStart K Y)).card ∧
      400000*K*bandEnergy (Y^2) (criticalStart K Y) < Real.sqrt Y) :
    {n : ℕ | 1 ≤ n ∧ a n = prime n ^ 2}.Infinite := by
  by_contra hf
  obtain ⟨Y,⟨hc,he⟩,ht⟩ := (h.and_eventually (critical_forced (Set.not_infinite.mp hf) hk)).exists
  exact he.not_ge (ht hc)
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

noncomputable def cutHits (J Z Y : ℕ) :=
  sliceHits Z Y \ bandCut Z Y (Icc 3 (J.nthRoot Y))

noncomputable def cutMiss (J Z Y : ℕ) :=
  sliceProducts Z Y \ (cutHits J Z Y).image gapPrime

lemma cutMiss_count {Z : ℕ} (hz : 3 ≤ Z) (Y : ℕ) (J : ℕ) :
    ((cutMiss J Z Y).card:ℝ) ≤ ((unmadePairs (Y^2) Z).card:ℝ) +
      ((bandCut Z Y (Icc 3 (J.nthRoot Y))).card:ℝ) := by
  have hs : cutMiss J Z Y ⊆ unmadePairs (Y^2) Z ∪
      (bandCut Z Y (Icc 3 (J.nthRoot Y))).image gapPrime := by
    intro n hn
    obtain ⟨h,h'⟩ := mem_sdiff.mp hn
    rcases mem_union.mp (sliceProducts_cover hz Y h) with hu|hi
    · exact mem_union_left _ hu
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
    exact mem_union_right _ (mem_image.mpr ⟨k,by
      by_contra hh
      exact h' (mem_image.mpr ⟨k,mem_sdiff.mpr ⟨hk,hh⟩,rfl⟩),rfl⟩)
  exact_mod_cast ((card_le_card hs).trans (card_union_le ..)).trans
    (Nat.add_le_add_left card_image_le _)

theorem main_of_critical_middle {B K : ℝ} (hb : 0 < B) (hk : 1 ≤ K) (hbk : 128*B ≤ K^2)
    (h : ∀ J : ℕ, 0 < J → ∃ᶠ Y : ℕ in atTop, DenseBand (criticalStart K Y) Y ∧
      400000*K*bandEnergy (Y^2) (criticalStart K Y) < Real.sqrt Y ∧
      ((sliceProducts (criticalStart K Y) Y).card:ℝ) <
        B*((cutMiss J (criticalStart K Y) Y).card:ℝ)) :
    {n : ℕ | 1 ≤ n ∧ a n = prime n ^ 2}.Infinite := by
  obtain ⟨J,hj,hc⟩ := bandCut_small (show 0 < 2*B by positivity)
  apply main_of_critical hk
  apply ((h J hj).and_eventually (hc.and (widthOK_top hk))).mono
  rintro Y ⟨⟨hd,he,ht⟩,hc,hw⟩
  refine ⟨?_,he⟩
  have hu : (2:ℝ)*Y ≤ ((unmadePairs (Y^2) (criticalStart K Y)).card:ℝ) := by
    apply le_of_mul_le_mul_left _ hb
    linarith only [ht,critical_products hw hd,hc _ hd,mul_le_mul_of_nonneg_right hbk
      (Nat.cast_nonneg (α:=ℝ) Y),mul_le_mul_of_nonneg_left (cutMiss_count hw.bounds.1 Y J) hb.le]
  exact_mod_cast hu
end OMA.A277312
open OMA.A277312 in
theorem OMA.solution : type_of% @OMA.S_oeis_a277312.main := by
  apply main_of_critical_middle (B:=4) (K:=24) (by norm_num) (by norm_num) (by norm_num)
