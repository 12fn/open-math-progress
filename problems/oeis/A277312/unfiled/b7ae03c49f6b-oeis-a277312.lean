import OMAStatements.S_oeis_a277312

-- Problem: A277312: Smallest k such that k - lambda(k) = prime(n), where lambda(k) = A002322(k).

namespace OMA.A277312

open ArithmeticFunction Finset Filter Topology OMA.S_oeis_a277312

lemma lam_prime {q : ℕ} (hq : q.Prime) (ho : q ≠ 2) :
    carmichael q = q - 1 := by
  simpa [Nat.totient_prime hq] using carmichael_pow_of_prime_ne_two 1 hq ho

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ab3c0e38b9ca5763f4f08210db83dd76c86b73a5/proofs/oeis-a346509.lean#L9-L101
lemma not_summable_prime_recip_mod {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) :
    ¬ Summable (fun n : ℕ => if n.Prime ∧ (n : ZMod q) = a then (1 : ℝ) / (n : ℝ) else 0) := by
  intro hs
  let f : ℕ → ℝ := fun n => if n.Prime ∧ (n : ZMod q) = a then (1 : ℝ) / (n : ℝ) else 0
  have hq_pos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  let ε : ℝ := (2 * (q.totient : ℝ))⁻¹
  have hε : 0 < ε := by positivity
  obtain ⟨N, hN⟩ := (hs.hasSum.tendsto_sum_nat.eventually (Ioi_mem_nhds (by linarith : ∑' n, f n - ε < ∑' n, f n))).exists
  have htail : ∑' n, f (n + N) < ε := by have := hs.sum_add_tsum_nat_add N; linarith
  have hnp_sum := ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div a
  let C_np : ℝ := ∑' n : ℕ, (if n.Prime then 0 else ArithmeticFunction.vonMangoldt.residueClass a n) / (n : ℝ)
  let B_N : ℝ := ∑ n ∈ Finset.range N, ArithmeticFunction.vonMangoldt.residueClass a n
  obtain ⟨C, hC⟩ := ArithmeticFunction.vonMangoldt.LSeries_residueClass_lower_bound ha
  have hbound : ∀ x ∈ Set.Ioc (1 : ℝ) 2, (q.totient : ℝ)⁻¹ / (x - 1) - C ≤ C_np + B_N + ε / (x - 1) := by
    intro x hx
    have hx1 : 1 < x := hx.1
    have hsum_all : Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt.residueClass a n / (n : ℝ) ^ x) :=
      LSeries.summable_real_of_abscissaOfAbsConv_lt <|
        (ArithmeticFunction.vonMangoldt.abscissaOfAbsConv_residueClass_le_one a).trans_lt (by exact_mod_cast hx1)
    let g_np : ℕ → ℝ := fun n => (if n.Prime then 0 else ArithmeticFunction.vonMangoldt.residueClass a n) / (n : ℝ) ^ x
    let g_p : ℕ → ℝ := fun n => (if n.Prime then ArithmeticFunction.vonMangoldt.residueClass a n else 0) / (n : ℝ) ^ x
    have hgnp_le : ∀ n, g_np n ≤ (if n.Prime then 0 else ArithmeticFunction.vonMangoldt.residueClass a n) / (n : ℝ) := by
      intro n; dsimp only [g_np]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · refine div_le_div_of_nonneg_left (by split_ifs; exact le_rfl; exact ArithmeticFunction.vonMangoldt.residueClass_nonneg a n) (by positivity) ?_
        simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1 : ℝ) ≤ n) hx1.le
    have hgnp_sum : Summable g_np := hnp_sum.of_nonneg_of_le (fun n => by
      dsimp only [g_np]; have := ArithmeticFunction.vonMangoldt.residueClass_nonneg a n; split_ifs <;> positivity) hgnp_le
    have hgp_sum : Summable g_p := hsum_all.of_nonneg_of_le
      (fun n => by dsimp only [g_p]; have := ArithmeticFunction.vonMangoldt.residueClass_nonneg a n; split_ifs <;> positivity)
      (fun n => div_le_div_of_nonneg_right (by split_ifs; exact le_rfl; exact ArithmeticFunction.vonMangoldt.residueClass_nonneg a n) (by positivity))
    have hsplit : ∑' n, ArithmeticFunction.vonMangoldt.residueClass a n / (n : ℝ) ^ x = (∑' n, g_np n) + (∑' n, g_p n) := by
      rw [← hgnp_sum.tsum_add hgp_sum]
      refine tsum_congr fun n => ?_
      dsimp only [g_np, g_p]; rw [← add_div]; split_ifs <;> simp
    have h1 : ∑' n, g_np n ≤ C_np := hgnp_sum.tsum_le_tsum hgnp_le hnp_sum
    have h2 : ∑' n, g_p n = (∑ n ∈ Finset.range N, g_p n) + ∑' n, g_p (n + N) := (hgp_sum.sum_add_tsum_nat_add N).symm
    have h2a : ∑ n ∈ Finset.range N, g_p n ≤ B_N := Finset.sum_le_sum fun n _ => by
      dsimp only [g_p]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [ArithmeticFunction.vonMangoldt.residueClass_apply_zero]
      · have hnn := ArithmeticFunction.vonMangoldt.residueClass_nonneg a n
        split_ifs
        · exact div_le_self hnn (Real.one_le_rpow (by exact_mod_cast hn) (by linarith))
        · rw [zero_div]; exact hnn
    have h2b_le : ∀ n, g_p (n + N) ≤ (x - 1)⁻¹ * f (n + N) := fun n => by
      dsimp only [g_p, f]
      by_cases hpr : (n + N).Prime
      · by_cases hmod : ((n + N : ℕ) : ZMod q) = a
        · rw [if_pos hpr, if_pos ⟨hpr, hmod⟩]
          have hrc : ArithmeticFunction.vonMangoldt.residueClass a (n + N) = Real.log (n + N : ℕ) := by
            simp [ArithmeticFunction.vonMangoldt.residueClass, hmod, ArithmeticFunction.vonMangoldt_apply_prime hpr]
          rw [hrc]
          have hm : (0 : ℝ) < (n + N : ℕ) := by exact_mod_cast hpr.pos
          have hlog : (x - 1) * Real.log (n + N : ℕ) ≤ ((n + N : ℕ) : ℝ) ^ (x - 1) := by
            rw [← Real.log_rpow hm]; linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hm (x - 1))]
          have hrpow : ((n + N : ℕ) : ℝ) ^ x = ((n + N : ℕ) : ℝ) ^ (x - 1) * ((n + N : ℕ) : ℝ) := by
            conv_lhs => rw [show x = (x - 1) + 1 by ring]
            rw [Real.rpow_add hm, Real.rpow_one]
          rw [hrpow, one_div, inv_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
          have : (((n + N : ℕ) : ℝ)⁻¹ * (((n + N : ℕ) : ℝ) ^ (x - 1) * ((n + N : ℕ) : ℝ))) = ((n + N : ℕ) : ℝ) ^ (x - 1) := by field_simp
          linarith
        · rw [if_pos hpr, if_neg (fun h => hmod h.2), mul_zero]
          have hrc : ArithmeticFunction.vonMangoldt.residueClass a (n + N) = 0 := by
            rw [ArithmeticFunction.vonMangoldt.residueClass, Set.indicator_of_notMem]; simpa using hmod
          rw [hrc, zero_div]
      · rw [if_neg hpr, if_neg (fun h => hpr h.1), zero_div, mul_zero]
    have h2b : ∑' n, g_p (n + N) ≤ ε / (x - 1) := by
      have hs_tail : Summable (fun n => f (n + N)) := (summable_nat_add_iff N).mpr hs
      have hgp_tail : Summable (fun n => g_p (n + N)) := (summable_nat_add_iff N).mpr hgp_sum
      calc ∑' n, g_p (n + N) ≤ ∑' n, (x - 1)⁻¹ * f (n + N) := hgp_tail.tsum_le_tsum h2b_le (hs_tail.mul_left _)
        _ = (x - 1)⁻¹ * ∑' n, f (n + N) := tsum_mul_left
        _ ≤ (x - 1)⁻¹ * ε := mul_le_mul_of_nonneg_left htail.le (by positivity)
        _ = ε / (x - 1) := by rw [div_eq_inv_mul]
    have hlow := hC hx
    linarith
  let K : ℝ := max 1 (C + C_np + B_N)
  have hK : 1 ≤ K := le_max_left _ _
  let x0 : ℝ := 1 + min 1 (ε / (2 * K))
  have hx0 : x0 ∈ Set.Ioc (1 : ℝ) 2 := ⟨by dsimp only [x0]; linarith [lt_min one_pos (show 0 < ε / (2 * K) by positivity)],
    by dsimp only [x0]; linarith [min_le_left (1 : ℝ) (ε / (2 * K))]⟩
  have hb := hbound x0 hx0
  have hsub : (q.totient : ℝ)⁻¹ - ε = ε := by dsimp only [ε]; field_simp; ring
  have hpos : 0 < x0 - 1 := sub_pos.mpr hx0.1
  have hle : x0 - 1 ≤ ε / (2 * K) := by rw [show x0 - 1 = min 1 (ε / (2 * K)) by dsimp only [x0]; ring]; exact min_le_right _ _
  have h1 : ε / (x0 - 1) ≤ K := by
    have : (q.totient : ℝ)⁻¹ / (x0 - 1) - ε / (x0 - 1) ≤ C + C_np + B_N := by linarith
    rw [← sub_div, hsub] at this
    exact this.trans (le_max_right _ _)
  have h2 : 2 * K ≤ ε / (x0 - 1) := (le_div_iff₀ hpos).mpr (by
    have := (le_div_iff₀ (show (0 : ℝ) < 2 * K by positivity)).mp hle; linarith)
  linarith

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

end OMA.A277312
namespace OMA.A277312
open ArithmeticFunction Finset Filter Real OMA.S_oeis_a277312

lemma lost_factor (s : Finset ℕ) (l : ℕ) (f : ℕ → ℕ)
    (h : ∀ q ∈ s, q % l = 1 → l ∣ f q) :
    l^((s.filter fun q => q % l = 1).card-1) * s.lcm f ∣ s.prod f := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have ht := ih (fun q hq => h q (mem_insert_of_mem hq))
    let c := (s.filter fun q => q % l = 1).card
    have hbase : (l^(c-1)*s.lcm f)*f p ∣ f p * s.prod f :=
      by rw [mul_comm]; exact Nat.mul_dvd_mul_left _ ht
    have hlcm : (insert p s).lcm f ∣ f p * s.lcm f := by
      rw [lcm_insert]
      exact Nat.lcm_dvd (dvd_mul_right ..) (dvd_mul_left ..)
    rw [prod_insert hp]
    apply dvd_trans _ hbase
    rw [mul_assoc, mul_comm (s.lcm f)]
    have hle := Nat.mul_dvd_mul_left (l^(c-1)) hlcm
    by_cases he : p%l = 1
    · rw [filter_insert,if_pos he,card_insert_of_notMem (by simp [hp]),Nat.add_sub_cancel]
      by_cases hz : c = 0
      · change l^c * _ ∣ _
        simpa only [hz,Nat.zero_sub] using hle
      have hdp := h p (mem_insert_self ..) he
      obtain ⟨q,hq⟩ := card_pos.mp (show 0 < c by omega)
      obtain ⟨hm,heq⟩ := mem_filter.mp hq
      have hd := (h q (mem_insert_of_mem hm) heq).trans (Finset.dvd_lcm (f := f) hm)
      have hg := Nat.dvd_gcd hdp hd
      have hv : l * (insert p s).lcm f ∣ f p * s.lcm f := by
        rw [lcm_insert,← Nat.gcd_mul_lcm (f p) (s.lcm f)]
        exact Nat.mul_dvd_mul_right hg _
      have hmul := Nat.mul_dvd_mul_left (l^(c-1)) hv
      rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ c)] at hmul
      exact hmul
    · rw [filter_insert,if_neg he]
      exact hle

def loss (S : Finset ℕ) (k : ℕ) := ∏ l ∈ S, l^(cnt l k - 1)

lemma sqfree_lcm {k : ℕ} (hs : Squarefree k) :
    carmichael k = k.primeFactors.lcm carmichael := by
  have hp : (k.primeFactors : Set ℕ).Pairwise (Function.onFun Nat.Coprime id) :=
    fun _ hi _ hj he => (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hi)
      (Nat.prime_of_mem_primeFactors hj)).mpr he
  simpa [Nat.prod_primeFactors_of_squarefree hs] using carmichael_finsetProd hp

lemma loss_le {k : ℕ} (hs : Squarefree k) (ho : Odd k) {S : Finset ℕ}
    (hS : ∀ l ∈ S, Nat.Prime l) : loss S k * carmichael k ≤ k := by
  have hpr (q : ℕ) (hq : q ∈ k.primeFactors) :
      carmichael q = q-1 := by
    apply lam_prime (Nat.prime_of_mem_primeFactors hq)
    rintro rfl
    have := Nat.dvd_of_mem_primeFactors hq
    rw [Nat.odd_iff] at ho
    omega
  have hprod : 0 < ∏ q ∈ k.primeFactors, carmichael q :=
    prod_pos fun q hq => lam_pos (Nat.prime_of_mem_primeFactors hq).pos
  have hp := lam_pos (Nat.pos_of_ne_zero hs.ne_zero)
  rw [sqfree_lcm hs] at hp ⊢
  obtain ⟨d,hd⟩ := k.primeFactors.lcm_dvd_prod carmichael
  have hl : loss S k ∣ d := by
    have hcop : (S : Set ℕ).Pairwise (Function.onFun Nat.Coprime
        (fun l => l^(cnt l k - 1))) :=
      fun i hi j hj he => ((Nat.coprime_primes (hS i hi) (hS j hj)).mpr he).pow _ _
    rw [loss, ← Finset.lcm_eq_prod hcop]
    apply Finset.lcm_dvd
    intro l hl
    apply (Nat.mul_dvd_mul_iff_left hp).mp
    rw [← hd, mul_comm]
    apply lost_factor
    intro q hq he
    rw [hpr q hq,← Nat.modEq_iff_dvd' (Nat.prime_of_mem_primeFactors hq).one_lt.le]
    exact (show q ≡ 1 [MOD l] from he.trans (Nat.mod_eq_of_lt (hS l hl).one_lt).symm).symm
  have hu : loss S k * k.primeFactors.lcm carmichael ∣ ∏ q ∈ k.primeFactors, carmichael q :=
    by rw [hd,mul_comm]; exact Nat.mul_dvd_mul_left _ hl
  refine (Nat.le_of_dvd hprod hu).trans ?_
  calc
    _ ≤ ∏ q ∈ k.primeFactors, q := prod_le_prod' fun q hq => by rw [hpr q hq]; omega
    _ = _ := Nat.prod_primeFactors_of_squarefree hs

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

lemma W_mono {x y : ℕ} (hx : 1 ≤ x) (hy : x ≤ y) : W x ≤ W y := by
  have hl : 0 ≤ Real.log x := Real.log_nonneg (by exact_mod_cast hx)
  unfold W
  gcongr

lemma divs_mono {X Y m : ℕ} (hy : Y ≤ X) : divs Y m ⊆ divs X m := by
  intro g hg
  obtain ⟨hd,hh⟩ := mem_filter.mp hg
  exact mem_filter.mpr ⟨hd,hh.trans hy⟩

end OMA.A277312
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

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
open OMA.TotientPrimePairs Finset Real Nat ArithmeticFunction

def exactInputs (N V g b m L : ℕ) := (range N).filter fun t =>
  Nat.gcd L (g*t) = g ∧ V < g*t+1 ∧ (g*t+1).Prime ∧ V < b*t+m ∧ (b*t+m).Prime

end OMA.A277312
namespace OMA.A277312
open OMA.TotientPrimePairs Finset Real ArithmeticFunction

structure Cyclic (m : ℕ) : Prop where
  sq : Squarefree m
  cop : m.Coprime (carmichael m)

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

end OMA.A277312
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

lemma sqrt_top : Tendsto Nat.sqrt atTop atTop :=
  tendsto_atTop.2 fun n => (eventually_ge_atTop (n*n)).mono fun _ h => Nat.le_sqrt.mpr h

end OMA.A277312
namespace OMA.A277312
open OMA.TotientPrimePairs Finset Filter Real ArithmeticFunction

noncomputable def fee (A : Finset ℕ) :=
  ∏ p ∈ A, (primeEulerFactor p)⁻¹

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

def rowK (X V m g : ℕ) : Finset ℕ :=
  (exactInputs (X/(m*g)+1) V g (g*m-carmichael m) m (carmichael m)).image
    fun t => m*(g*t+1)

lemma rowK_mem {p k X V : ℕ} (hV : 2 ≤ V) (hp : p.Prime) (hpV : V < p)
    (hpk : p < k) (hX : k ≤ X) (hs : Squarefree k)
    (he : k - carmichael k = p) (hn : ¬ k.Prime)
    (hqex : ∃ q ∈ k.primeFactors, V^1000 < q) :
    ∃ m ∈ Icc 3 (X / V^1000), Squarefree m ∧
      ∃ q, q.Prime ∧ k=m*q ∧ q = k.primeFactors.sup id ∧ ∃ g ∈ divs X m, g = Nat.gcd (carmichael m) (q-1) ∧
        2 ∣ g ∧ k ∈ rowK X V m g := by
  obtain ⟨m,hm,hms,q,hq,hk,hmax,g,hg,hgd,hvq,t,ht,ht',hpt⟩ :=
    row_data hV hp hpV hpk hX hs he hn hqex
  have h2 : 2 ∣ g := by
    rw [hgd]
    exact Nat.dvd_gcd (lam_even (mem_Icc.mp hm).1)
      (by have := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega)); omega)
  refine ⟨m,hm,hms,q,hq,hk,hmax,g,hg,hgd,h2,mem_image.mpr
    ⟨t,mem_filter.mpr ⟨ht,?_⟩,by rw [ht',hk]⟩⟩
  rw [ht',hpt,show g*t=q-1 by omega]
  exact ⟨hgd.symm,hvq,hq,hpV,hp⟩

lemma rowK_card {X V m g : ℕ} (hm : 2 < m) (hd : g ∈ divs X m) :
    (rowK X V m g).card ≤ (row X V m g).card := by
  let b := g*m - carmichael m
  let S := exactInputs (X/(m*g)+1) V g b m (carmichael m)
  have hb : 0 < b := by
    have hg := Nat.pos_of_mem_divisors (mem_filter.mp hd).1
    have := Nat.le_mul_of_pos_left m hg
    have := lam_lt (show 1 < m by omega)
    unfold b; omega
  have hi : Set.InjOn (fun t => b*t+m) (S : Set ℕ) :=
    fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hb (Nat.add_right_cancel he)
  refine card_image_le.trans ((card_image_of_injOn hi).symm.le.trans (card_le_card ?_))
  intro p hp
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hp
  obtain ⟨hrt,_,hvq,hq,hvp,hp⟩ := mem_filter.mp ht
  exact mem_image.mpr ⟨t,mem_filter.mpr ⟨hrt,(coprime_big hq hvq).mul_right
    (coprime_big hp hvp)⟩,rfl⟩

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

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

def apPrimes (X d : ℕ) := (Nat.primesLE X).filter (fun q => d ∣ q-1)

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

open OMA.TotientPrimePairs Nat
open scoped ArithmeticFunction.omega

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
noncomputable def recip12 (p : ℕ) := 1/(p:ℝ)

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma sizeR_two (R : ℕ) : 2 ≤ sizeR R :=
  (level_ge R).trans (Nat.le_self_pow (by unfold exponentR; omega) _)

lemma sizeR_log_large (R : ℕ) : 16 ≤ Real.log (sizeR R) := by
  simpa only [show (2:ℝ)^4 = 16 by norm_num] using (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2)
    (by omega : 4 ≤ 4*(R+1))).trans (log_size_low R)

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

lemma chiPLog_bound (hχ : χ ≠ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 2 ≤ N → ‖chiPLog χ N‖ ≤ C := by
  let C := (∑' n : ℕ, primeErr n) + ((∑' n : ℕ, primeErr n) + chiBound χ)
  refine ⟨|C|,abs_nonneg _,?_⟩
  intro N hn
  refine le_trans ?_ (le_abs_self _)
  refine (norm_le_norm_sub_add _ (chiPrime χ N)).trans (add_le_add ?_ (chiPrime_bound hχ hn))
  rw [chiPLog,chiPrime,←sum_sub_distrib]
  refine (norm_sum_le ..).trans (le_trans ?_ (primeErr_summable.sum_le_tsum (Nat.primesLE N)
    (fun _ _ => primeErr_nn _)))
  apply sum_le_sum
  intro p hp
  have hpr := (Nat.mem_primesLE.mp hp).2
  rw [←sub_mul,←Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm,
    primeErr,if_pos hpr,zero_div,add_zero]
  exact (mul_le_of_le_one_right (abs_nonneg _) (χ.norm_le_one _)).trans (share_abs hpr)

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

open scoped Topology
open DirichletCharacter
variable {D : ℕ} [NeZero D] {χ : DirichletCharacter ℂ D}

lemma log_abel {H r : ℕ → ℂ} {C : ℝ}
    (h : ∀ n : ℕ, 2 ≤ n → ‖H n‖ ≤ C)
    (hs : ∀ n : ℕ, H (n+1) - H n = (r (n+1) - r n) * (Real.log (n+1:ℕ):ℂ)) :
    ∃ B : ℝ, ∀ n : ℕ, 2 ≤ n → ‖r n‖ ≤ B := by
  let u (n : ℕ) := r n * (Real.log n:ℂ) - H n
  let B := (‖u 2‖ + C) / Real.log (2:ℕ)
  have he (n : ℕ) (hn : 2 ≤ n) (hh : ‖u n‖ + C ≤ B * Real.log n) : ‖r n‖ ≤ B := by
    have hl := Real.log_pos (by exact_mod_cast hn : (1:ℝ)<n)
    apply le_of_mul_le_mul_right _ hl
    refine le_trans ?_ ((add_le_add le_rfl (h n hn)).trans hh)
    have hx := norm_le_norm_sub_add (r n * (Real.log n:ℂ)) (H n)
    rwa [norm_mul,Complex.norm_real,Real.norm_of_nonneg hl.le] at hx
  refine ⟨B,fun n hn => he n hn ?_⟩
  induction n, hn using Nat.le_induction with
  | base =>
    have hl : 0 < Real.log (2:ℕ) := Real.log_pos (by norm_num)
    unfold B
    rw [div_mul_cancel₀ _ hl.ne']
  | succ n hn ih =>
    have hh : u (n+1) = u n + r n * (↑(Real.log (n+1:ℕ) - Real.log n:ℝ):ℂ) := by
      unfold u
      rw [Complex.ofReal_sub]
      linear_combination -(hs n)
    have h1 := sub_nonneg.mpr (log_nat_step n)
    have h2 := mul_le_mul_of_nonneg_right (he n hn ih) h1
    have h3 := norm_add_le (u n) (r n * (↑(Real.log (n+1:ℕ) - Real.log n:ℝ):ℂ))
    rw [←hh,norm_mul,Complex.norm_real,Real.norm_of_nonneg h1] at h3
    linarith only [ih,h2,h3]

lemma chiRec_bounded (hχ : χ ≠ 1) : ∃ B : ℝ, ∀ n : ℕ, 2 ≤ n → ‖chiRec χ n‖ ≤ B := by
  obtain ⟨C,_,h⟩ := chiPLog_bound hχ
  exact log_abel h (chiRec_step χ)
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma chiRec_total (D : ℕ) [NeZero D] (N : ℕ) :
    (∑ χ : DirichletCharacter ℂ D, chiRec χ N) =
      (D.totient:ℂ) * ↑(∑ p ∈ apPrimes N D, recip12 p) := by
  classical
  unfold chiRec apPrimes
  rw [sum_comm,Complex.ofReal_sum,mul_sum,sum_filter]
  apply sum_congr rfl
  intro p hp
  have h := (Nat.mem_primesLE.mp hp).2
  have he : (p : ZMod D) = 1 ↔ D ∣ p-1 := by
    rw [← Nat.modEq_iff_dvd' h.one_lt.le,← ZMod.natCast_eq_natCast_iff]
    simp [eq_comm]
  rw [←mul_sum,DirichletCharacter.sum_characters_eq]
  simp only [he]
  split <;> ring

lemma chiRec_principal (D : ℕ) [NeZero D] (N : ℕ) :
    |(chiRec (1 : DirichletCharacter ℂ D) N).re - mass (Nat.primesLE N)| ≤
      mass (Nat.primesLE D) := by
  let ψ := (1 : DirichletCharacter ℂ D)
  let S := (Nat.primesLE N).filter fun p => p.Coprime D
  have he : (chiRec ψ N).re = mass S := by
    unfold S
    rw [chiRec,Complex.re_sum,mass,sum_filter]
    apply sum_congr rfl
    intro p hp
    by_cases hc : p.Coprime D
    · have hu : ψ p = 1 := MulChar.one_apply ((ZMod.isUnit_iff_coprime p D).mpr hc)
      rw [hu,mul_one,Complex.ofReal_re,if_pos hc]; rfl
    have hu : ¬IsUnit (p:ZMod D) := mt (ZMod.isUnit_iff_coprime p D).mp hc
    rw [ψ.map_nonunit hu,mul_zero,if_neg hc]; rfl
  have hs : Nat.primesLE N ⊆ S ∪ Nat.primesLE D := by
    intro p hp
    by_cases hc : p.Coprime D
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,hc⟩)
    have hpr := (Nat.mem_primesLE.mp hp).2
    have hd := of_not_not (mt hpr.coprime_iff_not_dvd.mpr hc)
    exact mem_union_right _ (Nat.mem_primesLE.mpr ⟨Nat.le_of_dvd (NeZero.pos D) hd,hpr⟩)
  have ht := (mass_mono hs).trans (mass_union_le _ _)
  change |(chiRec ψ N).re - _| ≤ _
  rw [he,abs_of_nonpos (sub_nonpos.mpr (mass_mono (filter_subset _ _)))]
  linarith

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma fixed_mass {d : ℕ} (hd : 0 < d) :
    ∃ B : ℝ, ∀ N : ℕ, 2 ≤ N →
      |(d.totient:ℝ) * mass (apPrimes N d) - mass (Nat.primesLE N)| ≤ B := by
  classical
  letI : NeZero d := ⟨hd.ne'⟩
  let T := univ.erase (1 : DirichletCharacter ℂ d)
  have h : ∀ χ ∈ T, ∃ B : ℝ, ∀ n : ℕ, 2 ≤ n → ‖chiRec χ n‖ ≤ B :=
    fun χ hχ => chiRec_bounded (mem_erase.mp hχ).1
  choose! F hF using h
  refine ⟨mass (Nat.primesLE d) + ∑ χ ∈ T, F χ,?_⟩
  intro N hn
  have ht := congrArg Complex.re (chiRec_total d N)
  rw [Complex.re_sum,←add_sum_erase _ _ (mem_univ (1 : DirichletCharacter ℂ d)),
    ←Complex.ofReal_natCast,←Complex.ofReal_mul,Complex.ofReal_re] at ht
  have he : (d.totient:ℝ) * mass (apPrimes N d) - mass (Nat.primesLE N) =
      ((chiRec (1 : DirichletCharacter ℂ d) N).re - mass (Nat.primesLE N)) +
      ∑ χ ∈ T, (chiRec χ N).re := by
    change _ * (∑ p ∈ apPrimes N d, recip12 p) - _ = _
    rw [←ht]; unfold T; ring
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add (chiRec_principal d N)
    ((abs_sum_le_sum_abs ..).trans (sum_le_sum fun χ hχ =>
      (Complex.abs_re_le_norm _).trans (hF χ hχ N hn))))
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

open OMA.TotientPrimePairs
noncomputable def cutRate (S : Finset ℕ) := ∏ l ∈ S, primeEulerFactor l
noncomputable def cut (S : Finset ℕ) (p : ℕ) :=
  ∏ l ∈ S, if l ∣ p-1 then (l:ℝ)⁻¹ else 1
noncomputable def cutMass (S : Finset ℕ) (N d : ℕ) :=
  ∑ p ∈ apPrimes N d, cut S p / p

lemma cut_nn (S : Finset ℕ) (p : ℕ) : 0 ≤ cut S p := by
  apply prod_nonneg
  intro l _
  split <;> positivity

lemma cutMass_insert {S : Finset ℕ} {l d : ℕ} (hl : l ∉ S) (hc : d.Coprime l) (N : ℕ) :
    cutMass (insert l S) N d = cutMass S N d - primeEulerFactor l * cutMass S N (d*l) := by
  have he : (apPrimes N d).filter (fun p => l ∣ p-1) = apPrimes N (d*l) := by
    ext q
    simp only [apPrimes,mem_filter,and_assoc]
    exact and_congr_right fun _ => ⟨fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2,
      fun h => ⟨dvd_of_mul_right_dvd h,dvd_of_mul_left_dvd h⟩⟩
  rw [cutMass,cutMass,cutMass,←he,mul_sum,sum_filter,←sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [cut,prod_insert hl,cut,primeEulerFactor]
  split <;> ring

noncomputable def cutDiff (S : Finset ℕ) (N d : ℕ) :=
  (d.totient:ℝ) * cutMass S N d - cutRate S * mass (Nat.primesLE N)
lemma cutDiff_insert {S : Finset ℕ} {l d : ℕ} (hl : l ∉ S) (hp : l.Prime)
    (hc : d.Coprime l) (N : ℕ) :
    cutDiff (insert l S) N d = cutDiff S N d - cutDiff S N (d*l) / l := by
  have hl0 := hp.pos
  rw [cutDiff,cutDiff,cutDiff,cutMass_insert hl hc,cutRate,prod_insert hl,cutRate,
    primeEulerFactor,Nat.totient_mul hc,Nat.totient_prime hp,Nat.cast_mul,Nat.cast_sub hp.one_lt.le,
    Nat.cast_one]
  field_simp
  ring
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

open OMA.TotientPrimePairs

lemma cutDiff_bounded (S : Finset ℕ) (hs : ∀ l ∈ S, Nat.Prime l) {d : ℕ} (hd : 0 < d)
    (hc : ∀ l ∈ S, d.Coprime l) :
    ∃ B : ℝ, ∀ N : ℕ, 2 ≤ N → |cutDiff S N d| ≤ B := by
  induction S using Finset.induction_on generalizing d with
  | empty => simpa only [cutDiff,cutRate,cutMass,cut,prod_empty,one_mul,mass] using fixed_mass hd
  | @insert l S hl ih =>
    have hp := hs l (mem_insert_self ..)
    have ht : ∀ r ∈ S, Nat.Prime r := fun r hr => hs r (mem_insert_of_mem hr)
    have hdl := hc l (mem_insert_self ..)
    have hdp : ∀ r ∈ S, d.Coprime r := fun r hr => hc r (mem_insert_of_mem hr)
    have hcl (r : ℕ) (hr : r ∈ S) : (d*l).Coprime r := by
      refine (hdp r hr).mul_left (hp.coprime_iff_not_dvd.mpr fun hdiv => hl ?_)
      exact ((Nat.prime_dvd_prime_iff_eq hp (ht r hr)).mp hdiv).symm ▸ hr
    obtain ⟨B,hB⟩ := ih ht hd hdp
    obtain ⟨C,hC⟩ := ih ht (Nat.mul_pos hd hp.pos) hcl
    refine ⟨B+C/l,fun N hn => ?_⟩
    rw [cutDiff_insert hl hp hdl]
    refine (abs_sub _ _).trans (add_le_add (hB N hn) ?_)
    rw [abs_div,Nat.abs_cast]
    exact div_le_div_of_nonneg_right (hC N hn) (Nat.cast_nonneg _)

lemma cutRate_pos {S : Finset ℕ} (hs : ∀ l ∈ S, Nat.Prime l) : 0 < cutRate S :=
  prod_pos fun l hl => (primeEulerFactor_bounds (hs l hl)).1

lemma cutRate_small {δ : ℝ} (hδ : 0 < δ) :
    ∃ S : Finset ℕ, (∀ l ∈ S, Nat.Prime l) ∧ cutRate S ≤ δ := by
  obtain ⟨X,hx⟩ := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (eventually_ge_atTop (1/δ)) |>.exists
  change 1/δ ≤ Real.log X at hx
  have hs (l : ℕ) (hl : l ∈ Nat.primesLE X) := (Nat.mem_primesLE.mp hl).2
  refine ⟨_,hs,?_⟩
  have hh := hx.trans (primeEulerProduct_ge X)
  rw [prod_inv_distrib,←one_div] at hh
  exact (one_div_le_one_div hδ (cutRate_pos hs)).mp hh
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma cut_sum {S : Finset ℕ} (hs : ∀ l ∈ S, Nat.Prime l) {δ : ℝ} (hd : cutRate S ≤ δ) :
    ∃ B : ℝ, ∀ N : ℕ, 2 ≤ N → 1 ≤ Real.log N →
      ∑ p ∈ Nat.primesLE N, cut S p / p ≤ B + Real.log (Real.log N) * δ := by
  obtain ⟨C,hC⟩ := cutDiff_bounded S hs Nat.one_pos (fun l _ => Nat.coprime_one_left _)
  refine ⟨C+7*δ,fun N hn hl => ?_⟩
  have h := (abs_le.mp (hC N hn)).2
  simp only [cutDiff,cutMass,Nat.totient_one,Nat.cast_one,one_mul,apPrimes,one_dvd,
    filter_true] at h
  have hh := Real.log_le_log (by linarith : 0 < 1+Real.log N)
    (by linarith : 1+Real.log N ≤ 2*Real.log N)
  rw [Real.log_mul (by norm_num) (by linarith)] at hh
  have hN : mass (Nat.primesLE N) ≤ Real.log (Real.log N)+7 := by
    unfold mass
    linarith only [hh,prime_mass_upper hn,Real.log_two_lt_d9]
  have hh' := mul_le_mul hd hN (mass_nonneg _) ((cutRate_pos hs).le.trans hd)
  linarith only [h,hh']

lemma cut_product {S : Finset ℕ} (hs : ∀ l ∈ S, Nat.Prime l) {δ : ℝ} (hd : cutRate S ≤ δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → 1 ≤ Real.log N →
      (∏ p ∈ Nat.primesLE N, (1 + cut S p / p)) ≤ C * (Real.log N)^δ := by
  obtain ⟨B,hB⟩ := cut_sum hs hd
  refine ⟨Real.exp B,Real.exp_pos _,fun N hn hl => ?_⟩
  refine le_trans ?_ ((Real.exp_le_exp.mpr (hB N hn hl)).trans_eq ?_)
  · rw [Real.exp_sum]
    apply Finset.prod_le_prod
    · intro p _
      exact add_nonneg zero_le_one (div_nonneg (cut_nn _ _) (Nat.cast_nonneg _))
    intro p _
    rw [add_comm]
    exact Real.add_one_le_exp _
  rw [Real.exp_add,Real.rpow_def_of_pos (by linarith : 0 < Real.log N)]
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

def cutScale (S : Finset ℕ) (m : ℕ) := ∏ l ∈ S, l ^ cnt l m
lemma cutScale_pos {S : Finset ℕ} (hs : ∀ l ∈ S, Nat.Prime l) (m : ℕ) :
    0 < cutScale S m := prod_pos fun l hl => pow_pos (hs l hl).pos _

lemma cutScale_le {S : Finset ℕ} (hs : ∀ l ∈ S, Nat.Prime l) (m : ℕ) :
    cutScale S m ≤ (∏ l ∈ S, l) * loss S m := by
  unfold loss cutScale
  rw [←prod_mul_distrib]
  apply prod_le_prod'
  intro l hl
  rw [←pow_succ']
  exact Nat.pow_le_pow_right (hs l hl).pos (by omega)

lemma cutScale_eq {S : Finset ℕ} (hs : ∀ l ∈ S, Nat.Prime l) (m : ℕ) :
    ∏ p ∈ m.primeFactors, cut S p = (cutScale S m:ℝ)⁻¹ := by
  unfold cut cutScale
  rw [Finset.prod_comm,Nat.cast_prod,←prod_inv_distrib]
  apply prod_congr rfl
  intro l hl
  have he : m.primeFactors.filter (fun p => l ∣ p-1) =
      m.primeFactors.filter (fun p => p%l=1) := by
    ext p
    rw [mem_filter,mem_filter]
    refine and_congr_right fun hp => ?_
    rw [← Nat.modEq_iff_dvd' (Nat.prime_of_mem_primeFactors hp).one_lt.le,Nat.ModEq,
      Nat.mod_eq_of_lt (hs l hl).one_lt,eq_comm]
  rw [←prod_filter,he,prod_const,Nat.cast_pow,inv_pow]
  rfl

noncomputable def relGap (m : ℕ) := (carmichael m:ℝ) / m
lemma relGap_nn (m : ℕ) : 0 ≤ relGap m := by unfold relGap; positivity

lemma relGap_le {m : ℕ} (hm : 0 < m) : relGap m ≤ 1 :=
  div_le_one_of_le₀ (Nat.cast_le.mpr (lam_le_self hm)) (Nat.cast_nonneg _)

lemma relGap_cut {S : Finset ℕ} (hs : ∀ l ∈ S, Nat.Prime l) {m : ℕ}
    (hm : Squarefree m) (ho : Odd m) :
    relGap m ≤ (↑(∏ l ∈ S, l):ℝ) * ∏ p ∈ m.primeFactors, cut S p := by
  have h := Nat.mul_le_mul_right (carmichael m) (cutScale_le hs m)
  rw [mul_assoc] at h
  have hh := h.trans (Nat.mul_le_mul_left _ (loss_le hm ho hs))
  have hm0 := Nat.pos_of_ne_zero hm.ne_zero
  have hp := cutScale_pos hs m
  rw [relGap,cutScale_eq hs,←div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity),mul_comm]
  exact_mod_cast hh
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

def PrimeHit (k : ℕ) := Cyclic k ∧ (gapPrime k).Prime ∧ 2 < gapPrime k
open scoped Classical in
noncomputable def primeHits (Y : ℕ) := (Icc 1 Y).filter PrimeHit

lemma PrimeHit.shape {k : ℕ} (h : PrimeHit k) :
    gapPrime k < k ∧ Odd k ∧ Squarefree k ∧ ¬ k.Prime ∧ k < 2*gapPrime k := by
  obtain ⟨hc,hp,h2⟩ := h
  have hp' := Nat.odd_iff.mp (hp.odd_of_ne_two h2.ne')
  unfold gapPrime at hp' h2 ⊢
  have hk : 2 < k := by omega
  have hl := lam_pos (by omega : 0 < k)
  have he := lam_even hk
  have ho : Odd k := Nat.odd_iff.mpr (by omega)
  have hn : ¬ k.Prime := by intro h; rw [lam_prime h hk.ne'] at h2; omega
  have ht := two_lam_lt hk ho hc.sq hn
  exact ⟨by omega,ho,hc.sq,hn,by omega⟩

lemma relGap_factor {m q : ℕ} (hs : Squarefree (m*q)) :
    relGap (m*q) ≤ relGap m := by
  have hm := Nat.pos_of_ne_zero hs.of_mul_left.ne_zero
  have hq := Nat.pos_of_ne_zero hs.of_mul_right.ne_zero
  have h : carmichael (m*q) ≤ carmichael m * q := by
    rw [carmichael_mul (Nat.coprime_of_squarefree_mul hs)]
    exact (Nat.le_of_dvd (Nat.mul_pos (lam_pos hm) (lam_pos hq)) (Nat.lcm_dvd_mul ..)).trans
      (Nat.mul_le_mul_left _ (lam_le_self hq))
  rw [relGap,relGap,Nat.cast_mul,mul_comm (m:ℝ),div_mul_eq_div_div]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr (by exact_mod_cast h))
    (Nat.cast_nonneg _)

open scoped Classical in
noncomputable def gapCofactors (Y V : ℕ) :=
  (Icc 3 (Y/V^1000)).filter (fun m => Squarefree m ∧ Odd m)
noncomputable def gapFiber (Y V m : ℕ) :=
  ((divs Y m).biUnion (rowK Y V m)).filter fun k => relGap k ≤ relGap m
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma gapCover (Y : ℕ) {V : ℕ} (hv : 2 ≤ V) :
    primeHits Y ⊆ smoothSet Y (V^1000) ∪ (gapCofactors Y V).biUnion (gapFiber Y V) := by
  classical
  intro k hk
  obtain ⟨hk,hp⟩ := mem_filter.mp hk
  obtain ⟨hl,ho,hs,hn,h2⟩ := PrimeHit.shape hp
  by_cases hh : ∃ q ∈ k.primeFactors, V^1000 < q
  · have hV : V < gapPrime k := by
      obtain ⟨q,hq,hqV⟩ := hh
      have hu := Nat.le_of_mem_primeFactors hq
      have ht : 2*V ≤ V^1000 := (show 2*V ≤ V^2 by rw [sq]; gcongr).trans
        (Nat.pow_le_pow_right (by omega) (by decide))
      omega
    obtain ⟨m,hm,hms,q,hq,hkq,hmax,g,hg,hge,hd,hmk⟩ :=
      rowK_mem hv hp.2.1 hV hl (mem_Icc.mp hk).2 hs rfl hn hh
    have hom := (Nat.odd_mul.mp (hkq ▸ ho : Odd (m*q))).1
    have hrel : relGap k ≤ relGap m := by rw [hkq]; rw [hkq] at hs; exact relGap_factor hs
    exact mem_union_right _ (mem_biUnion.mpr ⟨m,mem_filter.mpr ⟨hm,hms,hom⟩,
      mem_filter.mpr ⟨mem_biUnion.mpr ⟨g,hg,hmk⟩,hrel⟩⟩)
  push Not at hh
  exact mem_union_left _ (mem_filter.mpr ⟨hk,hs,fun q hq =>
    Nat.mem_primesLE.mpr ⟨hh q hq,Nat.prime_of_mem_primeFactors hq⟩⟩)

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma block_smooth : ∀ᶠ R : ℕ in atTop, ∀ Y : ℕ, sizeR (R-1) ≤ Y → Y ≤ sizeR R →
    ((smoothSet Y (levelR R ^ 1000)).card:ℝ) ≤ Y / (Real.log (sizeR R))^2 := by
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

lemma W_fraction {δ C : ℝ} (hd : 0 < δ) (hc : 0 < C) :
    ∀ᶠ X : ℕ in atTop, C * W X ^ 5 ≤ (Real.log X / 32)^δ := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / δ)
  have hn0 : 0 < n := Nat.cast_pos (α:=ℝ) |>.mp ((by positivity : (0:ℝ) < 1/δ).trans hn)
  have ht : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [W_eventual (5*n) (show 0 < 32 * C^n by positivity),
    ht.eventually (eventually_ge_atTop 32)] with X hx h
  have h1 : 1 ≤ Real.log X / 32 := by linarith
  apply le_of_pow_le_pow_left₀ hn0.ne' (by positivity)
  rw [mul_pow,←pow_mul,←Real.rpow_mul_natCast]
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le h1
    (show 1 ≤ δ*n by linarith [(div_lt_iff₀ hd).mp hn]))
  rw [Real.rpow_one]
  all_goals linarith
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma enclosing_block (P : ℕ → Prop) (h : ∀ᶠ R in atTop, ∀ Y : ℕ,
    sizeR (R-1) ≤ Y → Y ≤ sizeR R → P Y) : ∀ᶠ Y in atTop, P Y := by
  have ht : Tendsto (fun Y : ℕ => (Y+1)/2) atTop atTop := by
    refine tendsto_atTop.2 fun n => ?_
    filter_upwards [eventually_ge_atTop (2*n)] with Y hy
    omega
  have hh := scale_top.comp ht
  filter_upwards [hh.eventually h,hh.eventually (eventually_ge_atTop 1)] with Y hy hr
  have := scale_lt (rfl : scale ((Y+1)/2) = _) hr
  have := scale_le ((Y+1)/2)
  simp only [Function.comp_apply] at hy
  exact hy _ (by omega) (by omega)

lemma gap_block {δ C : ℝ} (hd : 0 < δ) (hc : 0 < C) :
    ∀ᶠ R in atTop, ∀ Y : ℕ, sizeR (R-1) ≤ Y → Y ≤ sizeR R →
    4 * C * (exponentR R:ℝ)^2 * W Y ^ 3 ≤ (Real.log Y)^δ := by
  filter_upwards [eventually_ge_atTop 1,size_tendsto.eventually
    (W_fraction hd (show 0 < 4*C by positivity))] with R hr hw Y hl hu
  have hb := block_lower hr
  have hv := level_ge R
  have hy : 1 ≤ Y := by omega
  have he := exponent_le_W R
  have hp := W_pos hy
  have hw' := W_mono hy hu
  have hh := (adjacent_log hr).trans (mul_le_mul_of_nonneg_left
    (Real.log_le_log (by exact_mod_cast (show 0 < sizeR (R-1) by omega))
      (by exact_mod_cast hl : (sizeR (R-1):ℝ) ≤ Y)) (by norm_num))
  have hx : 0 ≤ Real.log (sizeR R) := Real.log_nonneg (by exact_mod_cast (hy.trans hu))
  refine le_trans ?_ (hw.trans (Real.rpow_le_rpow (by positivity)
    (show Real.log (sizeR R)/32 ≤ Real.log Y by linarith) hd.le))
  calc
    _ ≤ 4*C * W (sizeR R)^2 * W (sizeR R)^3 := by gcongr
    _ = _ := by ring
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma gap_numeric {Y L H T E W V C M S A δ : ℝ}
    (hy : 0 ≤ Y) (hl : 1 ≤ L) (hh : L ≤ H) (hv : H ≤ V) (ht : 0 < T) (he : H = E*T)
    (hC : 0 < C) (hw : 0 ≤ W) (hd : 0 < δ) (hm : M ≤ C * L^(δ/2)) (hc : 4*C*E^2*W^3 ≤ L^(δ/2))
    (hs : S ≤ Y/H^2) (ha : A ≤ S + (4*Y*W^3*M/T^2 + Y/V^10)) :
    A * L^2 ≤ 3 * Y * L^δ := by
  have hl' : 0 < L := by linarith
  have hh' := hl'.trans_le hh
  have hv' := hh'.trans_le hv
  have h1 : 1 ≤ L^δ := Real.one_le_rpow hl hd.le
  have h2 : S * L^2 ≤ Y * L^δ := by
    refine le_trans (mul_le_mul_of_nonneg_right hs (by positivity)) ?_
    refine le_trans ?_ (le_mul_of_one_le_right hy h1)
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    gcongr
  have h3 : Y/V^10 * L^2 ≤ Y * L^δ := by
    refine le_trans ?_ (le_mul_of_one_le_right hy h1)
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hl'.le (hh.trans hv) 2).trans
      (pow_le_pow_right₀ (hl.trans (hh.trans hv)) (by decide))) hy
  have h4 : 4*Y*W^3*M/T^2 * L^2 ≤ Y * L^δ := by
    have ht' : 0 < E := pos_of_mul_pos_left (he ▸ hh' : 0 < E*T) ht.le
    calc
      _ ≤ 4*Y*W^3*(C * L^(δ/2))/T^2 * L^2 := by gcongr
      _ ≤ 4*Y*W^3*(C * L^(δ/2))/T^2 * H^2 := by
        gcongr
      _ = Y*(4*C*E^2*W^3)*L^(δ/2) := by rw [he]; field_simp
      _ ≤ Y*L^(δ/2)*L^(δ/2) := by gcongr
      _ = Y*L^δ := by rw [mul_assoc,←Real.rpow_add hl',show δ/2 + δ/2 = δ by ring]
  linarith only [h2,h3,h4,mul_le_mul_of_nonneg_right ha (sq_nonneg L)]
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma poly_dyadic (C k : ℕ) : ∀ᶠ R : ℕ in atTop, C*R^k ≤ 2^R := by
  have h := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) k
    (by norm_num : (1:ℝ) < 2)).const_mul_left (C:ℝ)
  filter_upwards [h.bound (by norm_num : (0:ℝ) < 1)] with R hR
  rw [Real.norm_eq_abs,Real.norm_eq_abs,one_mul,abs_of_pos (by positivity : (0:ℝ) < 2^R)] at hR
  exact_mod_cast (le_abs_self _).trans hR

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma real_union_le {A B : Finset ℕ} {a b : ℝ} (h : (A.card:ℝ) ≤ a)
    (g : (B.card:ℝ) ≤ b) : ((A ∪ B).card:ℝ) ≤ a+b := by
  exact le_trans (by exact_mod_cast card_union_le A B : ((A ∪ B).card:ℝ) ≤ A.card+(B.card:ℝ))
    (add_le_add h g)

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma divisorFlip (N : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors, f d (n/d)) =
      ∑ d ∈ Icc 1 N, ∑ k ∈ Icc 1 (N/d), f d k := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum]
  exact divisors_flip N (fun d n => (f d n:ℂ))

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

lemma log_sq_level : ∀ᶠ R : ℕ in atTop, Real.log (sizeR R)^2 ≤ levelR R := by
  filter_upwards [log_size_upper,poly_dyadic 10 1] with R hu hp
  refine (pow_le_pow_left₀ (log_nat_nonneg _) hu 2).trans ?_
  rw [←pow_mul,levelR,Nat.cast_pow,Nat.cast_ofNat]
  apply pow_le_pow_right₀ (by norm_num)
  rw [pow_one] at hp
  exact le_trans (by omega : 5*R*2 ≤ 2^R) (Nat.pow_le_pow_right (by decide) (by omega))

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

open OMA.TotientPrimePairs

lemma cutRate_disjoint {δ : ℝ} (hδ : 0 < δ) {S : Finset ℕ} (hs : ∀ l ∈ S, Nat.Prime l) :
    ∃ T : Finset ℕ, (∀ l ∈ T, Nat.Prime l) ∧ Disjoint S T ∧ cutRate T ≤ δ := by
  obtain ⟨A,hA,h⟩ := cutRate_small (mul_pos (cutRate_pos hs) hδ)
  have ht (l : ℕ) (hl : l ∈ A \ S) := hA l (mem_sdiff.mp hl).1
  have hd : Disjoint S (A \ S) := disjoint_left.mpr fun _ hs ht => (mem_sdiff.mp ht).2 hs
  refine ⟨_,ht,hd,?_⟩
  apply le_of_mul_le_mul_left _ (cutRate_pos hs)
  refine le_trans ?_ h
  unfold cutRate
  rw [←prod_union hd]
  have ha : A ⊆ S ∪ (A \ S) := by intro x hx; simp [hx]
  rw [←prod_sdiff ha]
  refine mul_le_of_le_one_left (cutRate_pos hA).le (prod_le_one ?_ ?_)
  · intro l hl
    obtain h|h := mem_union.mp (mem_sdiff.mp hl).1
    · exact (primeEulerFactor_bounds (hs l h)).1.le
    exact (primeEulerFactor_bounds (ht l h)).1.le
  exact fun _ _ => sub_le_self _ (by positivity)

noncomputable def cutEach (T : Finset ℕ) (m : ℕ) := ∏ p ∈ m.primeFactors, cut T p
lemma cutEach_nn (T : Finset ℕ) (m : ℕ) : 0 ≤ cutEach T m :=
  prod_nonneg (fun _ _ => cut_nn ..)

lemma cutEach_union {S T : Finset ℕ} (h : Disjoint S T) (m : ℕ) :
    cutEach (S ∪ T) m = cutEach S m * cutEach T m := by
  simp only [cutEach,cut,prod_union h,prod_mul_distrib]

def Cheap (δ : ℝ) (f : ℕ → ℝ) : Prop :=
  (∀ m, 0 ≤ f m) ∧ ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → 1 ≤ Real.log N →
    ∀ A : Finset ℕ, (∀ m ∈ A, Squarefree m ∧ Odd m ∧ m ≤ N) →
      ∑ m ∈ A, f m * (m:ℝ)⁻¹ ≤ C * (Real.log N)^δ

lemma cheap_each {δ : ℝ} {T : Finset ℕ} (ht : ∀ l ∈ T, Nat.Prime l)
    (h : cutRate T ≤ δ) : Cheap δ (cutEach T) := by
  obtain ⟨C,hc,hC⟩ := cut_product ht h
  refine ⟨cutEach_nn _,C,hc,fun N hn hu A ha => ?_⟩
  have hh : ∀ n ∈ A, Squarefree n ∧ n.primeFactors ⊆ Nat.primesLE N := by
    intro n hn
    obtain ⟨hsq,_,hle⟩ := ha n hn
    exact ⟨hsq,fun p hp => Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primeFactors hp).trans hle,
      Nat.prime_of_mem_primeFactors hp⟩⟩
  refine le_trans ?_ ((subset_weight hh (fun p => cut T p / p) (fun p =>
    div_nonneg (cut_nn _ _) (Nat.cast_nonneg _))).trans (hC N hn hu))
  exact le_of_eq (sum_congr rfl (fun m hm => by
    rw [prod_div_distrib,←Nat.cast_prod,Nat.prod_primeFactors_of_squarefree (ha m hm).1,div_eq_mul_inv]
    rfl))
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma Cheap.add {δ : ℝ} {f g : ℕ → ℝ} (hf : Cheap δ f) (hg : Cheap δ g) :
    Cheap δ (fun m => f m + g m) := by
  obtain ⟨hf,C,hc,hC⟩ := hf
  obtain ⟨hg,D,hd,hD⟩ := hg
  refine ⟨fun m => add_nonneg (hf _) (hg _), C+D, by positivity,fun N hn hu A ha => ?_⟩
  simp only [add_mul,sum_add_distrib]
  exact add_le_add (hC N hn hu A ha) (hD N hn hu A ha)

lemma cheap_many {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    ∃ (S : Finset ℕ) (f : ℕ → ℝ), (∀ l ∈ S, Nat.Prime l) ∧ Cheap δ f ∧
      ∀ m, cutEach S m ≤ (f m)^n := by
  induction n with
  | zero =>
    refine ⟨∅,fun _ => 0,by simp,⟨fun _ => le_rfl,1,by norm_num,?_⟩,?_⟩
    · intro N hn hu A ha
      simp only [zero_mul,sum_const_zero,one_mul]
      exact Real.rpow_nonneg (by linarith) _
    intro m
    simp [cutEach,cut]
  | succ n ih =>
    obtain ⟨S,f,hs,hf,hm⟩ := ih
    obtain ⟨T,ht,hdis,hc⟩ := cutRate_disjoint hδ hs
    refine ⟨S ∪ T,_,fun p hp => (mem_union.mp hp).elim (hs p) (ht p),
      hf.add (cheap_each ht hc),fun m => ?_⟩
    rw [cutEach_union hdis,pow_succ]
    exact mul_le_mul ((hm m).trans (pow_le_pow_left₀ (hf.1 m)
      (le_add_of_nonneg_right (cutEach_nn T m)) _)) (le_add_of_nonneg_left (hf.1 _))
      (cutEach_nn ..) (pow_nonneg (add_nonneg (hf.1 _) (cutEach_nn ..)) _)

noncomputable def moment (n m : ℕ) := relGap m ^ ((1:ℝ)/n)

lemma moment_nn (n m : ℕ) : 0 ≤ moment n m := Real.rpow_nonneg (relGap_nn _) _
lemma moment_le (n : ℕ) {m : ℕ} (h : 0 < m) : moment n m ≤ 1 :=
  Real.rpow_le_one (relGap_nn _) (relGap_le h) (by positivity)

lemma moment_pow {n : ℕ} (hn : 0 < n) (m : ℕ) : moment n m ^ n = relGap m := by
  rw [moment,←Real.rpow_mul_natCast (relGap_nn _),one_div,inv_mul_cancel₀ (by positivity),Real.rpow_one]

theorem moment_cheap {δ : ℝ} (hd : 0 < δ) {n : ℕ} (hn : 0 < n) : Cheap δ (moment n) := by
  obtain ⟨S,f,hs,⟨hf,C,hc,hC⟩,hb⟩ := cheap_many hd n
  let T : ℕ := ∏ l ∈ S, l
  have ht : 0 < T := prod_pos fun l hl => (hs l hl).pos
  refine ⟨moment_nn _,T*C,by positivity,fun N hN hu A ha => ?_⟩
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hC N hN hu A ha) (Nat.cast_nonneg _))
  rw [mul_sum]
  apply sum_le_sum
  intro m hm
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply le_of_pow_le_pow_left₀ hn.ne' (mul_nonneg (Nat.cast_nonneg _) (hf _))
  rw [moment_pow hn,mul_pow]
  obtain ⟨hsq,ho,_⟩ := ha m hm
  exact (relGap_cut hs hsq ho).trans (mul_le_mul
    (by exact_mod_cast Nat.le_self_pow hn.ne' T) (hb m) (cutEach_nn ..) (by positivity))
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

variable (n : ℕ)

lemma moment_union (S T : Finset ℕ) :
    ∑ k ∈ S ∪ T, moment n k ≤ (∑ k ∈ S, moment n k) + ∑ k ∈ T, moment n k := by
  rw [←sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg (fun k _ => moment_nn n k))

lemma moment_biUnion (S : Finset ℕ) (f : ℕ → Finset ℕ) :
    ∑ k ∈ S.biUnion f, moment n k ≤ ∑ m ∈ S, ∑ k ∈ f m, moment n k := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert m S hm ih =>
    rw [biUnion_insert,sum_insert hm]
    exact (moment_union n ..).trans (add_le_add_right ih _)
lemma momFiber_sum {Y V m : ℕ} (hy : 2 ≤ Y) (hv : 2 ≤ V)
    (hτ : ∀ m ≤ Y, (divs Y m).card ≤ V^350) (hm : m ∈ gapCofactors Y V) :
    ∑ k ∈ gapFiber Y V m, moment n k ≤
      4 * Y * W Y ^ 3 / (Real.log V)^2 * (moment n m * (m:ℝ)⁻¹) + (V:ℝ)^990 := by
  classical
  obtain ⟨hl,hu⟩ := mem_Icc.mp (mem_filter.mp hm).1
  have h := hu.trans (Nat.div_le_self ..)
  have hc := (Nat.cast_le (α:=ℝ)).mpr
    (card_le_card (show gapFiber Y V m ⊆ (divs Y m).biUnion (rowK Y V m) from filter_subset _ _))
  have hh := hc.trans (fibers_count_for (F:=rowK) rowK_card hy hv hl h (hτ _ h))
  have hs : ∑ k ∈ gapFiber Y V m, moment n k ≤ ∑ _k ∈ gapFiber Y V m, moment n m :=
    sum_le_sum fun _ hk => Real.rpow_le_rpow (relGap_nn _) (mem_filter.mp hk).2 (by positivity)
  rw [sum_const,nsmul_eq_mul] at hs
  refine (hs.trans (mul_le_mul_of_nonneg_right hh (moment_nn n _))).trans ?_
  rw [add_mul]
  exact add_le_add (le_of_eq (by ring)) (mul_le_of_le_one_right (by positivity)
    (moment_le n (by omega)))

lemma hit_moment_finite {Y V : ℕ} (hy : 2 ≤ Y) (hv : 2 ≤ V)
    (hτ : ∀ m ≤ Y, (divs Y m).card ≤ V^350) :
    ∑ k ∈ primeHits Y, moment n k ≤ ((smoothSet Y (V^1000)).card:ℝ) +
      (4 * Y * W Y ^ 3 * (∑ m ∈ gapCofactors Y V, moment n m * (m:ℝ)⁻¹) /
        (Real.log V)^2 + (Y:ℝ)/(V:ℝ)^10) := by
  classical
  refine (sum_le_sum_of_subset_of_nonneg (gapCover Y hv) (fun k _ _ => moment_nn n k)).trans
    ((moment_union n ..).trans (add_le_add ?_ ?_))
  · simpa using (sum_le_sum (s:=smoothSet Y (V^1000)) (fun k hk =>
      moment_le n (show 0 < k from (mem_Icc.mp (mem_filter.mp hk).1).1)))
  refine (moment_biUnion n ..).trans
    ((sum_le_sum (fun m hm => momFiber_sum n hy hv hτ hm)).trans ?_)
  rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul]
  apply add_le_add
  · exact le_of_eq (by ring)
  have hc : (gapCofactors Y V).card ≤ Y / V^1000 :=
    (card_le_card (filter_subset _ _)).trans (by rw [Nat.card_Icc]; generalize Y/V^1000 = u; omega)
  have hh : ((gapCofactors Y V).card:ℝ) * (V:ℝ)^1000 ≤ Y := by
    exact_mod_cast (Nat.le_div_iff_mul_le (by positivity)).mp hc
  rw [le_div_iff₀ (by positivity),mul_assoc,←pow_add]
  exact hh
theorem primeHits_moment {n : ℕ} (hn : 0 < n) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ Y : ℕ in atTop, (∑ k ∈ primeHits Y, moment n k) * (Real.log Y)^2 ≤
      3 * Y * (Real.log Y)^δ := by
  classical
  obtain ⟨C,hC,hm⟩ := (moment_cheap (show 0 < δ/2 by positivity) hn).2
  apply enclosing_block
  filter_upwards [block_smooth, gap_block (show 0 < δ/2 by positivity) hC,
    log_size_upper,eventually_ge_atTop 4] with R hs hb hu hr Y hl hy
  have h2 := (sizeR_two _).trans hl
  have h1 : 1 ≤ Real.log Y := (show (1:ℝ) ≤ 16 by norm_num).trans
    ((sizeR_log_large _).trans (Real.log_le_log
      (by exact_mod_cast (show 0 < sizeR (R-1) by have := sizeR_two (R-1);omega)) (by exact_mod_cast hl)))
  have hh := Real.log_le_log (by positivity : (0:ℝ) < Y)
    (by exact_mod_cast hy : (Y:ℝ) ≤ sizeR R)
  have ht : 0 < Real.log (levelR R) :=
    Real.log_pos (by exact_mod_cast (show 1 < levelR R from level_ge R))
  have hc := hm Y h2 h1 (gapCofactors Y (levelR R)) fun m h => by
    obtain ⟨hh,hs,ho⟩ := mem_filter.mp h
    exact ⟨hs,ho,(mem_Icc.mp hh).2.trans (Nat.div_le_self ..)⟩
  have hv : Real.log (sizeR R) ≤ levelR R := by linarith [log_size_level R]
  exact gap_numeric (Nat.cast_nonneg _) h1 hh hv ht (log_sizes R).2 hC (W_pos (by omega)).le
    hd hc (hb Y hl hy) (hs Y hl hy) (hit_moment_finite n h2 (level_ge R) (fun m h =>
      (card_le_card (divs_mono hy)).trans (divs_uniform hr (h.trans hy))))

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

noncomputable def heightLog (X : ℕ) := Real.log (↑(2*X:ℕ):ℝ)
noncomputable def shortEnd (X : ℕ) :=
  (Icc 1 X).filter fun p => ↑(X+1-p:ℕ) * (heightLog X)^2 ≤ (X:ℝ)
noncomputable def farInputs (X : ℕ) :=
  (primeHits (2*X)).filter fun k => 1 ≤ relGap k * heightLog X ^ 3

lemma heightLog_top : Tendsto heightLog atTop atTop := by
  have ht : Tendsto (fun X : ℕ => 2*X) atTop atTop :=
    tendsto_atTop_mono (f:=id) (fun _ => by simp;omega) tendsto_id
  exact Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp ht)

lemma shortEnd_card {X : ℕ} (h : 0 < heightLog X) :
    ((shortEnd X).card:ℝ) * heightLog X ^ 2 ≤ X := by
  let w := (X:ℝ)/heightLog X^2
  have hs : (shortEnd X).image (fun p => X+1-p) ⊆ Icc 1 ⌊w⌋₊ := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    obtain ⟨hi,hh⟩ := mem_filter.mp hp
    exact mem_Icc.mpr ⟨by have := (mem_Icc.mp hi).2;omega,
      Nat.le_floor ((le_div_iff₀ (by positivity)).mpr hh)⟩
  have he : Set.InjOn (fun p => X+1-p) (shortEnd X) := by
    intro p hp q hq h
    have := (mem_Icc.mp (mem_filter.mp hp).1).2
    have := (mem_Icc.mp (mem_filter.mp hq).1).2
    dsimp at h
    omega
  have hc := card_le_card hs
  rw [card_image_of_injOn he,Nat.card_Icc,Nat.add_sub_cancel] at hc
  exact (le_div_iff₀ (by positivity)).mp ((Nat.cast_le.mpr hc).trans
    (Nat.floor_le (by unfold w;positivity)))

lemma farInputs_pay {X n k : ℕ} {δ : ℝ} (h : 1 ≤ heightLog X)
    (hn : 0 < n) (he : 3 ≤ δ*n) (hk : k ∈ farInputs X) :
    1 ≤ moment n k * heightLog X ^ δ := by
  have hl : 0 < heightLog X := by linarith
  apply le_of_pow_le_pow_left₀ hn.ne' (mul_nonneg (moment_nn _ _) (by positivity))
  rw [one_pow,mul_pow,moment_pow hn,←Real.rpow_mul_natCast hl.le]
  refine (mem_filter.mp hk).2.trans (mul_le_mul_of_nonneg_left ?_ (relGap_nn _))
  simpa using Real.rpow_le_rpow_of_exponent_le h
    (show ((3:ℕ):ℝ) ≤ δ*n by simpa)
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

theorem farInputs_card {δ : ℝ} (hd : 0 < δ) : ∀ᶠ X : ℕ in atTop,
    ((farInputs X).card:ℝ) * heightLog X^2 ≤ 6 * X * heightLog X^δ := by
  obtain ⟨n,hn⟩ := exists_nat_gt (3/(δ/2))
  have hn0 := Nat.cast_pos (α:=ℝ) |>.mp ((show (0:ℝ) < 3/(δ/2) by positivity).trans hn)
  have he : 3 ≤ δ/2 * n := by linarith [(div_lt_iff₀ (by positivity : 0 < δ/2)).mp hn]
  have ht : Tendsto (fun X : ℕ => 2*X) atTop atTop :=
    tendsto_atTop_mono (f:=id) (fun _ => by simp;omega) tendsto_id
  filter_upwards [heightLog_top.eventually (eventually_ge_atTop 1),
    ht.eventually (primeHits_moment hn0 (show 0 < δ/2 by positivity))] with X hx hm
  have hl : 0 < heightLog X := by linarith
  have hh := sum_le_sum (fun k (hk : k ∈ farInputs X) => farInputs_pay hx hn0 he hk)
  rw [sum_const,nsmul_eq_mul,mul_one,←sum_mul] at hh
  have hs : farInputs X ⊆ primeHits (2*X) := filter_subset _ _
  have hu := hh.trans (mul_le_mul_of_nonneg_right
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => moment_nn _ _)) (by positivity))
  have hv : (∑ k ∈ primeHits (2*X), moment n k) * heightLog X^2 ≤
      6 * X * heightLog X^(δ/2) := hm.trans_eq (by unfold heightLog;rw [Nat.cast_mul,Nat.cast_ofNat];ring)
  refine (mul_le_mul_of_nonneg_right hu (sq_nonneg _)).trans ?_
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ heightLog X^(δ/2))).trans_eq
    (by rw [mul_assoc (6 * (X:ℝ)),←Real.rpow_add hl,show δ/2 + δ/2 = δ by ring])

noncomputable def crossers (X : ℕ) := shortEnd X ∪ (farInputs X).image gapPrime

lemma crossers_card {δ : ℝ} (hd : 0 < δ) : ∀ᶠ X : ℕ in atTop,
    ((crossers X).card:ℝ) * heightLog X^2 ≤ 7 * X * heightLog X^δ := by
  filter_upwards [farInputs_card hd,heightLog_top.eventually (eventually_ge_atTop 1)] with X hf hx
  have hs := shortEnd_card (zero_lt_one.trans_le hx)
  have hu := real_union_le (le_refl ((shortEnd X).card:ℝ))
    (Nat.cast_le.mpr (card_image_le (f:=gapPrime) (s:=farInputs X)))
  have hl := le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) X) (Real.one_le_rpow hx hd.le)
  unfold crossers
  linarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg (heightLog X)),hf,hs,hl]
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma crossing {X k : ℕ} (hl : 2 ≤ heightLog X) (hk : k ∈ primeHits (2*X))
    (hx : X < k) (hu : gapPrime k ≤ X) : gapPrime k ∈ crossers X := by
  classical
  obtain ⟨hi,h⟩ := mem_filter.mp hk
  have hp := h.2.2
  have hh : gapPrime k ∈ Icc 1 X := mem_Icc.mpr ⟨by omega,hu⟩
  by_cases he : ↑(X+1-gapPrime k:ℕ) * heightLog X^2 ≤ (X:ℝ)
  · exact mem_union_left _ (mem_filter.mpr ⟨hh,he⟩)
  have ht : X+1-gapPrime k ≤ carmichael k := by unfold gapPrime;omega
  have hm : (X:ℝ) ≤ carmichael k * heightLog X^2 :=
    (le_of_not_ge he).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) (sq_nonneg _))
  have h2 : (k:ℝ) ≤ 2 * X := by exact_mod_cast (mem_Icc.mp hi).2
  have h1 : 0 < k := (mem_Icc.mp hi).1
  refine mem_union_right _ (mem_image.mpr ⟨k,mem_filter.mpr ⟨hk,?_⟩,rfl⟩)
  rw [relGap,div_mul_eq_mul_div,le_div_iff₀ (by positivity),one_mul,pow_succ,←mul_assoc]
  exact h2.trans ((mul_comm (2:ℝ) _).le.trans (mul_le_mul hm hl (by norm_num) (by positivity)))

noncomputable def seenPrimes (X : ℕ) := (primeHits X).image gapPrime
noncomputable def unseenPrimes (X : ℕ) := Nat.primesLE X \ seenPrimes X

lemma unseen_cross {p X k : ℕ} (hl : 2 ≤ heightLog X)
    (hp : p ∈ unseenPrimes X) (h2 : 2 < p) (hk : k < p^2) (he : gapPrime k = p) :
    p ∈ crossers X := by
  classical
  obtain ⟨hp,hnot⟩ := mem_sdiff.mp hp
  obtain ⟨hx,hp⟩ := Nat.mem_primesLE.mp hp
  have hc := (mem_filter.mp (covered_hit hp h2 (show p ≤ (2*X)/2 by omega) hk he)).1
  obtain ⟨hi,hcy⟩ := mem_filter.mp hc
  have hh : PrimeHit k := ⟨hcy,he ▸ hp,he ▸ h2⟩
  have ht : X < k := lt_of_not_ge (fun hu => hnot (mem_image.mpr
    ⟨k,mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hi).1,hu⟩,hh⟩,he⟩))
  exact he ▸ crossing hl (mem_filter.mpr ⟨hi,hh⟩) ht (he.le.trans hx)
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma height_sq_small : ∀ᶠ X : ℕ in atTop, heightLog X^2 ≤ X := by
  have h : ∀ᶠ Y : ℕ in atTop, 2 * Real.log Y^2 ≤ Y := by
    apply enclosing_block
    filter_upwards [log_sq_level,eventually_ge_atTop 1] with R h hr Y hl hy
    have hp := (sizeR_two _).trans hl
    have hh := Real.log_le_log (by positivity : (0:ℝ)<Y) (Nat.cast_le.mpr hy)
    have hu : 2*(levelR R:ℝ) ≤ Y := by exact_mod_cast (block_lower hr).trans hl
    exact (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (log_nat_nonneg Y) hh _).trans h)
      (by norm_num : (0:ℝ) ≤ 2)).trans hu
  have ht : Tendsto (fun X : ℕ => 2*X) atTop atTop :=
    tendsto_atTop_mono (f:=id) (fun _ => by simp;omega) tendsto_id
  filter_upwards [ht.eventually h] with X hx
  change 2*heightLog X^2 ≤ ↑(2*X:ℕ) at hx
  rw [Nat.cast_mul,Nat.cast_ofNat] at hx
  linarith

lemma unseen_bound (hf : {n : ℕ | 1 ≤ n ∧ a n = prime n ^ 2}.Finite)
    {δ : ℝ} (hd : 0 < δ) : ∀ᶠ X : ℕ in atTop,
    ((unseenPrimes X).card:ℝ) * heightLog X^2 ≤ 8 * X * heightLog X^δ := by
  obtain ⟨M,hM⟩ := witness_if_finite hf
  let T := Nat.primesLE (M+2)
  have ht := (tendsto_rpow_atTop hd).comp heightLog_top
  filter_upwards [crossers_card hd,height_sq_small,heightLog_top.eventually (eventually_ge_atTop 2),
    ht.eventually (eventually_ge_atTop (T.card:ℝ))] with X hc hh hl hm
  have hs : unseenPrimes X ⊆ T ∪ crossers X := by
    intro p hp
    have hpr := (Nat.mem_primesLE.mp (mem_sdiff.mp hp).1).2
    by_cases hu : p ≤ M+2
    · exact mem_union_left _ (Nat.mem_primesLE.mpr ⟨hu,hpr⟩)
    obtain ⟨k,hk,he⟩ := hM p (by omega) hpr
    exact mem_union_right _ (unseen_cross hl hp (by omega) hk he)
  have hq := (Nat.cast_le.mpr (card_le_card hs)).trans
    (real_union_le (le_refl (T.card:ℝ)) (le_refl ((crossers X).card:ℝ)))
  change (T.card:ℝ) ≤ heightLog X^δ at hm
  have hn : 0 ≤ heightLog X := by linarith
  linarith only [mul_le_mul_of_nonneg_right hq (sq_nonneg (heightLog X)),hc,
    mul_le_mul hm hh (sq_nonneg _) (by positivity)]

theorem unseen_small (hf : {n : ℕ | 1 ≤ n ∧ a n = prime n ^ 2}.Finite)
    {δ : ℝ} (hd : 0 < δ) {C : ℝ} (hc : 0 < C) : ∀ᶠ X : ℕ in atTop,
    C * (unseenPrimes X).card * heightLog X^2 ≤ X * heightLog X^δ := by
  have hδ : 0 < δ/2 := by positivity
  filter_upwards [unseen_bound hf hδ,heightLog_top.eventually (eventually_gt_atTop 0),
    ((tendsto_rpow_atTop hδ).comp heightLog_top).eventually
      (eventually_ge_atTop (8*C))] with X he hl hh
  change 8*C ≤ heightLog X^(δ/2) at hh
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left he hc.le).trans ?_
  calc
    _ = X * heightLog X^(δ/2) * (8*C) := by ring
    _ ≤ X * heightLog X^(δ/2) * heightLog X^(δ/2) := by gcongr
    _ = _ := by rw [mul_assoc,←Real.rpow_add hl,show δ/2+δ/2=δ by ring]

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

def absentRange (X : ℕ) := Icc 1 X \ (Icc 1 X).image gapPrime

lemma absent_sub (X : ℕ) : (absentRange X).filter Nat.Prime ⊆ unseenPrimes X := by
  classical
  intro p hp
  obtain ⟨hm,hp⟩ := mem_filter.mp hp
  obtain ⟨hi,hn⟩ := mem_sdiff.mp hm
  refine mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨(mem_Icc.mp hi).2,hp⟩,fun he => hn ?_⟩
  exact image_subset_image (show primeHits X ⊆ Icc 1 X from filter_subset ..) he

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma downset_log {X : ℕ} {A : Finset ℕ} (ha : A ⊆ Icc 1 X)
    (hc : ∀ n ∈ A, ∀ k, k ∣ n → k ∈ A) :
    ∑ n ∈ A, Real.log n ≤ ((Real.log 4 + 4) * X) * mass A := by
  classical
  let f (e d : ℕ) := if e*d ∈ A then vonMangoldt d else 0
  have he (n : ℕ) (_ : n ∈ Icc 1 X) :
      ∑ e ∈ n.divisors, f e (n/e) = if n ∈ A then Real.log n else 0 := by
    have hh (e : ℕ) (hd : e ∈ n.divisors) :
        f e (n/e) = if n ∈ A then vonMangoldt (n/e) else 0 := by
      unfold f;rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
    rw [sum_congr rfl hh]
    split
    · rename_i hn
      rw [Nat.sum_div_divisors, vonMangoldt_sum]
    · rename_i hn; simp
  have ht (e : ℕ) (he : e ∈ Icc 1 X) :
      (∑ d ∈ Icc 1 (X/e), f e d) ≤
      if e ∈ A then ((Real.log 4 + 4) * X) * (1/(e:ℝ)) else 0 := by
    have he0 : 0 < e := (mem_Icc.mp he).1
    by_cases h : e ∈ A
    · rw [if_pos h]
      have hl : 0 ≤ Real.log 4 + 4 := by linarith [Real.log_pos (by norm_num : (1:ℝ)<4)]
      refine (sum_le_sum (fun d _ => show f e d ≤ vonMangoldt d from
        by unfold f;split;exact le_rfl;exact vonMangoldt_nonneg)).trans ((mangoldt_cheb _).trans ?_)
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hl
      rw [mul_one_div,le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self X e
    rw [if_neg h]
    exact le_of_eq (sum_eq_zero (fun d _ => if_neg (fun h' => h (hc _ h' _ (dvd_mul_right ..)))))
  have hh := divisorFlip X f
  rw [sum_congr rfl he,←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr ha] at hh
  rw [hh]
  refine (sum_le_sum ht).trans_eq ?_
  rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr ha,mass,mul_sum]
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma downset_count {X : ℕ} {A : Finset ℕ} (ha : A ⊆ Icc 1 X)
    (hc : ∀ n ∈ A, ∀ k, k ∣ n → k ∈ A) :
    (A.card:ℝ) * Real.log X ≤ (Real.log 4 + 5) * X * mass A := by
  have hb (n : ℕ) (hn : n ∈ A) : Real.log X ≤ Real.log n + X*(1/(n:ℝ)) := by
    obtain ⟨hn,hx⟩ := mem_Icc.mp (ha hn)
    have hx0 := hn.trans hx
    have hh := Real.log_le_sub_one_of_pos (by positivity : 0 < (X:ℝ)/n)
    rw [Real.log_div (by positivity) (by positivity)] at hh
    rw [mul_one_div]
    linarith
  have hg := sum_le_sum hb
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,←mul_sum] at hg
  have := downset_log ha hc
  unfold mass at *
  linarith

def slowLam (X d : ℕ) := (Icc 1 X).filter fun n => ¬d ∣ carmichael n

lemma slowLam_down {n X d : ℕ} (hn : n ∈ slowLam X d) (k : ℕ) (hk : k ∣ n) :
    k ∈ slowLam X d := by
  obtain ⟨h,hnd⟩ := mem_filter.mp hn
  obtain ⟨h1,h2⟩ := mem_Icc.mp h
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hk h1,(Nat.le_of_dvd h1 hk).trans h2⟩,
    fun h => hnd (h.trans (carmichael_dvd hk))⟩

lemma slowLam_mass {X d : ℕ} (hx : 0 < X) (hd : 2 ≤ d) :
    mass (slowLam X d) ≤ Real.exp (2 + (mass (Nat.primesLE X) - mass (apPrimes X d))) := by
  let S := Nat.primesLE X \ apPrimes X d
  have hs : slowLam X d ⊆ smoothPart X S := by
    intro n hn
    obtain ⟨hi,h⟩ := mem_filter.mp hn
    refine mem_filter.mpr ⟨hi,fun p hp => mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr
      ⟨(Nat.le_of_mem_primeFactors hp).trans (mem_Icc.mp hi).2,
        Nat.prime_of_mem_primeFactors hp⟩,fun he => h ?_⟩⟩
    have hh := (mem_filter.mp he).2
    have h2 : p ≠ 2 := by
      intro e;rw [e] at hh
      have := Nat.le_of_dvd (show 0 < 2-1 by decide) hh
      omega
    rw [←lam_prime (Nat.prime_of_mem_primeFactors hp) h2] at hh
    exact hh.trans (carmichael_dvd (Nat.dvd_of_mem_primeFactors hp))
  have hp (p : ℕ) (h : p ∈ S) := (Nat.mem_primesLE.mp (mem_sdiff.mp h).1).2
  have hm : mass S = mass (Nat.primesLE X) - mass (apPrimes X d) :=
    sum_sdiff_eq_sub (filter_subset ..)
  rw [←hm]
  refine (mass_mono hs).trans (le_trans ?_ (fee_upper hp))
  simpa only [mass,one_div,smoothMass,fee,smoothRatio] using (smooth_bounds hx S hp).1
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma mass_loglog {N : ℕ} (hn : 2 ≤ N) (hl : 1 ≤ Real.log N) :
    mass (Nat.primesLE N) ≤ Real.log (Real.log N)+7 := by
  have hh := Real.log_le_log (by linarith : 0 < 1+Real.log N)
    (by linarith : 1+Real.log N ≤ 2*Real.log N)
  rw [Real.log_mul (by norm_num) (by linarith)] at hh
  unfold mass
  linarith only [hh,prime_mass_upper hn,Real.log_two_lt_d9]

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma gap_mod_fixed {n d : ℕ} (hn : 1 ≤ n) (hd : d ∣ carmichael n) :
    gapPrime n ≡ n [MOD d] := by
  have hh : gapPrime n + carmichael n = n := Nat.sub_add_cancel (lam_le_self hn)
  exact (show gapPrime n ≡ gapPrime n + carmichael n [MOD d] from
    by simpa using (Nat.modEq_zero_iff_dvd.mpr hd).symm.add_left (gapPrime n)).trans (by rw [hh])

def PeriodicTest (d : ℕ) (f : ℕ → ℝ) := ∀ m n, m ≡ n [MOD d] → f m = f n

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

def primeRad (n : ℕ) := ∏ p ∈ n.primeFactors, p

lemma primeRad_sq (n : ℕ) : Squarefree (primeRad n) := by
  refine squarefree_prod_of_pairwise_isCoprime ?_ (fun p hp =>
    (Nat.prime_of_mem_primeFactors hp).prime.squarefree)
  intro p hp q hq hpq
  exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes
    (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hq)).mpr hpq)

lemma primeRad_dvd (n : ℕ) : primeRad n ∣ n := Nat.prod_primeFactors_dvd _

lemma primeRad_primes (n : ℕ) : (primeRad n).primeFactors = n.primeFactors :=
  Nat.primeFactors_prod_primeFactors _

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma gapPrime_le (n : ℕ) : gapPrime n ≤ n := Nat.sub_le .. 

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

def FreeAt (q m : ℕ) : Prop := ¬q ∣ m ∧ ¬q ∣ carmichael m

instance decFreeAt (q m : ℕ) : Decidable (FreeAt q m) := by
  unfold FreeAt; infer_instance

lemma FreeAt.pos {q m : ℕ} (h : FreeAt q m) : 0 < m :=
  Nat.pos_of_ne_zero (fun e => h.1 (e.symm ▸ dvd_zero q))

lemma FreeAt.down {q m d : ℕ} (h : FreeAt q m) (hd : d ∣ m) : FreeAt q d :=
  ⟨fun t => h.1 (t.trans hd),fun t => h.2 (t.trans (carmichael_dvd hd))⟩

lemma lam_prime_all {p : ℕ} (hp : p.Prime) : carmichael p = p-1 := by
  by_cases he : p = 2
  · subst p
    have h := lam_pos (by decide : 0 < 2)
    have hh := lam_lt (by decide : 1 < 2)
    omega
  exact lam_prime hp he

lemma freeAt_prime {q p : ℕ} (hp : p.Prime) :
    FreeAt q p ↔ ¬q ∣ p ∧ ¬q ∣ p-1 := by rw [FreeAt,lam_prime_all hp]

lemma freeAt_support {q m : ℕ} (hq : q.Prime) (hm : 0 < m) :
    FreeAt q m ↔ ∀ p ∈ m.primeFactors, FreeAt q p := by
  refine ⟨fun h _ hp => h.down (Nat.dvd_of_mem_primeFactors hp), fun h => ?_⟩
  have hn : ¬q ∣ m := fun hd => (h q (Nat.mem_primeFactors.mpr ⟨hq,hd,hm.ne'⟩)).1 dvd_rfl
  refine ⟨hn,fun hd => ?_⟩
  have ht := dvd_mul_of_dvd_left (hd.trans (carmichael_dvd_totient m)) (∏ p ∈ m.primeFactors, p)
  rw [Nat.totient_mul_prod_primeFactors] at ht
  obtain ⟨p,hp,hq'⟩ := (hq.prime.dvd_finsetProd_iff _).mp ((hq.dvd_mul.mp ht).resolve_left hn)
  exact ((freeAt_prime (Nat.prime_of_mem_primeFactors hp)).mp (h p hp)).2 hq'

lemma FreeAt.mul {q m d : ℕ} (hm : FreeAt q m) (hd : FreeAt q d) (hq : q.Prime) :
    FreeAt q (m*d) := by
  rw [freeAt_support hq (Nat.mul_pos hm.pos hd.pos),Nat.primeFactors_mul hm.pos.ne' hd.pos.ne']
  intro p hp
  exact (mem_union.mp hp).elim (fun h => hm.down (Nat.dvd_of_mem_primeFactors h))
    (fun h => hd.down (Nat.dvd_of_mem_primeFactors h))

def freeSet (q X : ℕ) := (Icc 1 X).filter (FreeAt q)

lemma freeSet_mem {q X n : ℕ} : n ∈ freeSet q X ↔ FreeAt q n ∧ n ≤ X := by
  rw [freeSet,mem_filter,mem_Icc]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.pos,h.2⟩,h.1⟩⟩

lemma freeSet_mono {X Y : ℕ} (q : ℕ) (h : X ≤ Y) : freeSet q X ⊆ freeSet q Y :=
  filter_subset_filter _ (Icc_subset_Icc_right h)
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

def partDvd (A : Finset ℕ) (d : ℕ) := A.filter (fun n => d ∣ n)

lemma mass_trim {A : Finset ℕ} {X d : ℕ} (ha : A ⊆ Icc 1 X) (hd : 0 < d) :
    mass A ≤ mass (A.filter (fun n => d*n ≤ X)) + d := by
  have he : mass A = mass (A.filter (fun n => d*n ≤ X)) +
      mass (A.filter (fun n => ¬d*n ≤ X)) :=
    (sum_filter_add_sum_filter_not A (fun n => d*n ≤ X) _).symm
  rw [he]
  apply add_le_add le_rfl
  let B := A.filter (fun n => ¬d*n ≤ X)
  have hB := card_le_card ((filter_subset (fun n => ¬d*n ≤ X) A).trans ha)
  have h₁ : (B.card:ℝ) ≤ X := by exact_mod_cast (show B.card ≤ X by
    simpa [Nat.card_Icc,B] using hB)
  have h₂ : mass B ≤ ∑ _ ∈ B, (d:ℝ)/X := by
    apply sum_le_sum
    intro n hn
    obtain ⟨hn,hl⟩ := mem_filter.mp hn
    obtain ⟨hn,hx⟩ := mem_Icc.mp (ha hn)
    have hX := hn.trans hx
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact_mod_cast (lt_of_not_ge hl).le
  rw [sum_const,nsmul_eq_mul] at h₂
  by_cases h : X = 0
  · exact h₂.trans (show (B.card:ℝ)*(d/X) ≤ d by simp [h])
  exact h₂.trans ((mul_le_mul_of_nonneg_right h₁ (by positivity)).trans_eq
    (mul_div_cancel₀ _ (by positivity)))

lemma partDvd_free {q d : ℕ} (hq : q.Prime) (hd : FreeAt q d) (X : ℕ) :
    partDvd (freeSet q X) d = (freeSet q (X/d)).image (d*·) := by
  ext n
  rw [partDvd,mem_filter,freeSet_mem,mem_image]
  constructor
  · rintro ⟨⟨hm,hx⟩,⟨k,rfl⟩⟩
    exact ⟨k,freeSet_mem.mpr ⟨hm.down (dvd_mul_left ..),
      (Nat.le_div_iff_mul_le hd.pos).mpr (by rwa [mul_comm])⟩,rfl⟩
  rintro ⟨k,hk,rfl⟩
  obtain ⟨hk,hx⟩ := freeSet_mem.mp hk
  exact ⟨⟨hd.mul hk hq,(mul_comm ..).le.trans ((Nat.le_div_iff_mul_le hd.pos).mp hx)⟩,
    dvd_mul_right ..⟩

lemma free_mass_dvd {q d : ℕ} (hq : q.Prime) (hd : FreeAt q d) (X : ℕ) :
    mass (freeSet q X) / d - 1 ≤ mass (partDvd (freeSet q X) d) ∧
    mass (partDvd (freeSet q X) d) ≤ mass (freeSet q X) / d := by
  rw [partDvd_free hq hd,mass_scaling _ hd.pos]
  have hp := hd.pos
  have ht := mass_trim (show freeSet q X ⊆ Icc 1 X from filter_subset _ _) hp
  have hs : ((freeSet q X).filter fun n => d*n ≤ X) ⊆ freeSet q (X/d) := by
    intro n hn
    obtain ⟨hn,hx⟩ := mem_filter.mp hn
    exact freeSet_mem.mpr ⟨(freeSet_mem.mp hn).1,(Nat.le_div_iff_mul_le hp).mpr
      (by rwa [mul_comm])⟩
  refine ⟨?_,div_le_div_of_nonneg_right (mass_mono (freeSet_mono _ (Nat.div_le_self _ _)))
    (by positivity)⟩
  rw [sub_le_iff_le_add,div_le_iff₀ (by positivity),add_mul,one_mul,div_mul_cancel₀ _ (by positivity)]
  exact ht.trans (add_le_add (mass_mono hs) le_rfl)
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

def FreePrimes (q : ℕ) (S : Finset ℕ) := ∀ p ∈ S, Nat.Prime p ∧ FreeAt q p

noncomputable def divCount (S : Finset ℕ) (m : ℕ) : ℝ :=
  ∑ p ∈ S, if p ∣ m then (1:ℝ) else 0

noncomputable def divTotal (S A : Finset ℕ) := ∑ p ∈ S, mass (partDvd A p)

lemma divTotal_eq (S A : Finset ℕ) :
    divTotal S A = ∑ m ∈ A, divCount S m * (1/(m:ℝ)) := by
  simp only [divTotal,mass,partDvd,sum_filter,divCount,sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm]

lemma divTotal_lower {q X : ℕ} {S : Finset ℕ} (hq : q.Prime) (hs : FreePrimes q S) :
    mass S * mass (freeSet q X) - S.card ≤ divTotal S (freeSet q X) := by
  have h := sum_le_sum fun p hp => (free_mass_dvd hq (hs p hp).2 X).1
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one] at h
  refine le_trans (le_of_eq ?_) h
  rw [show mass S = ∑ p ∈ S, 1/(p:ℝ) from rfl,sum_mul]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

lemma mass_two_parts {q X p l : ℕ} (hq : q.Prime)
    (hp : Nat.Prime p ∧ FreeAt q p) (hl : Nat.Prime l ∧ FreeAt q l) :
    mass (partDvd (partDvd (freeSet q X) p) l) ≤
      (1/(p:ℝ)) * (1/(l:ℝ)) * mass (freeSet q X) +
      (if l = p then mass (freeSet q X) / p else 0) := by
  split
  · rename_i h
    subst l
    exact ((mass_mono (filter_subset _ _)).trans (free_mass_dvd hq hp.2 X).2).trans
      (le_add_of_nonneg_left (mul_nonneg (by positivity) (mass_nonneg _)))
  rename_i h
  have ht : partDvd (partDvd (freeSet q X) p) l ⊆ partDvd (freeSet q X) (p*l) := by
    intro n hn
    obtain ⟨hn,hl'⟩ := mem_filter.mp hn
    obtain ⟨hn,hp'⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨hn,((Nat.coprime_primes hp.1 hl.1).mpr (Ne.symm h)).mul_dvd_of_dvd_of_dvd
      hp' hl'⟩
  refine ((mass_mono ht).trans (free_mass_dvd hq (hp.2.mul hl.2 hq) X).2).trans_eq ?_
  rw [Nat.cast_mul]
  ring

lemma divCount_sq (S A : Finset ℕ) :
    (∑ m ∈ A, (divCount S m)^2 * (1/(m:ℝ))) =
      ∑ p ∈ S, divTotal S (partDvd A p) := by
  simp only [divTotal_eq,partDvd,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun m hm => ?_
  rw [sq,mul_assoc]
  conv_lhs => lhs; unfold divCount
  simp only [sum_mul,ite_mul,one_mul,zero_mul]
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma divCount_sq_upper {q X : ℕ} {S : Finset ℕ} (hq : q.Prime) (hs : FreePrimes q S) :
    (∑ m ∈ freeSet q X, (divCount S m)^2 * (1/(m:ℝ))) ≤
      (mass S^2 + mass S) * mass (freeSet q X) := by
  rw [divCount_sq]
  have h := sum_le_sum fun p hp => sum_le_sum fun l hl =>
    mass_two_parts (X:=X) hq (hs p hp) (hs l hl)
  refine h.trans_eq ?_
  simp only [sum_add_distrib,sum_ite_eq',←sum_mul,←mul_sum]
  have he (p : ℕ) (hp : p ∈ S) :
      (if p ∈ S then mass (freeSet q X) / p else 0) =
        1/(p:ℝ)*mass (freeSet q X) := by rw [if_pos hp];ring
  rw [sum_congr rfl he,←sum_mul,add_mul,sq]
  rfl

noncomputable def divVar (S A : Finset ℕ) :=
  ∑ m ∈ A, (divCount S m - mass S)^2 * (1/(m:ℝ))

lemma divVar_formula (S A : Finset ℕ) :
    divVar S A =
      (∑ m ∈ A, divCount S m ^ 2 * (1/(m:ℝ))) -
        2 * mass S * divTotal S A + mass S ^ 2 * mass A := by
  rw [divTotal_eq,show mass A = ∑ m ∈ A, 1/(m:ℝ) from rfl,mul_sum,mul_sum,
    ←sum_sub_distrib,←sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

lemma divVar_mono {A B : Finset ℕ} (S : Finset ℕ) (h : A ⊆ B) : divVar S A ≤ divVar S B :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => by positivity

lemma divVar_upper {q X : ℕ} {S : Finset ℕ} (hq : q.Prime) (hs : FreePrimes q S) :
    divVar S (freeSet q X) ≤ mass S * (mass (freeSet q X) + 2*S.card) := by
  rw [divVar_formula]
  linarith only [divCount_sq_upper (X:=X) hq hs,mul_le_mul_of_nonneg_left
    (divTotal_lower (X:=X) hq hs) (mass_nonneg S)]

lemma divVar_nodiv {S A : Finset ℕ} (h : ∀ n ∈ A, ∀ p ∈ S, ¬p ∣ n) :
    divVar S A = mass S^2 * mass A := by
  rw [divVar,show mass A = ∑ m ∈ A, 1/(m:ℝ) from rfl,mul_sum]
  refine sum_congr rfl fun m hm => ?_
  have ht : divCount S m = 0 := sum_eq_zero fun p hp => if_neg (h m hm p hp)
  rw [ht,zero_sub,neg_sq]
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma divTotal_le (S A : Finset ℕ) (B : ℝ) :
    B * divTotal S A ≤ B * mass S * mass A + divVar S A + B^2 * mass A := by
  rw [divTotal_eq,divVar,show mass A = ∑ m ∈ A, 1/(m:ℝ) from rfl,mul_sum,mul_sum,
    mul_sum,←sum_add_distrib,←sum_add_distrib]
  apply sum_le_sum
  intro n hn
  have h : B*divCount S n ≤ B*mass S+(divCount S n-mass S)^2+B^2 := by
    nlinarith only [sq_nonneg (B-(divCount S n-mass S)),sq_nonneg B,
      sq_nonneg (divCount S n-mass S)]
  simpa only [add_mul,mul_assoc] using mul_le_mul_of_nonneg_right h
    (by positivity : 0 ≤ 1/(n:ℝ))

lemma primes_residue {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) (B : ℝ) :
    ∃ S : Finset ℕ, B < mass S ∧ ∀ l ∈ S, Nat.Prime l ∧ (l:ZMod q) = a := by
  by_contra! h
  apply not_summable_prime_recip_mod ha
  apply summable_of_sum_range_le (c:=B) (fun n => by split <;> positivity)
  intro N
  rw [←sum_filter]
  by_contra! ht
  obtain ⟨l,hl,h'⟩ := h _ ht
  exact h' (mem_filter.mp hl).2.1 (mem_filter.mp hl).2.2

lemma freeAt_residue {q l : ℕ} (hl : Nat.Prime l) :
    FreeAt q l ↔ (l : ZMod q) ≠ 0 ∧ (l : ZMod q) ≠ 1 := by
  rw [freeAt_prime hl,←ZMod.natCast_eq_zero_iff,←Nat.modEq_iff_dvd' hl.one_lt.le,
    ← ZMod.natCast_eq_natCast_iff,Nat.cast_one]
  exact and_congr_right fun _ => ne_comm

lemma freePrimes_residue {q : ℕ} (hq : q.Prime) {a : ZMod q}
    (ha : a ≠ 0) (ha1 : a ≠ 1) (B : ℝ) :
    ∃ S : Finset ℕ, B < mass S ∧ FreePrimes q S ∧ ∀ l ∈ S, (l:ZMod q) = a := by
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨S,hs,h⟩ := primes_residue (isUnit_iff_ne_zero.mpr ha) B
  exact ⟨S,hs,fun l hl => ⟨(h l hl).1,(freeAt_residue (h l hl).1).mpr
    (by rw [(h l hl).2];exact ⟨ha,ha1⟩)⟩,fun l hl => (h l hl).2⟩

lemma two_free {q : ℕ} (hq : 2 < q) :
    ((2:ℕ):ZMod q) ≠ 0 ∧ ((2:ℕ):ZMod q) ≠ 1 := by
  rw [←freeAt_residue Nat.prime_two,freeAt_prime Nat.prime_two]
  exact ⟨fun h => hq.not_ge (Nat.le_of_dvd (by decide) h),
    fun h => (show q ≠ 1 by omega) (Nat.eq_one_of_dvd_one h)⟩
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma free_mass_top {q : ℕ} (hq : q.Prime) (hq2 : 2 < q) :
    Tendsto (fun X => mass (freeSet q X)) atTop atTop := by
  apply tendsto_atTop.2
  intro B
  obtain ⟨S,hs,h,_⟩ := freePrimes_residue hq (two_free hq2).1 (two_free hq2).2 B
  filter_upwards [eventually_ge_atTop (S.sup id)] with X hx
  exact hs.le.trans (mass_mono fun p hp => freeSet_mem.mpr ⟨(h p hp).2,(le_sup
    (f:=id) hp).trans hx⟩)

lemma force_primes {q d : ℕ} (hq : q.Prime) (hq2 : 2 < q) (hd : ¬q ∣ d) (B : ℝ) :
    ∃ S : Finset ℕ, B < mass S ∧ FreePrimes q S ∧ ∀ l ∈ S, d ∣ l-1 := by
  have h0 : d ≠ 0 := fun h => hd (h.symm ▸ dvd_zero _)
  have hcop := hq.coprime_iff_not_dvd.mpr hd
  obtain ⟨a,ha,h1⟩ := Nat.chineseRemainder hcop 2 1
  have hc : a.Coprime (q*d) := by
    rw [Nat.coprime_mul_iff_right]
    refine ⟨(hq.coprime_iff_not_dvd.mpr (fun hh =>
      hq2.not_ge (Nat.le_of_dvd (by decide) ((ha.dvd_iff dvd_rfl).mp hh)))).symm,?_⟩
    exact Nat.coprime_of_dvd fun p hp hpa hpd => hp.not_dvd_one ((h1.dvd_iff hpd).mp hpa)
  let : NeZero (q*d) := ⟨mul_ne_zero hq.ne_zero h0⟩
  obtain ⟨S,hs,h⟩ := primes_residue ((ZMod.isUnit_iff_coprime _ _).mpr hc) B
  have he (l : ℕ) (hl : l ∈ S) : l ≡ a [MOD q*d] :=
    (ZMod.natCast_eq_natCast_iff ..).mp (h l hl).2
  refine ⟨S,hs,fun l hl => ⟨(h l hl).1,(freeAt_residue (h l hl).1).mpr ?_⟩,fun l hl => ?_⟩
  · rw [(ZMod.natCast_eq_natCast_iff ..).mpr (((he l hl).of_dvd (dvd_mul_right q d)).trans ha)]
    exact two_free hq2
  exact (Nat.modEq_iff_dvd' (h l hl).1.one_lt.le).mp
    (((he l hl).of_dvd (dvd_mul_left d q)).trans h1).symm

lemma free_var_eventually {q : ℕ} (hq : q.Prime) (hq2 : 2 < q)
    {S : Finset ℕ} (hs : FreePrimes q S) :
    ∀ᶠ X in atTop, divVar S (freeSet q X) ≤ 2 * mass S * mass (freeSet q X) := by
  filter_upwards [(free_mass_top hq hq2).eventually (eventually_ge_atTop (2*(S.card:ℝ)))]
    with X hx
  exact (divVar_upper hq hs).trans (by
    linarith only [mul_le_mul_of_nonneg_left (show 2*(S.card:ℝ) ≤ mass (freeSet q X) from hx)
      (mass_nonneg S)])
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

def freeSlow (q d X : ℕ) := (freeSet q X).filter (fun m => ¬d ∣ carmichael m)

lemma freeSlow_miss {q d l X m : ℕ} (hm : m ∈ freeSlow q d X) (hl : l.Prime)
    (hd : d ∣ l-1) : ¬l ∣ m := by
  rw [←lam_prime_all hl] at hd
  exact fun h => (mem_filter.mp hm).2 (hd.trans (carmichael_dvd h))

lemma freeSlow_small {q d : ℕ} (hq : q.Prime) (hq2 : 2 < q) (hd : ¬q ∣ d)
    {B : ℝ} (hb : 0 < B) :
    ∀ᶠ X in atTop, B * mass (freeSlow q d X) ≤ mass (freeSet q X) := by
  obtain ⟨S,hs,hf,h⟩ := force_primes hq hq2 hd (2*B)
  filter_upwards [free_var_eventually hq hq2 hf] with X hx
  have h0 := divVar_mono S (show freeSlow q d X ⊆ freeSet q X from filter_subset ..)
  rw [divVar_nodiv (fun m hm l hl => freeSlow_miss hm (hf l hl).1 (h l hl))] at h0
  apply le_of_mul_le_mul_left _ (show 0 < 2*mass S by linarith)
  linarith only [h0.trans hx,mul_le_mul_of_nonneg_right hs.le
    (mul_nonneg (mass_nonneg S) (mass_nonneg (freeSlow q d X)))]

lemma lam_preserved {l m : ℕ} (hl : l.Prime) (hn : ¬l ∣ m) (hd : l-1 ∣ carmichael m) :
    carmichael (l*m) = carmichael m := by
  rw [carmichael_mul (hl.coprime_iff_not_dvd.mpr hn),lam_prime_all hl]
  exact Nat.dvd_antisymm (Nat.lcm_dvd hd dvd_rfl) (Nat.dvd_lcm_right ..)
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

def relClass {q : ℕ} (a : ZMod q) (X : ℕ) :=
  (freeSet q X).filter (fun m => a*m = (carmichael m:ZMod q))

lemma relClass_sub {q : ℕ} (a : ZMod q) (X : ℕ) : relClass a X ⊆ freeSet q X :=
  filter_subset ..

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma many_movers {q : ℕ} {a b : ZMod q} (hq : q.Prime)
    (ha : a ≠ 0) (hb : b ≠ 0) (hne : a ≠ b) (B : ℝ) :
    ∃ S : Finset ℕ, B^2 ≤ mass S ∧ FreePrimes q S ∧ ∀ l ∈ S, b*l = a ∧ B ≤ (l:ℝ) := by
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨N,hn⟩ := exists_nat_gt B
  obtain ⟨T,ht,hf,hr⟩ := freePrimes_residue hq (div_ne_zero ha hb)
    (mt (div_eq_one_iff_eq hb).mp hne) (B^2+mass (range N))
  have hs : T ⊆ T \ range N ∪ range N := by
    intro l hl
    by_cases h : l ∈ range N
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_sdiff.mpr ⟨hl,h⟩)
  refine ⟨T \ range N,by linarith only [ht,(mass_mono hs).trans (mass_union_le ..)],
    fun l hl => hf l (mem_sdiff.mp hl).1,?_⟩
  intro l hl
  obtain ⟨hl,h⟩ := mem_sdiff.mp hl
  exact ⟨by rw [hr l hl,mul_div_cancel₀ _ hb],hn.le.trans
    (Nat.cast_le.mpr (le_of_not_gt (mt mem_range.mpr h)))⟩
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

def dropped (q X : ℕ) := (Icc 1 X).filter (fun k => q ∣ k ∧ ¬q ∣ carmichael k)

lemma free_of_dropped {q m : ℕ} (hq : q.Prime) (hq2 : 2 < q)
    (h : ¬q ∣ carmichael (q*m)) : FreeAt q m := by
  refine ⟨fun hd => h ?_,fun hd => h (hd.trans (carmichael_dvd (dvd_mul_left ..)))⟩
  apply dvd_trans _ (carmichael_dvd (show q^2 ∣ q*m by rw [sq]; exact mul_dvd_mul_left _ hd))
  rw [odd_prime_sq hq hq2.ne']
  exact dvd_mul_right ..

lemma dropped_of_free {q m : ℕ} (hq : q.Prime) (h : FreeAt q m) :
    ¬q ∣ carmichael (q*m) := by
  rw [carmichael_mul (hq.coprime_iff_not_dvd.mpr h.1),lam_prime_all hq]
  intro hd
  have hh := hq.dvd_mul.mp (hd.trans (Nat.lcm_dvd_mul _ _))
  exact (Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hq.one_lt)
    (Nat.sub_lt hq.pos one_pos)) (hh.resolve_right h.2)

lemma dropped_image {q : ℕ} (hq : q.Prime) (hq2 : 2 < q) (X : ℕ) :
    dropped q X = (freeSet q (X/q)).image (q*·) := by
  ext n
  rw [dropped,mem_filter,mem_Icc,mem_image]
  constructor
  · rintro ⟨⟨_,hx⟩,⟨m,rfl⟩,h⟩
    exact ⟨m,freeSet_mem.mpr ⟨free_of_dropped hq hq2 h,(Nat.le_div_iff_mul_le hq.pos).mpr
      (by rwa [mul_comm])⟩,rfl⟩
  rintro ⟨m,hm,rfl⟩
  obtain ⟨hm,hx⟩ := freeSet_mem.mp hm
  exact ⟨⟨Nat.mul_pos hq.pos hm.pos,(mul_comm ..).le.trans
    ((Nat.le_div_iff_mul_le hq.pos).mp hx)⟩,dvd_mul_right ..,dropped_of_free hq hm⟩

lemma relClass_one {q X m : ℕ} (hm : m ∈ Icc 1 X) :
    m ∈ relClass (1:ZMod q) X ↔ FreeAt q m ∧ q ∣ gapPrime m := by
  have h := lam_le_self (mem_Icc.mp hm).1
  rw [relClass,mem_filter,freeSet_mem,one_mul,gapPrime,← Nat.modEq_iff_dvd' h,
    ←ZMod.natCast_eq_natCast_iff]
  exact ⟨fun hh => ⟨hh.1.1,hh.2.symm⟩,fun hh => ⟨⟨hh.1,(mem_Icc.mp hm).2⟩,hh.2.symm⟩⟩
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

noncomputable def skipDiv (q n : ℕ) : ℝ := if q ∣ n then 0 else 1

lemma skipDiv_period (q : ℕ) : PeriodicTest q (skipDiv q) := by
  intro m n h
  simp only [skipDiv,h.dvd_iff (dvd_refl q)]

lemma skipDiv_difference {q X m : ℕ} (hm : m ∈ Icc 1 X) :
    skipDiv q m - skipDiv q (gapPrime m) =
      (if m ∈ relClass (1:ZMod q) X then 1 else 0) -
      (if m ∈ dropped q X then 1 else 0) := by
  simp only [relClass_one hm,dropped,mem_filter,and_iff_right hm,FreeAt]
  by_cases h : q ∣ carmichael m
  · rw [(skipDiv_period q _ _ (gap_mod_fixed (mem_Icc.mp hm).1 h)),sub_self]
    simp [h]
  by_cases hd : q ∣ m
  · have he : ¬q ∣ gapPrime m := by
      intro hf
      apply h
      have hu := Nat.dvd_sub hd hf
      rwa [gapPrime,Nat.sub_sub_self (lam_le_self (mem_Icc.mp hm).1)] at hu
    simp [skipDiv,h,hd,he]
  by_cases hf : q ∣ gapPrime m <;> simp [skipDiv,h,hd,hf]

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

open OMA.TotientPrimePairs

lemma smoothMass_nonneg (M : ℕ) (S : Finset ℕ) : 0 ≤ smoothMass M S :=
  sum_nonneg fun _ _ => by positivity

lemma smoothMass_union (M : ℕ) (S T : Finset ℕ) (ht : ∀ p ∈ T, Nat.Prime p) :
    smoothMass M (S ∪ T) ≤ smoothMass M S * smoothRatio T := by
  induction T using Finset.induction_on with
  | empty => simp [smoothRatio]
  | @insert p T h ih =>
    have hp := ht p (mem_insert_self ..)
    have hh := ih (fun _ hl => ht _ (mem_insert_of_mem hl))
    apply le_of_mul_le_mul_left _ (primeEulerFactor_bounds hp).1
    rw [mul_left_comm _ (smoothMass M S),(smoothRatio_step hp h).1,union_insert]
    refine le_trans ?_ hh
    by_cases hs : p ∈ S ∪ T
    · rw [insert_eq_of_mem hs]
      exact mul_le_of_le_one_left (smoothMass_nonneg ..) (primeEulerFactor_bounds hp).2
    exact mass_step M hp hs

def forbidden (q X : ℕ) := insert q (apPrimes X q)

lemma forbidden_prime {q : ℕ} (hq : q.Prime) (X : ℕ) :
    ∀ p ∈ forbidden q X, Nat.Prime p := by
  intro p hp
  obtain rfl|h := mem_insert.mp hp
  · exact hq
  exact (Nat.mem_primesLE.mp (mem_filter.mp h).1).2

lemma freeSet_smooth {q : ℕ} (hq : q.Prime) (X : ℕ) :
    freeSet q X = smoothPart X (Nat.primesLE X \ forbidden q X) := by
  ext n
  rw [freeSet,mem_filter,mem_Icc,smoothPart_spec]
  apply and_congr_right
  intro hn
  rw [freeAt_support hq hn.1]
  constructor
  · intro h p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have h1 := (freeAt_prime hpr).mp (h _ hp)
    refine mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primeFactors hp).trans hn.2,hpr⟩,?_⟩
    intro hf
    obtain hh|hh := mem_insert.mp hf
    · exact h1.1 (hh.symm ▸ dvd_rfl)
    exact h1.2 (mem_filter.mp hh).2
  intro h p hp
  obtain ⟨ht,hu⟩ := mem_sdiff.mp (h hp)
  have hpr := Nat.prime_of_mem_primeFactors hp
  exact (freeAt_prime hpr).mpr ⟨fun hd => hu (mem_insert.mpr (Or.inl
    ((Nat.prime_dvd_prime_iff_eq hq hpr).mp hd).symm)),
    fun hd => hu (mem_insert_of_mem (mem_filter.mpr ⟨ht,hd⟩))⟩

lemma freeSet_product {q X : ℕ} (hq : q.Prime) (hx : 0 < X) :
    Real.log X ≤ mass (freeSet q X) * Real.exp (2 + mass (forbidden q X)) := by
  let S := Nat.primesLE X \ forbidden q X
  have hs : Icc 1 X ⊆ smoothPart X (S ∪ forbidden q X) := by
    intro n hn
    refine smoothPart_spec.mpr ⟨mem_Icc.mp hn,fun p hp => ?_⟩
    by_cases h : p ∈ forbidden q X
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primeFactors hp).trans
      (mem_Icc.mp hn).2,Nat.prime_of_mem_primeFactors hp⟩,h⟩)
  have h := forbidden_prime hq X
  have ht := (smoothMass_union X S _ h).trans (mul_le_mul_of_nonneg_left
    (fee_upper h) (smoothMass_nonneg ..))
  rw [freeSet_smooth hq]
  refine ((mass_sides hx).1.trans (mass_mono hs)).trans ?_
  simpa only [mass,one_div,smoothMass,S] using ht
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma forbidden_mass {q : ℕ} (hq : q.Prime) (X : ℕ) :
    mass (forbidden q X) ≤ 1 + mass (apPrimes X q) := by
  have he : forbidden q X = {q} ∪ apPrimes X q := by simp [forbidden]
  rw [he]
  refine (mass_union_le ..).trans (add_le_add ?_ le_rfl)
  simp only [mass,sum_singleton]
  exact div_le_self (by norm_num) (by exact_mod_cast hq.pos)

lemma forbidden_exp {q : ℕ} (hq : q.Prime) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      Real.exp (2 + mass (forbidden q X)) ≤ C*(Real.log X)^((q.totient:ℝ)⁻¹) := by
  obtain ⟨B,hb⟩ := fixed_mass hq.pos
  have hp := Nat.totient_pos.mpr hq.pos
  let t := (q.totient:ℝ)⁻¹
  have ht : 0 < t := by unfold t;positivity
  refine ⟨Real.exp (3+(7+B)*t),Real.exp_pos _,?_⟩
  have hx : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2,hx.eventually (eventually_ge_atTop 1)] with X hn hl
  have h1 := (abs_le.mp (hb X hn)).2
  have he : t*q.totient = 1 := inv_mul_cancel₀ (by positivity)
  rw [Real.rpow_def_of_pos (show 0 < Real.log X by linarith),←Real.exp_add,Real.exp_le_exp]
  change _ ≤ 3 + (7+B)*t + _*t
  linarith only [forbidden_mass hq X,mul_le_mul_of_nonneg_right h1 ht.le,
    mul_le_mul_of_nonneg_right (mass_loglog hn hl) ht.le,
    congrArg (fun t : ℝ => t*mass (apPrimes X q)) he]

lemma free_mass_lower {q : ℕ} (hq : q.Prime) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      (Real.log X)^((1:ℝ)-(q.totient:ℝ)⁻¹) ≤ C*mass (freeSet q X) := by
  obtain ⟨C,hc,h⟩ := forbidden_exp hq
  refine ⟨C,hc,?_⟩
  filter_upwards [h,eventually_ge_atTop 2] with X hx hn
  have hp := Real.log_pos (by exact_mod_cast hn : (1:ℝ) < X)
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hp ((q.totient:ℝ)⁻¹))
  rw [←Real.rpow_add hp,sub_add_cancel,Real.rpow_one,mul_right_comm,mul_comm _ (mass _)]
  exact (freeSet_product hq (by omega : 0 < X)).trans (mul_le_mul_of_nonneg_left hx (mass_nonneg _))

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

def screen (T : Finset ℕ) (m : ℕ) := ∀ p ∈ T, ¬p ∣ m
instance decScreen (T : Finset ℕ) (m : ℕ) : Decidable (screen T m) := by
  unfold screen; infer_instance

def screened (T A : Finset ℕ) := A.filter (screen T)
noncomputable def sieveBit (T : Finset ℕ) (n : ℕ) : ℝ := if screen T n then 1 else 0

lemma screened_sub (T A : Finset ℕ) : screened T A ⊆ A := filter_subset ..

lemma screen_down {T : Finset ℕ} {m n : ℕ} (h : screen T n) (hd : m ∣ n) : screen T m :=
  fun p hp h' => h p hp (h'.trans hd)

lemma screen_mul {T : Finset ℕ} {l m : ℕ} (ht : ∀ p ∈ T, Nat.Prime p) (hl : Nat.Prime l)
    (h : l ∉ T) (hm : screen T m) : screen T (l*m) := by
  intro p hp hd
  have he := (Nat.prime_dvd_prime_iff_eq (ht p hp) hl).mp
    (((ht p hp).dvd_mul.mp hd).resolve_right (hm p hp))
  exact h (he ▸ hp)

lemma sieveBit_insert (T : Finset ℕ) (l n : ℕ) :
    sieveBit (insert l T) n = sieveBit T n * skipDiv l n := by
  have h : screen (insert l T) n ↔ ¬l ∣ n ∧ screen T n := by simp [screen]
  simp only [sieveBit,h,skipDiv]
  split_ifs <;> simp_all

lemma screened_mass_insert (T : Finset ℕ) (q X : ℕ) {p : ℕ} (hp : p.Prime) :
    (1-1/(p:ℝ))*mass (screened T (freeSet q X)) ≤
      mass (screened (insert p T) (freeSet q X)) := by
  let A := screened T (freeSet q X)
  have h1 : A ⊆ screened (insert p T) (freeSet q X) ∪ partDvd A p := by
    intro n hn
    by_cases hd : p ∣ n
    · exact mem_union_right _ (mem_filter.mpr ⟨hn,hd⟩)
    obtain ⟨hn,hs⟩ := mem_filter.mp hn
    exact mem_union_left _ (mem_filter.mpr ⟨hn,by simpa [screen] using And.intro hd hs⟩)
  have h2 : partDvd A p ⊆ A.image (p*·) := by
    intro n hn
    obtain ⟨hn,m,rfl⟩ := mem_filter.mp hn
    obtain ⟨hn,hs⟩ := mem_filter.mp hn
    obtain ⟨hf,hx⟩ := freeSet_mem.mp hn
    exact mem_image.mpr ⟨m,mem_filter.mpr ⟨freeSet_mem.mpr ⟨hf.down (dvd_mul_left ..),
      (Nat.le_mul_of_pos_left m hp.pos).trans hx⟩,screen_down hs (dvd_mul_left ..)⟩,rfl⟩
  have hu := mass_mono h2
  rw [mass_scaling _ hp.pos] at hu
  rw [sub_mul,one_mul,one_div,inv_mul_eq_div]
  change mass A - mass A/p ≤ _
  linarith only [hu,(mass_mono h1).trans (mass_union_le ..)]
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

open OMA.TotientPrimePairs

lemma screened_lower {T : Finset ℕ} (ht : ∀ p ∈ T, Nat.Prime p) (q X : ℕ) :
    cutRate T * mass (freeSet q X) ≤ mass (screened T (freeSet q X)) := by
  induction T using Finset.induction_on with
  | empty => simp [screened,cutRate,filter_eq_self.mpr (show ∀ n ∈ freeSet q X, screen ∅ n by simp [screen])]
  | @insert p T hp ih =>
    have h := ht p (mem_insert_self ..)
    rw [cutRate,prod_insert hp,mul_assoc]
    refine (mul_le_mul_of_nonneg_left (ih (fun _ hl => ht _ (mem_insert_of_mem hl)))
      (primeEulerFactor_bounds h).1.le).trans ?_
    simpa only [primeEulerFactor,one_div] using screened_mass_insert T q X h

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma slowLam_recip {d : ℕ} (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    mass (slowLam X d) ≤ C*(Real.log X)^((1:ℝ)-(d.totient:ℝ)⁻¹) := by
  have hp : 0 < d := by omega
  have hφ : (1:ℝ) ≤ d.totient := by exact_mod_cast Nat.totient_pos.mpr hp
  let t := (d.totient:ℝ)⁻¹
  have ht : 0 < t := inv_pos.mpr (by linarith)
  have ht1 : t ≤ 1 := inv_le_one_of_one_le₀ hφ
  obtain ⟨B,hb⟩ := fixed_mass hp
  have h0 : 0 < Real.log 4 + 5 := by linarith [Real.log_pos (by norm_num : (1:ℝ)<4)]
  refine ⟨Real.exp (9+t*B),by positivity,?_⟩
  have hx : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2,hx.eventually (eventually_ge_atTop 1)] with X hn hl
  have hx0 : 0 < Real.log X := by linarith
  have h1 := (abs_le.mp (hb X hn)).1
  have h2 := mul_le_mul_of_nonneg_left h1 ht.le
  have he : t*d.totient = 1 := inv_mul_cancel₀ (by linarith)
  have hu : mass (slowLam X d) ≤ Real.exp (9+t*B) * (Real.log X)^(1-t) := by
    refine (slowLam_mass (by omega) hd).trans ?_
    rw [Real.rpow_def_of_pos hx0,←Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith only [h2,mul_le_mul_of_nonneg_left (mass_loglog hn hl) (sub_nonneg.mpr ht1),
      congrArg (fun x : ℝ => x*mass (apPrimes X d)) he,ht]
  exact hu

lemma slowLam_negligible {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    {B : ℝ} (hb : 0 < B) :
    ∀ᶠ X : ℕ in atTop, B * mass (slowLam X p) ≤ mass (freeSet q X) := by
  obtain ⟨C,hc,hC⟩ := slowLam_recip hp.two_le
  obtain ⟨D,hd,hD⟩ := free_mass_lower hq
  have h0 : (0:ℝ) < p.totient := by exact_mod_cast Nat.totient_pos.mpr hp.pos
  have h1 : (p.totient:ℝ) < q.totient := by
    rw [Nat.totient_prime hp,Nat.totient_prime hq]
    exact_mod_cast Nat.sub_lt_sub_right (by have := hp.two_le; omega : 1 ≤ p) hpq
  have h2 : 0 < (p.totient:ℝ)⁻¹ - (q.totient:ℝ)⁻¹ := sub_pos.mpr
    (by simpa only [one_div] using one_div_lt_one_div_of_lt h0 h1)
  have hx : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hC,hD,hx.eventually (eventually_gt_atTop 0),
    ((tendsto_rpow_atTop h2).comp hx).eventually (eventually_ge_atTop (D*B*C))]
    with X hu hl hpX hh
  change D*B*C ≤ Real.log X^((p.totient:ℝ)⁻¹-(q.totient:ℝ)⁻¹) at hh
  apply le_of_mul_le_mul_left _ hd
  refine le_trans ?_ hl
  rw [←mul_assoc]
  refine (mul_le_mul_of_nonneg_left hu (by positivity)).trans ?_
  rw [←mul_assoc]
  refine (mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg (log_nat_nonneg _) _)).trans_eq ?_
  rw [←Real.rpow_add hpX]
  congr 1
  ring

def stale (T : Finset ℕ) (X : ℕ) := T.biUnion (slowLam X)

lemma stale_small {q : ℕ} (hq : q.Prime) {T : Finset ℕ}
    (ht : ∀ p ∈ T, Nat.Prime p ∧ p < q) {B : ℝ} (hb : 0 < B) :
    ∀ᶠ X in atTop, B * mass (stale T X) ≤ mass (freeSet q X) := by
  by_cases he : T = ∅
  · subst T
    exact Eventually.of_forall fun X => by simpa [stale,mass] using mass_nonneg (freeSet q X)
  have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr he)
  have hu : ∀ᶠ X in atTop, ∀ p ∈ T, (T.card:ℝ)*B*mass (slowLam X p) ≤ mass (freeSet q X) :=
    (eventually_all_finset T).mpr fun p h => slowLam_negligible (ht p h).1 hq (ht p h).2
      (by positivity)
  filter_upwards [hu] with X hx
  have h := sum_le_sum hx
  rw [←mul_sum,sum_const,nsmul_eq_mul,mul_assoc] at h
  exact (mul_le_mul_of_nonneg_left (mass_biUnion_le _ _) hb.le).trans
    (le_of_mul_le_mul_left h (by positivity))
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma sieveBit_stable {T : Finset ℕ} {X n : ℕ} (hn : n ∈ Icc 1 X)
    (h : n ∉ stale T X) : sieveBit T (gapPrime n) = sieveBit T n := by
  have he (p : ℕ) (hp : p ∈ T) : p ∣ gapPrime n ↔ p ∣ n := by
    have h' : p ∣ carmichael n :=
      by_contra fun hd => h (mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hn,hd⟩⟩)
    exact (gap_mod_fixed (mem_Icc.mp hn).1 h').dvd_iff dvd_rfl
  have hh : screen T (gapPrime n) ↔ screen T n :=
    forall_congr' fun p => forall_congr' fun hp => not_congr (he p hp)
  simp only [sieveBit,hh]

lemma sieveBit_diff (T : Finset ℕ) (m n : ℕ) :
    |sieveBit T m - sieveBit T n| ≤ 1 := by
  unfold sieveBit
  split_ifs <;> norm_num

lemma stale_sub (T : Finset ℕ) (X : ℕ) : stale T X ⊆ Icc 1 X := by
  intro n hn
  obtain ⟨p,_,hp⟩ := mem_biUnion.mp hn
  exact (mem_filter.mp hp).1

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

def missingRough (Z X : ℕ) := screened (Nat.primesLE Z) (absentRange X)

lemma missingRough_mem {Z X n : ℕ} :
    n ∈ missingRough Z X ↔ n ∈ absentRange X ∧ ∀ p, Nat.Prime p → p ∣ n → Z < p := by
  rw [missingRough,screened,mem_filter]
  apply and_congr_right
  intro _
  exact ⟨fun h p hp hd => lt_of_not_ge fun he => h p (Nat.mem_primesLE.mpr ⟨he,hp⟩) hd,
    fun h p hp hd => (h p (Nat.mem_primesLE.mp hp).2 hd).not_ge (Nat.mem_primesLE.mp hp).1⟩

lemma missingRough_anti {Z W : ℕ} (hz : Z ≤ W) (X : ℕ) :
    missingRough W X ⊆ missingRough Z X := by
  intro n hn
  rw [missingRough_mem] at hn ⊢
  exact ⟨hn.1,fun p hp hd => hz.trans_lt (hn.2 p hp hd)⟩

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma one_seen {X : ℕ} (hx : 2 ≤ X) : 1 ∉ absentRange X := by
  intro hn
  apply (mem_sdiff.mp hn).2
  exact mem_image.mpr ⟨2,mem_Icc.mpr ⟨by decide,hx⟩,by
    rw [gapPrime,lam_prime_all Nat.prime_two]⟩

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

lemma rough_pair {Z X n : ℕ} (hx : 2 ≤ X) (hz : X ≤ Z^3)
    (hm : n ∈ missingRough Z X) (hc : ¬n.Prime) :
    ∃ p ∈ primeSlice Z X.sqrt, ∃ r ∈ primeSlice Z (X/p), p*r = n := by
  obtain ⟨hn,h⟩ := missingRough_mem.mp hm
  obtain ⟨hl,hu⟩ := mem_Icc.mp (mem_sdiff.mp hn).1
  have h1 : n ≠ 1 := fun e => one_seen hx (e ▸ hn)
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime h1
  have hd : p ∣ n := Nat.minFac_dvd n
  have hpZ := h p hp hd
  have hs : p^2 ≤ n := Nat.minFac_sq_le_self hl hc
  refine ⟨p,mem_primeSlice.mpr ⟨hpZ,Nat.le_sqrt'.mpr (hs.trans hu),hp⟩,n/p,?_,
    Nat.mul_div_cancel' hd⟩
  have hd' : n/p ∣ n := Nat.div_dvd_of_dvd hd
  have h1' : 1 < n/p := hp.one_lt.trans_le ((Nat.le_div_iff_mul_le hp.pos).mpr (by rwa [←sq]))
  have hr : (n/p).Prime := by
    by_contra h'
    have hh := rough_square h1' h' (fun _ hl ht => h _ hl (ht.trans hd'))
    have h₀ : Z^3 < n := by
      rw [pow_succ]
      exact (Nat.mul_lt_mul_of_lt_of_le hh hpZ.le (by omega)).trans_eq (Nat.div_mul_cancel hd)
    exact h₀.not_ge (hu.trans hz)
  exact mem_primeSlice.mpr ⟨h _ hr hd',Nat.div_le_div_right hu,hr⟩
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

lemma primeSlice_card {Z : ℕ} (hz : 0 < Z) (Y : ℕ) :
    ((primeSlice Z Y).card:ℝ) * Real.log Z ≤ 3*Y := by
  rw [←nsmul_eq_mul,←sum_const]
  refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg
    (show primeSlice Z Y ⊆ Nat.primesLE Y from sdiff_subset) (fun _ _ _ => log_nat_nonneg _)).trans
    (theta_prime_sum Y))
  exact sum_le_sum fun p hp =>
    Real.log_le_log (by positivity) (Nat.cast_le.mpr (mem_primeSlice.mp hp).1.le)

def roughPairs (Z X : ℕ) :=
  (primeSlice Z X.sqrt).biUnion fun p => (primeSlice Z (X/p)).image (p*·)

lemma roughPairs_bound {Z : ℕ} (hz : 0 < Z) (X : ℕ) :
    ((roughPairs Z X).card:ℝ) * Real.log Z ≤ 3*X * mass (primeSlice Z X.sqrt) := by
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_biUnion_le :
    (roughPairs Z X).card ≤ ∑ p ∈ primeSlice Z X.sqrt,
      ((primeSlice Z (X/p)).image (p*·)).card)) (log_nat_nonneg _)).trans ?_
  rw [Nat.cast_sum,sum_mul,mass,mul_sum]
  apply sum_le_sum
  intro p hp
  have h := (mem_primeSlice.mp hp).2.2.pos
  refine ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_image_le)
    (log_nat_nonneg _)).trans (primeSlice_card hz _)).trans ?_
  rw [mul_one_div,le_div_iff₀ (by positivity),mul_assoc]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.div_mul_le_self X p) (by positivity)
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma slice_log_sqrt {Z X : ℕ} (hz : 0 < Z) (h : Z^2 ≤ X) :
    2*Real.log X.sqrt ≤ Real.log X := by
  have h1 := hz.trans_le (Nat.le_sqrt'.mpr h)
  have ht := Real.log_le_log (by positivity : 0 < (X.sqrt:ℝ)^2)
    (by exact_mod_cast Nat.le_sqrt'.mp (le_refl X.sqrt) : (X.sqrt:ℝ)^2 ≤ X)
  simpa using (by rw [Real.log_pow] at ht; norm_num at ht; exact ht)

lemma roughPairs_area {Z X : ℕ} (hz : 0 < Z) (h : Z^2 ≤ X) :
    ((roughPairs Z X).card:ℝ) * (Real.log Z)^2 ≤
      3*X*((Real.log X-2*Real.log Z)/2+sliceCost) := by
  rw [sq,←mul_assoc]
  refine (mul_le_mul_of_nonneg_right (roughPairs_bound hz X) (log_nat_nonneg _)).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [primeSlice_mass hz (Nat.le_sqrt'.mpr h),slice_log_sqrt hz h]

lemma heightLog_cube {Z X : ℕ} (hx : 2 ≤ X) (h : X ≤ Z^3) :
    heightLog X ≤ 6*Real.log Z := by
  have hp : 0 < X := by omega
  have hh := Real.log_le_log (by positivity : (0:ℝ)<X)
    (by exact_mod_cast h : (X:ℝ) ≤ (Z:ℝ)^3)
  rw [Real.log_pow] at hh
  rw [heightLog,Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
  norm_num at hh ⊢
  linarith only [hh,Real.log_le_log (by norm_num : (0:ℝ)<2) (by exact_mod_cast hx : (2:ℝ) ≤ X)]

lemma roughPairs_height {Z X : ℕ} (hx : 2 ≤ X) (h1 : Z^2 ≤ X) (h2 : X ≤ Z^3) :
    ((roughPairs Z X).card:ℝ) * (heightLog X)^2 ≤
      108*X*((Real.log X-2*Real.log Z)/2+sliceCost) := by
  have hz : 0 < Z := Nat.pos_of_ne_zero (by intro h;subst Z;norm_num at h2;omega)
  have hh := pow_le_pow_left₀ (show 0 ≤ heightLog X from log_nat_nonneg _) (heightLog_cube hx h2) 2
  linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) (roughPairs Z X).card),
    roughPairs_area hz h1]

lemma missingRough_upper {Z X : ℕ} (hx : 2 ≤ X) (h : X ≤ Z^3) :
    (missingRough Z X).card ≤ (unseenPrimes X).card + (roughPairs Z X).card := by
  refine le_trans (card_le_card ?_) (card_union_le ..)
  intro n hn
  by_cases hp : n.Prime
  · exact mem_union_left _ (absent_sub X (mem_filter.mpr ⟨(missingRough_mem.mp hn).1,hp⟩))
  obtain ⟨p,hpp,r,hr,rfl⟩ := rough_pair hx h hn hp
  exact mem_union_right _ (mem_biUnion.mpr ⟨p,hpp,mem_image.mpr ⟨r,hr,rfl⟩⟩)
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

def closeCut (β : ℝ) (Z X : ℕ) :=
  Z^2 ≤ X ∧ X ≤ Z^3 ∧ Real.log X-2*Real.log Z ≤ heightLog X^β

lemma roughPairs_small {β δ C : ℝ} (hb : 0 ≤ β) (hd : β < δ) (hc : 0 < C) :
    ∀ᶠ X : ℕ in atTop, ∀ Z, closeCut β Z X →
      C * (roughPairs Z X).card * heightLog X^2 ≤ X * heightLog X^δ := by
  have ht := (tendsto_rpow_atTop (sub_pos.mpr hd)).comp heightLog_top
  filter_upwards [eventually_ge_atTop 2,heightLog_top.eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_ge_atTop (C*108*(1+sliceCost)))] with X hx hl hh
  intro Z hz
  change C*108*(1+sliceCost) ≤ heightLog X^(δ-β) at hh
  have hp : 0 < heightLog X := by linarith
  have h1 := Real.one_le_rpow hl hb
  have h2 : (Real.log X-2*Real.log Z)/2+sliceCost ≤ (1+sliceCost)*heightLog X^β := by
    linarith only [h1,hz.2.2,mul_le_mul_of_nonneg_left h1 sliceCost_pos.le]
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left ((roughPairs_height hx hz.1 hz.2.1).trans
    (mul_le_mul_of_nonneg_left h2 (by positivity))) hc.le).trans ?_
  calc
    _ = X * (C*108*(1+sliceCost) * heightLog X^β) := by ring
    _ ≤ X * (heightLog X^(δ-β) * heightLog X^β) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh (by positivity)) (by positivity)
    _ = _ := by rw [←Real.rpow_add hp,sub_add_cancel]

lemma missingRough_small (hf : {n : ℕ | 1 ≤ n ∧ a n = prime n ^ 2}.Finite)
    {β δ C : ℝ} (hb : 0 ≤ β) (hd : β < δ) (hc : 0 < C) :
    ∀ᶠ X : ℕ in atTop, ∀ Z, closeCut β Z X →
      C * (missingRough Z X).card * heightLog X^2 ≤ X * heightLog X^δ := by
  have h2 : 0 < 2*C := by positivity
  filter_upwards [eventually_ge_atTop 2,roughPairs_small hb hd h2,
    unseen_small hf (hb.trans_lt hd) h2] with X hx hu hh
  intro Z hz
  have h : ((missingRough Z X).card:ℝ) ≤ (unseenPrimes X).card + ((roughPairs Z X).card:ℝ) :=
    by exact_mod_cast missingRough_upper hx hz.2.1
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hc.le)
    (sq_nonneg (heightLog X)),hu Z hz,hh]

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

def sieveDrop (X p : ℕ) := missingRough (p-1) X \ missingRough p X

lemma drop_mem {X p m : ℕ} :
    m ∈ sieveDrop X p ↔ m ∈ missingRough (p-1) X ∧ p.Prime ∧ p ∣ m := by
  rw [sieveDrop,Finset.mem_sdiff]
  apply and_congr_right
  intro hm
  obtain ⟨ha,h⟩ := missingRough_mem.mp hm
  rw [missingRough_mem,and_iff_right ha]
  constructor
  · intro h'
    push Not at h'
    obtain ⟨l,hl,hd,hu⟩ := h'
    have := h l hl hd
    have he : l = p := by omega
    exact he ▸ And.intro hl hd
  exact fun hh h' => lt_irrefl _ (h' p hh.1 hh.2)

lemma drop_prime {X p : ℕ} (hp : ¬p.Prime) : sieveDrop X p = ∅ :=
  eq_empty_of_forall_notMem fun _ h => hp (drop_mem.mp h).2.1

lemma drop_card (X p : ℕ) :
    (sieveDrop X p).card + (missingRough p X).card = (missingRough (p-1) X).card :=
  card_sdiff_add_card_eq_card (missingRough_anti (Nat.sub_le ..) _)

noncomputable def stock (a : ℝ) (X p : ℕ) :=
  ((missingRough p X).card:ℝ) + X/(heightLog X)^a

noncomputable def relLoss (a : ℝ) (X p : ℕ) :=
  (sieveDrop X p).card / stock a X p

noncomputable def extraLoss (a : ℝ) (X p : ℕ) :=
  max (relLoss a X p - 1/(p:ℝ)) 0

lemma stock_pos (a : ℝ) {X : ℕ} (hx : 0 < X) (p : ℕ) : 0 < stock a X p := by
  have hp : 0 < heightLog X := Real.log_pos (by exact_mod_cast (by omega : 1 < 2*X))
  unfold stock; positivity

lemma stock_step (a : ℝ) (X p : ℕ) :
    stock a X (p-1) = stock a X p + (sieveDrop X p).card := by
  rw [stock,stock,←drop_card X p,Nat.cast_add]
  ring

lemma relLoss_nonprime (a : ℝ) (X : ℕ) {p : ℕ} (hp : ¬p.Prime) :
    relLoss a X p = 0 := by simp [relLoss,drop_prime hp]

lemma stock_log (a : ℝ) {X : ℕ} (hx : 0 < X) (p : ℕ) :
    Real.log (stock a X (p-1)) - Real.log (stock a X p) ≤ relLoss a X p := by
  have hp := stock_pos a hx p
  have h := Real.log_le_sub_one_of_pos (div_pos (stock_pos a hx (p-1)) hp)
  rw [Real.log_div (stock_pos a hx (p-1)).ne' hp.ne'] at h
  refine h.trans_eq ?_
  rw [stock_step,add_div,div_self hp.ne',relLoss]
  ring
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma primeSlice_filter (Z Y : ℕ) :
    primeSlice Z Y = (Ioc Z Y).filter Nat.Prime := by
  ext p
  rw [mem_primeSlice,mem_filter,mem_Ioc]
  tauto

lemma stock_telescoping (a : ℝ) {X Z Y : ℕ} (hx : 0 < X) (hz : Z ≤ Y) :
    Real.log (stock a X Z) - Real.log (stock a X Y) ≤
      ∑ p ∈ primeSlice Z Y, relLoss a X p := by
  have he : ∑ p ∈ primeSlice Z Y, relLoss a X p = ∑ p ∈ Ioc Z Y, relLoss a X p := by
    rw [primeSlice_filter,sum_filter]
    exact sum_congr rfl fun p hp => by split <;> simp_all [relLoss_nonprime]
  rw [he]
  clear he
  induction Y, hz using Nat.le_induction with
  | base => simp
  | succ Y hy ih =>
    rw [sum_Ioc_succ_top hy]
    have h := stock_log a hx (Y+1)
    rw [Nat.add_sub_cancel] at h
    linarith only [ih,h]

noncomputable def lossOver (a : ℝ) (X Z Y : ℕ) :=
  ∑ p ∈ primeSlice Z Y, extraLoss a X p

noncomputable def lossEnergy (a : ℝ) (X Z Y : ℕ) :=
  ∑ p ∈ primeSlice Z Y, p * (extraLoss a X p)^2

lemma stock_upper (a : ℝ) {X Z Y : ℕ} (hx : 0 < X) (hz : Z ≤ Y) :
    Real.log (stock a X Z) - Real.log (stock a X Y) ≤
      mass (primeSlice Z Y) + lossOver a X Z Y := by
  rw [mass,lossOver,←sum_add_distrib]
  refine (stock_telescoping a hx hz).trans (sum_le_sum fun p _ => ?_)
  unfold extraLoss
  linarith only [le_max_left (relLoss a X p - 1/(p:ℝ)) 0]

lemma lossEnergy_term (a b : ℝ) (X : ℕ) {p : ℕ} (hp : p.Prime) :
    2*b*extraLoss a X p ≤ b^2*(1/(p:ℝ)) + p*(extraLoss a X p)^2 := by
  have h := hp.pos
  field_simp
  linarith only [sq_nonneg ((p:ℝ)*extraLoss a X p-b)]

lemma lossEnergy_bound (a b : ℝ) (X Z Y : ℕ) :
    2*b*lossOver a X Z Y ≤ b^2*mass (primeSlice Z Y) + lossEnergy a X Z Y := by
  rw [lossOver,lossEnergy,mass,mul_sum,mul_sum,←sum_add_distrib]
  exact sum_le_sum fun _ hp => lossEnergy_term a b X (mem_primeSlice.mp hp).2.2
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

noncomputable def sieveScale (X : ℕ) := Real.log (heightLog X)

lemma sieveScale_top : Tendsto sieveScale atTop atTop :=
  Real.tendsto_log_atTop.comp heightLog_top

lemma primeSlice_log :
    ∀ᶠ X : ℕ in atTop, ∀ Z Y, Y ≤ X → mass (primeSlice Z Y) ≤ sieveScale X+7 := by
  filter_upwards [heightLog_top.eventually (eventually_ge_atTop 1),
    eventually_ge_atTop 1] with X hx hn
  intro Z Y hy
  have hh := mass_loglog (by omega : 2 ≤ 2*X) hx
  exact (mass_mono (sdiff_subset.trans (Nat.primesLE_mono (show Y ≤ 2*X by omega)))).trans hh

lemma stock_small (hf : {n : ℕ | 1 ≤ n ∧ a n = prime n ^ 2}.Finite)
    {a β ε : ℝ} (hb : 0 ≤ β) (ha : a+β ≤ 2) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ Y, closeCut β Y X →
      Real.log (stock a X Y) ≤ Real.log X + (ε-a)*sieveScale X + Real.log 2 := by
  have h : β < 2 + (ε-a) := by linarith
  filter_upwards [missingRough_small hf hb h (show (0:ℝ)<1 by norm_num),
    heightLog_top.eventually (eventually_ge_atTop 1),eventually_ge_atTop 1] with X hu hl hx
  intro Y hy
  have hp : 0 < heightLog X := by linarith
  have hd : ((missingRough Y X).card:ℝ) ≤ X * heightLog X^(ε-a) := by
    apply le_of_mul_le_mul_left _ (show 0 < heightLog X^2 by positivity)
    have hh := hu Y hy
    rw [one_mul,Real.rpow_add hp,Real.rpow_two] at hh
    rw [mul_comm _ ((missingRough Y X).card:ℝ),mul_left_comm]
    exact hh
  have h2 : X / heightLog X^a ≤ X * heightLog X^(ε-a) := by
    rw [div_eq_mul_inv,←Real.rpow_neg hp.le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hl (by linarith))
      (by positivity)
  have hs : stock a X Y ≤ X * heightLog X^(ε-a) * 2 :=
    (add_le_add hd h2).trans_eq (by ring)
  refine (Real.log_le_log (stock_pos a hx Y) hs).trans_eq ?_
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity)
    (by positivity),Real.log_rpow hp,sieveScale]
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma closeCut_bounds {β : ℝ} {Z Y X : ℕ} (hz : Z^3 ≤ X) (h : closeCut β Y X) :
    Z ≤ Y ∧ Y ≤ X :=
  ⟨le_of_not_gt fun hh => (Nat.pow_lt_pow_left hh (by decide : 3 ≠ 0)).not_ge (hz.trans h.2.1),
    (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans h.1⟩

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma sqrt_closeCut : ∀ᶠ X : ℕ in atTop, closeCut 0 X.sqrt X := by
  filter_upwards [sqrt_top.eventually (eventually_ge_atTop 3)] with X hx
  have hu : X < (X.sqrt+1)^2 := Nat.sqrt_lt'.mp (Nat.lt_succ_self _)
  have h₀ : 0 < X.sqrt := by omega
  have hl := Nat.le_sqrt'.mp (le_refl X.sqrt)
  have hX := (pow_pos h₀ 2).trans_le hl
  have h2 : (X.sqrt+1)^2 ≤ 2*X.sqrt^2 := by nlinarith
  have h3 : X ≤ X.sqrt^3 := by
    rw [pow_succ,mul_comm]
    exact (hu.le.trans h2).trans (Nat.mul_le_mul_right _ (by omega))
  refine ⟨hl,h3,?_⟩
  have he := Real.log_le_log (by positivity : (0:ℝ)<X)
    (by exact_mod_cast (hu.le.trans h2) : (X:ℝ) ≤ 2*(X.sqrt:ℝ)^2)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Nat.cast_ofNat] at he
  rw [Real.rpow_zero]
  linarith only [he,Real.log_two_lt_d9]

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma reduction_fiber {d n : ℕ} (hn : 0 < n) (hd : d ∣ n) :
    ∃ J : ℕ, 0 < J ∧ J*d.totient = n.totient ∧ carmichael n ∣ J*carmichael d := by
  have hp := Nat.pos_of_dvd_of_pos hd hn
  let : NeZero n := ⟨hn.ne'⟩
  let : NeZero d := ⟨hp.ne'⟩
  let f := ZMod.unitsMap hd
  have hf : f.range = ⊤ := MonoidHom.range_eq_top.mpr (ZMod.unitsMap_surjective hd)
  refine ⟨Nat.card f.ker,Nat.card_pos,?_,?_⟩
  · have h := f.ker.card_mul_index
    simpa only [Subgroup.index_ker,hf,Subgroup.card_top,Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient] using h
  rw [carmichael_eq_exponent',mul_comm]
  apply Monoid.exponent_dvd_of_forall_pow_eq_one
  intro u
  have hu : u ^ carmichael d ∈ f.ker := by rw [MonoidHom.mem_ker,map_pow,pow_carmichael]
  rw [pow_mul]
  exact congrArg Subtype.val (pow_card_eq_one' (x:=(⟨_,hu⟩ : f.ker)))

lemma reduction_dilation {d n J : ℕ} (hn : 0 < n) (hd : d ∣ n)
    (hj : J*d.totient = n.totient) : J*d ≤ n := by
  have hp := Nat.pos_of_dvd_of_pos hd hn
  have h : (J:ℝ)*d.totient = n.totient := by exact_mod_cast hj
  suffices (J:ℝ)*d ≤ n by exact_mod_cast this
  calc
    _ = ratio d * (n.totient:ℝ) := by rw [←h,mul_left_comm,ratio_totient hp]
    _ ≤ ratio n * (n.totient:ℝ) := mul_le_mul_of_nonneg_right (ratio_mono hd hn) (by positivity)
    _ = n := ratio_totient hn

lemma relGap_anti {d n : ℕ} (hn : 0 < n) (hd : d ∣ n) :
    relGap n ≤ relGap d := by
  have hp := Nat.pos_of_dvd_of_pos hd hn
  obtain ⟨J,hJ,hf,hl⟩ := reduction_fiber hn hd
  have h := Nat.le_of_dvd (Nat.mul_pos hJ (lam_pos hp)) hl
  have hh : carmichael n*d ≤ carmichael d*n := by
    refine (Nat.mul_le_mul_right d h).trans ?_
    rw [mul_comm J,mul_assoc]
    exact Nat.mul_le_mul_left _ (reduction_dilation hn hd hf)
  rw [relGap,relGap,div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast hh
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma charge_cover {α β : Type} [DecidableEq β] [Nonempty β]
    (A : Finset α) (B : Finset β) (g : β → α) (f : α → ℝ) (w : β → ℝ)
    (hw : ∀ b ∈ B, 0 ≤ w b)
    (h : ∀ a ∈ A, ∃ b ∈ B, g b = a ∧ f a ≤ w b) :
    ∑ a ∈ A, f a ≤ ∑ b ∈ B, w b := by
  classical
  choose! t ht using h
  have hinj : Set.InjOn t ↑A := by
    intro i hi j hj e
    exact (ht i hi).2.1.symm.trans ((congrArg g e).trans (ht j hj).2.1)
  refine (sum_le_sum (s:=A) fun a ha => (ht a ha).2.2).trans ?_
  rw [←sum_image hinj]
  exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr (fun _ h => (ht _ h).1))
    (fun b hb _ => hw b hb)

def oddSqDivisors (X : ℕ) :=
  (Icc 1 X).filter (fun n => Squarefree n ∧ Odd n)

lemma square_charge {f : ℕ → ℝ} (hf : ∀ m, 0 ≤ f m)
    (ha : ∀ {d n : ℕ}, 0 < n → d ∣ n → f n ≤ f d)
    {A : Finset ℕ} {X : ℕ} (hA : ∀ m ∈ A, Odd m ∧ m ≤ X) :
    ∑ m ∈ A, f m * (m:ℝ)⁻¹ ≤
      (∑ b ∈ Icc 1 X, ((b:ℝ)^2)⁻¹) * (∑ d ∈ oddSqDivisors X, f d * (d:ℝ)⁻¹) := by
  let g := fun t : ℕ × ℕ => t.1^2*t.2
  let w := fun t : ℕ × ℕ => ((t.1:ℝ)^2)⁻¹ * (f t.2 * (t.2:ℝ)⁻¹)
  have h (m : ℕ) (hm : m ∈ A) :
      ∃ t ∈ Icc 1 X ×ˢ oddSqDivisors X, g t = m ∧ f m*(m:ℝ)⁻¹ ≤ w t := by
    obtain ⟨ho,hu⟩ := hA m hm
    have hp : 0 < m := by have := Nat.odd_iff.mp ho;omega
    obtain ⟨d,b,hd,hb,he,hs⟩ := Nat.sq_mul_squarefree_of_pos hp
    have hd' : d ∣ m := he ▸ dvd_mul_left ..
    have hb' : b ∣ m := he ▸ dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)) _
    refine ⟨(b,d),mem_product.mpr ⟨mem_Icc.mpr ⟨hb,(Nat.le_of_dvd hp hb').trans hu⟩,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨hd,(Nat.le_of_dvd hp hd').trans hu⟩,hs,ho.of_dvd_nat hd'⟩⟩,
      he,(mul_le_mul_of_nonneg_right (ha hp hd') (by positivity)).trans_eq ?_⟩
    simp only [w,←he,Nat.cast_mul,Nat.cast_pow,mul_inv]
    ring
  refine (charge_cover A _ g _ w (fun t _ => mul_nonneg (by positivity)
    (mul_nonneg (hf _) (by positivity))) h).trans_eq ?_
  rw [sum_product]
  simp only [w,←mul_sum,←sum_mul]
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma odd_cheap_lift {δ : ℝ} {f : ℕ → ℝ} (hc : Cheap δ f)
    (ha : ∀ {d n : ℕ}, 0 < n → d ∣ n → f n ≤ f d) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X → 1 ≤ Real.log X →
      ∀ A : Finset ℕ, (∀ m ∈ A, Odd m ∧ m ≤ X) →
      ∑ m ∈ A, f m * (m:ℝ)⁻¹ ≤ C * (Real.log X)^δ := by
  obtain ⟨hf,C,hc,h⟩ := hc
  let F (b : ℕ) := ((b:ℝ)^2)⁻¹
  have hF : Summable F := Real.summable_nat_pow_inv.mpr (by decide)
  have hp : 0 ≤ ∑' b, F b := tsum_nonneg fun b => by unfold F;positivity
  refine ⟨(1+∑' b, F b)*C,by positivity,fun X hx hl A hA => ?_⟩
  have hb := h X hx hl (oddSqDivisors X) fun d hd => by
    obtain ⟨hi,hs,ho⟩ := mem_filter.mp hd
    exact ⟨hs,ho,(mem_Icc.mp hi).2⟩
  rw [mul_assoc]
  exact (square_charge hf ha hA).trans (mul_le_mul
    ((hF.sum_le_tsum (Icc 1 X) (fun b _ => by unfold F; positivity)).trans
      (le_add_of_nonneg_left one_pos.le)) hb
      (sum_nonneg fun _ _ => mul_nonneg (hf _) (by positivity)) (by positivity))

lemma moment_anti (r : ℕ) {d n : ℕ} (hn : 0 < n) (hd : d ∣ n) :
    moment r n ≤ moment r d :=
  Real.rpow_le_rpow (relGap_nn _) (relGap_anti hn hd) (by positivity)

lemma odd_moment_sum {δ : ℝ} (hd : 0 < δ) {r : ℕ} (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X → 1 ≤ Real.log X →
      ∀ A : Finset ℕ, (∀ m ∈ A, Odd m ∧ m ≤ X) →
      ∑ m ∈ A, moment r m * (m:ℝ)⁻¹ ≤ C * (Real.log X)^δ :=
  odd_cheap_lift (moment_cheap hd hr) (fun hn hh => moment_anti _ hn hh)

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma nonpower_rad {n : ℕ} (hn : 1 < n) (hp : ¬IsPrimePow n) :
    1 < primeRad n ∧ ¬(primeRad n).Prime := by
  constructor
  · rw [←Nat.nonempty_primeFactors,primeRad_primes,Nat.nonempty_primeFactors]
    exact hn
  intro h
  apply hp
  rw [isPrimePow_iff_card_primeFactors_eq_one,←primeRad_primes n]
  exact isPrimePow_iff_card_primeFactors_eq_one.mp h.isPrimePow

lemma nonpower_lam {n : ℕ} (hn : 1 < n) (ho : Odd n) (hp : ¬IsPrimePow n) :
    2*carmichael n < n := by
  obtain ⟨hr,hs⟩ := nonpower_rad hn hp
  have hh := ho.of_dvd_nat (primeRad_dvd n)
  have h2 : 2 < primeRad n := by have := Nat.odd_iff.mp hh;omega
  have ht := two_lam_lt h2 hh (primeRad_sq _) hs
  have h0 : 0 < n := by omega
  have hl : relGap n < 1/2 := by
    refine (relGap_anti h0 (primeRad_dvd n)).trans_lt ?_
    rw [relGap,div_lt_div_iff₀ (by positivity) (by norm_num),one_mul,mul_comm]
    exact_mod_cast ht
  rw [relGap,div_lt_div_iff₀ (by positivity) (by norm_num),one_mul,mul_comm] at hl
  exact_mod_cast hl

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

lemma gapPrime_pp {m : ℕ} (hp : IsPrimePow m) (ho : Odd m) (hh : 1 < gapPrime m) :
    IsPrimePow (gapPrime m) := by
  obtain ⟨p,k,hpr,hk,rfl⟩ := (isPrimePow_nat_iff _).mp hp
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have ho' := ho.of_dvd_nat (dvd_pow_self p (Nat.succ_ne_zero k))
  have h2 : p ≠ 2 := by have := Nat.odd_iff.mp ho';omega
  have he : gapPrime (p^(k+1)) = p^k := by
    rw [gapPrime,carmichael_pow_of_prime_ne_two _ hpr h2,Nat.totient_prime_pow_succ hpr,
      pow_succ,Nat.mul_sub,mul_one,Nat.sub_sub_self (Nat.le_mul_of_pos_right _ hpr.pos)]
  rw [he] at hh ⊢
  exact hpr.isPrimePow.pow (fun h => by simp [h] at hh)

lemma gapPrime_back {m : ℕ} (ho : Odd (gapPrime m)) (hh : 1 < gapPrime m)
    (hp : ¬IsPrimePow (gapPrime m)) :
    Odd m ∧ m < 2*gapPrime m := by
  obtain ⟨hm,ho'⟩ := gapPrime_odd_input ho hh
  have h := nonpower_lam (by omega : 1 < m) ho' (fun h => hp (gapPrime_pp h ho' hh))
  exact ⟨ho',by unfold gapPrime;omega⟩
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

lemma screen_odd {T : Finset ℕ} {m : ℕ} (ht : 2 ∈ T) (hm : screen T m) : Odd m := by
  have h := hm 2 ht
  rw [Nat.odd_iff]; omega

lemma earlyMiss_permanent {T : Finset ℕ} {X m : ℕ} (ht : 2 ∈ T)
    (hm : m ∈ earlyMiss T X) (hp : ¬IsPrimePow m) (k : ℕ) : gapPrime k ≠ m := by
  obtain ⟨⟨hl,_⟩,hs,hh⟩ := earlyMiss_iff.mp hm
  rintro rfl
  have hu := (gapPrime_back (screen_odd ht hs) hl hp).2
  exact hh k (by have := gapPrime_le k;omega) hu.le rfl

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma log_dominates {u v : ℝ} (h : u < v) (C : ℝ) :
    ∀ᶠ X : ℕ in atTop, C * (Real.log X)^u ≤ (Real.log X)^v := by
  have hx : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [((tendsto_rpow_atTop (sub_pos.mpr h)).comp hx).eventually
    (eventually_ge_atTop C),hx.eventually (eventually_gt_atTop 0)] with X hh hp
  change C ≤ Real.log X^(v-u) at hh
  refine (mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg hp.le _)).trans_eq ?_
  rw [←Real.rpow_add hp,sub_add_cancel]

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

open scoped Classical in
noncomputable def neverHit (Z X : ℕ) :=
  (screened (Nat.primesLE Z) (Icc 2 X)).filter (fun m => ∀ k, gapPrime k ≠ m)

lemma neverHit_mem {Z X m : ℕ} :
    m ∈ neverHit Z X ↔ (2 ≤ m ∧ m ≤ X) ∧ (∀ p, Nat.Prime p → p ∣ m → Z < p) ∧
      (∀ k, gapPrime k ≠ m) := by
  classical
  rw [neverHit,mem_filter,screened,mem_filter,mem_Icc]
  have hh : screen (Nat.primesLE Z) m ↔ ∀ p, Nat.Prime p → p ∣ m → Z < p :=
    ⟨fun h p hp hd => lt_of_not_ge fun hu => h p (Nat.mem_primesLE.mpr ⟨hu,hp⟩) hd,
      fun h p hp hd => (h p (Nat.mem_primesLE.mp hp).2 hd).not_ge (Nat.mem_primesLE.mp hp).1⟩
  rw [hh,and_assoc]

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

open DirichletCharacter

lemma other_character {q : ℕ} [NeZero q] (hq : q.Prime) (hq2 : 2 < q) :
    ∃ χ : DirichletCharacter ℂ q, χ ≠ 1 := by
  have h : 1 < Nat.card (DirichletCharacter ℂ q) := by
    rw [card_eq_totient_of_hasEnoughRootsOfUnity,Nat.totient_prime hq]
    omega
  rw [Nat.card_eq_fintype_card] at h
  let : Nontrivial (DirichletCharacter ℂ q) := Fintype.one_lt_card_iff_nontrivial.mp h
  exact exists_ne 1

lemma signLog_nn (p : ℕ) : 0 ≤ signLog p := div_nonneg (log_nat_nonneg _) (by positivity)

noncomputable def logOsc {q : ℕ} (χ : DirichletCharacter ℂ q) (p : ℕ) :=
  signLog p * (χ p).re

lemma logOsc_bound {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → |∑ p ∈ Nat.primesLE n, logOsc χ p| ≤ C := by
  let K := ∑' n : ℕ, primeErr n
  refine ⟨K+(K+chiBound χ),fun n hn => ?_⟩
  have hh : |∑ p ∈ Nat.primesLE n, logOsc χ p - (chiPrime χ n).re| ≤ K := by
    rw [chiPrime,Complex.re_sum,←sum_sub_distrib]
    refine (abs_sum_le_sum_abs ..).trans (le_trans ?_
      (primeErr_summable.sum_le_tsum (Nat.primesLE n) (fun i _ => primeErr_nn i)))
    apply sum_le_sum
    intro p hp
    have h := (Nat.mem_primesLE.mp hp).2
    rw [primeErr,if_pos h,zero_div,add_zero,logOsc,Complex.re_ofReal_mul,←sub_mul,abs_mul]
    have hr := (Complex.abs_re_le_norm _).trans (χ.norm_le_one (p:ZMod q))
    exact (mul_le_of_le_one_right (abs_nonneg _) hr).trans
      (by rw [abs_sub_comm];exact share_abs h)
  have hb := (Complex.abs_re_le_norm _).trans (chiPrime_bound hχ hn)
  have hu : |(chiPrime χ n).re| ≤ K+chiBound χ := hb
  linarith only [abs_sub_abs_le_abs_sub (∑ p ∈ Nat.primesLE n, logOsc χ p)
    (chiPrime χ n).re,hh,hu]
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

def allowedSlice (T : Finset ℕ) (q U V : ℕ) :=
  (primeSlice U V).filter fun p => FreeAt q p ∧ p ∉ T

lemma logOsc_cost {q : ℕ} (hq : q.Prime) (χ : DirichletCharacter ℂ q) (T : Finset ℕ) (U V : ℕ) :
    (∑ p ∈ primeSlice U V, signLog p) - (∑ p ∈ primeSlice U V, logOsc χ p) ≤
    2*(∑ p ∈ allowedSlice T q U V, signLog p) + 2*(∑ p ∈ insert q T, signLog p) := by
  have hs : (primeSlice U V).filter (fun p => p ∈ insert q T) ⊆ insert q T :=
    fun _ hp => (mem_filter.mp hp).2
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg hs (fun p _ _ => signLog_nn p)) (by norm_num)))
  rw [allowedSlice,sum_filter,sum_filter,mul_sum,mul_sum,←sum_add_distrib,←sum_sub_distrib]
  apply sum_le_sum
  intro p hp
  have hn := signLog_nn p
  have hb : signLog p - logOsc χ p ≤ 2 * signLog p := by
    have h := (Complex.abs_re_le_norm _).trans (χ.norm_le_one (p:ZMod q))
    unfold logOsc
    nlinarith only [mul_le_mul_of_nonneg_left (abs_le.mp h).1 hn]
  by_cases h : p ∈ insert q T
  · rw [if_pos h]; exact hb.trans (le_add_of_nonneg_left (by split <;> positivity))
  rw [if_neg h,mul_zero,add_zero]
  have hp' := (mem_primeSlice.mp hp).2.2
  have hz : (p : ZMod q) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    intro hd
    rcases (Nat.dvd_prime hp').mp hd with he|he
    · exact hq.ne_one he
    · exact h (mem_insert.mpr (Or.inl he.symm))
  by_cases he : (p : ZMod q) = 1
  · rw [logOsc,he,map_one,Complex.one_re,mul_one,sub_self]
    split <;> positivity
  rw [if_pos (And.intro ((freeAt_residue hp').mpr ⟨hz,he⟩)
    (fun h' => h (mem_insert_of_mem h')))]
  exact hb

lemma allowedSlice_many {q : ℕ} (hq : q.Prime) (hq2 : 2 < q) (T : Finset ℕ) (B : ℝ) :
    ∀ᶠ D : ℕ in atTop, ∀ U : ℕ, 2 ≤ U →
      B ≤ ∑ p ∈ allowedSlice T q U (D*U), signLog p := by
  letI : NeZero q := ⟨hq.ne_zero⟩
  obtain ⟨χ,hχ⟩ := other_character hq hq2
  obtain ⟨C,hc⟩ := logOsc_bound hχ
  have hl := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (2*B + 2*C + 2*(∑ p ∈ insert q T, signLog p) + 4 +
      ∑' n : ℕ, primeErr n))
  filter_upwards [hl,eventually_ge_atTop 1] with D hd hd1
  intro U hu
  have he : U ≤ D*U := Nat.le_mul_of_pos_left U hd1
  have h := logOsc_cost hq χ T U (D*U)
  rw [primeSlice,sum_sdiff_eq_sub (Nat.primesLE_mono he),
    sum_sdiff_eq_sub (Nat.primesLE_mono he)] at h
  have h1 := prime_log_lower (show 0 < D*U by omega)
  rw [Nat.cast_mul,log_mul (by positivity) (by positivity)] at h1
  unfold signLog at h ⊢
  simp only [Function.comp_apply,signLog] at hd
  linarith only [hd,h1,h,prime_log_upper (show 0 < U by omega),
    (abs_le.mp (hc U hu)).1,(abs_le.mp (hc _ (hu.trans he))).2]
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

abbrev windowLimit : Filter (ℕ × ℕ) := atTop.curry atTop

def winSet (T : Finset ℕ) (q : ℕ) (w : ℕ × ℕ) :=
  (screened T (freeSet q (w.1*w.2))).filter (w.2 < ·)

lemma winSet_mem {T : Finset ℕ} {q m : ℕ} {w : ℕ × ℕ} : m ∈ winSet T q w ↔
    FreeAt q m ∧ screen T m ∧ w.2 < m ∧ m ≤ w.1*w.2 := by
  rw [winSet,mem_filter,screened,mem_filter,freeSet_mem]
  tauto

lemma win_mover {T : Finset ℕ} {q D N m p : ℕ} (hq : q.Prime)
    (ht : ∀ p ∈ T, Nat.Prime p) (hm : m ∈ screened T (freeSet q (N/2)))
    (hp : p ∈ allowedSlice T q (N/m) (D*(N/m))) : p*m ∈ winSet T q (D,N) := by
  obtain ⟨hm,hs⟩ := mem_filter.mp hm
  obtain ⟨hf,_⟩ := freeSet_mem.mp hm
  obtain ⟨hp,hg,ht'⟩ := mem_filter.mp hp
  obtain ⟨hl,hu,hp⟩ := mem_primeSlice.mp hp
  refine winSet_mem.mpr ⟨hg.mul hf hq,screen_mul ht hp ht' hs,
    (Nat.div_lt_iff_lt_mul hf.pos).mp hl,?_⟩
  exact (Nat.mul_le_mul_right m hu).trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..))

lemma log_primeFactors_le {n : ℕ} (hn : 0 < n) :
    (∑ p ∈ n.primeFactors, Real.log p) ≤ Real.log n := by
  have hp (p : ℕ) (h : p ∈ n.primeFactors) : 0 < (p:ℝ) :=
    Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors h).pos
  rw [←Real.log_prod (fun p h => (hp p h).ne')]
  apply Real.log_le_log (prod_pos hp)
  rw [←Nat.cast_prod]
  exact_mod_cast Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd _)

lemma win_charge {T : Finset ℕ} {q D N : ℕ} (hq : q.Prime)
    (ht : ∀ p ∈ T, Nat.Prime p) :
    (∑ m ∈ screened T (freeSet q (N/2)), ∑ p ∈ allowedSlice T q (N/m) (D*(N/m)),
      signLog p * (1/(m:ℝ))) ≤ Real.log (D*N : ℕ) * mass (winSet T q (D,N)) := by
  let A := (screened T (freeSet q (N/2))).sigma (fun m => allowedSlice T q (N/m) (D*(N/m)))
  let f : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) := fun i => ⟨i.2*i.1,i.2⟩
  have hs : A.image f ⊆ (winSet T q (D,N)).sigma Nat.primeFactors := by
    rintro _ hx
    obtain ⟨⟨m,p⟩,hm,rfl⟩ := mem_image.mp hx
    obtain ⟨hm,hp⟩ := mem_sigma.mp hm
    have hw := win_mover hq ht hm hp
    exact mem_sigma.mpr ⟨hw,Nat.mem_primeFactors.mpr
      ⟨(mem_primeSlice.mp (mem_filter.mp hp).1).2.2,dvd_mul_right ..,
      (winSet_mem.mp hw).1.pos.ne'⟩⟩
  have hi : Set.InjOn f A := by
    rintro ⟨m,p⟩ hm ⟨n,l⟩ _ he
    have hp := (mem_primeSlice.mp (mem_filter.mp (mem_sigma.mp hm).2).1).2.2.pos
    obtain rfl : p = l := congrArg (fun i => i.2) he
    obtain rfl : m = n := Nat.eq_of_mul_eq_mul_left hp (congrArg Sigma.fst he)
    rfl
  let g : (Σ _ : ℕ, ℕ) → ℝ := fun i => Real.log i.2 / i.1
  have h := sum_le_sum_of_subset_of_nonneg (f := g) hs
    (fun i _ _ => div_nonneg (log_nat_nonneg _) (by positivity))
  rw [sum_image hi] at h
  refine le_trans ?_ (h.trans ?_)
  · rw [sum_sigma']
    exact le_of_eq (sum_congr rfl (fun i _ => by simp only [g,f,signLog,Nat.cast_mul];ring))
  rw [sum_sigma,mass,mul_sum]
  apply sum_le_sum
  intro n hn
  obtain ⟨hf,_,_,hu⟩ := winSet_mem.mp hn
  simp only [g,←sum_div,mul_one_div]
  exact div_le_div_of_nonneg_right ((log_primeFactors_le hf.pos).trans
    (Real.log_le_log (Nat.cast_pos.mpr hf.pos) (Nat.cast_le.mpr hu))) (by positivity)
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma free_mass_half {q D : ℕ} (hq : q.Prime) (hq2 : 2 < q) (hd : 0 < D) :
    ∀ᶠ N : ℕ in atTop, mass (freeSet q (D*N)) ≤ 2*mass (freeSet q (N/2)) := by
  have h := (free_mass_top hq hq2).comp (Nat.tendsto_div_const_atTop (by decide : 2 ≠ 0))
  filter_upwards [h.eventually (eventually_ge_atTop (↑(D*2 : ℕ) : ℝ))] with N hN
  have ht := mass_trim (show freeSet q (D*N) ⊆ Icc 1 (D*N) from filter_subset _ _)
    (by positivity : 0 < D*2)
  have hs : ((freeSet q (D*N)).filter fun n => D*2*n ≤ D*N) ⊆ freeSet q (N/2) := by
    intro n hn
    obtain ⟨hn,hx⟩ := mem_filter.mp hn
    rw [mul_assoc] at hx
    exact freeSet_mem.mpr ⟨(freeSet_mem.mp hn).1,(Nat.le_div_iff_mul_le (by decide)).mpr
      (by rw [mul_comm];exact Nat.le_of_mul_le_mul_left hx hd)⟩
  change (↑(D*2 : ℕ) : ℝ) ≤ mass (freeSet q (N/2)) at hN
  linarith only [ht,hN,mass_mono hs]

lemma win_lower {q : ℕ} (hq : q.Prime) (hq2 : 2 < q) {T : Finset ℕ}
    (ht : ∀ p ∈ T, Nat.Prime p) {B : ℝ} (hb : 0 < B) :
    ∀ᶠ w in windowLimit, B*mass (freeSet q (w.1*w.2)) ≤
      Real.log (w.1*w.2 : ℕ) * mass (winSet T q w) := by
  have hc := cutRate_pos ht
  rw [eventually_curry_iff]
  filter_upwards [allowedSlice_many hq hq2 T (2*B/cutRate T),eventually_gt_atTop 0] with D h hd
  filter_upwards [free_mass_half hq hq2 hd] with N hn
  apply le_trans _ (win_charge hq ht)
  calc
    _ ≤ B*(2*mass (freeSet q (N/2))) := mul_le_mul_of_nonneg_left hn hb.le
    _ = 2*B/cutRate T * (cutRate T * mass (freeSet q (N/2))) := by field_simp
    _ ≤ 2*B/cutRate T * mass (screened T (freeSet q (N/2))) :=
      mul_le_mul_of_nonneg_left (screened_lower ht _ _) (by positivity)
    _ ≤ _ := by
      rw [mass,mul_sum]
      refine sum_le_sum fun m hm => ?_
      rw [←sum_mul]
      obtain ⟨hf,hx⟩ := freeSet_mem.mp (mem_filter.mp hm).1
      apply mul_le_mul_of_nonneg_right (h (N/m) ?_) (by positivity)
      rw [Nat.le_div_iff_mul_le hf.pos,mul_comm]
      exact (Nat.le_div_iff_mul_le (by decide)).mp hx

lemma window_size (L : ℕ) : ∀ᶠ w in windowLimit, 0 < w.1 ∧ L ≤ w.2 ∧ w.2 ≤ w.1*w.2 := by
  rw [eventually_curry_iff]
  filter_upwards [eventually_gt_atTop 0] with D hd
  filter_upwards [eventually_ge_atTop L] with N hn
  exact ⟨hd,hn,Nat.le_mul_of_pos_left _ hd⟩

lemma window_top : Tendsto (fun w : ℕ × ℕ => w.1*w.2) windowLimit atTop := by
  apply tendsto_atTop.2
  intro L
  filter_upwards [window_size L] with w h using h.2.1.trans h.2.2
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

def WinTiny (T : Finset ℕ) (q : ℕ) (f : ℕ × ℕ → ℝ) :=
  ∀ ⦃B : ℝ⦄, 0 < B → ∀ᶠ w in windowLimit, B*f w ≤ mass (winSet T q w)

lemma WinTiny.add {T : Finset ℕ} {q : ℕ} {f g : ℕ × ℕ → ℝ}
    (h : WinTiny T q f) (k : WinTiny T q g) :
    WinTiny T q (fun w => f w + g w) := by
  intro B hb
  filter_upwards [h (show 0 < 2*B by positivity),k (show 0 < 2*B by positivity)] with w h k
  linarith only [h,k]

lemma WinTiny.smul {T : Finset ℕ} {q : ℕ} {f : ℕ × ℕ → ℝ}
    (h : WinTiny T q f) {c : ℝ} (hc : 0 < c) : WinTiny T q (fun w => c * f w) := by
  intro B hb
  filter_upwards [h (show 0 < B*c by positivity)] with w h using by rwa [←mul_assoc]

lemma WinTiny.sum {T : Finset ℕ} {q : ℕ} (S : Finset ℕ) (f : ℕ → ℕ × ℕ → ℝ)
    (h : ∀ p ∈ S, WinTiny T q (f p)) : WinTiny T q (fun w => ∑ p ∈ S, f p w) := by
  induction S using Finset.induction_on with
  | empty =>
    intro B _
    exact Eventually.of_forall fun w => by simpa using mass_nonneg (winSet T q w)
  | @insert a S ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self ..)).add (ih (fun p hp => h p (mem_insert_of_mem hp)))

def rightEdge (A : Finset ℕ) (d X : ℕ) := A.filter fun n => X < d*n

lemma rightEdge_bound {X d : ℕ} {A : Finset ℕ} (hx : 0 < X)
    (ha : A ⊆ Icc 1 X) (hc : ∀ n ∈ A, ∀ k, k ∣ n → k ∈ A) :
    Real.log X * mass (rightEdge A d X) ≤ (Real.log 4 + 5)*d*mass A := by
  have he : mass (rightEdge A d X) ≤ ∑ _ ∈ A, (d:ℝ)/X := by
    apply le_trans (b := ∑ _ ∈ rightEdge A d X, (d:ℝ)/X)
    · apply sum_le_sum
      intro n hn
      obtain ⟨hn,h⟩ := mem_filter.mp hn
      have hn1 := (mem_Icc.mp (ha hn)).1
      rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
      exact_mod_cast h.le
    exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) (by intros;positivity)
  rw [sum_const,nsmul_eq_mul] at he
  refine (mul_le_mul_of_nonneg_left he (log_nat_nonneg _)).trans ?_
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right (downset_count ha hc)
    (show (0:ℝ) ≤ d by positivity)]

lemma free_edge_bound (q d : ℕ) {X : ℕ} (hx : 0 < X) :
    Real.log X * mass (rightEdge (freeSet q X) d X) ≤ (Real.log 4 + 5)*d*mass (freeSet q X) := by
  apply rightEdge_bound hx (filter_subset ..)
  intro n hn k hk
  obtain ⟨h,hx⟩ := freeSet_mem.mp hn
  exact freeSet_mem.mpr ⟨h.down hk,(Nat.le_of_dvd h.pos hk).trans hx⟩
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma winTiny_of_log {q : ℕ} (hq : q.Prime) (hq2 : 2 < q) {T : Finset ℕ}
    (ht : ∀ p ∈ T, Nat.Prime p) {f : ℕ × ℕ → ℝ} {C : ℝ} (hc : 0 < C)
    (h : ∀ᶠ w in windowLimit, Real.log (w.1*w.2 : ℕ)*f w ≤ C*mass (freeSet q (w.1*w.2))) :
    WinTiny T q f := by
  intro B hb
  filter_upwards [h,win_lower hq hq2 ht (show 0 < B*C by positivity),window_size 2] with w h k hw
  have hl : 0 < Real.log (w.1*w.2 : ℕ) :=
    Real.log_pos (by exact_mod_cast (show 1 < w.1*w.2 from hw.2.1.trans hw.2.2))
  apply le_of_mul_le_mul_left _ hl
  linarith only [mul_le_mul_of_nonneg_left h hb.le,k]

lemma upperEdge_tiny {q : ℕ} (hq : q.Prime) (hq2 : 2 < q) {T : Finset ℕ}
    (ht : ∀ p ∈ T, Nat.Prime p) {d : ℕ} (hd : 0 < d) :
    WinTiny T q (fun w => mass (rightEdge (freeSet q (w.1*w.2)) d (w.1*w.2))) := by
  have hc : 0 < Real.log 4 := Real.log_pos (by norm_num)
  refine winTiny_of_log hq hq2 ht (show 0 < (Real.log 4 + 5)*d by positivity) ?_
  filter_upwards [window_size 1] with w hw using free_edge_bound q d (hw.2.1.trans hw.2.2)

lemma lowerEdge_tiny {q : ℕ} (hq : q.Prime) (hq2 : 2 < q) {T : Finset ℕ}
    (ht : ∀ p ∈ T, Nat.Prime p) {d : ℕ} (hd : 0 < d) :
    WinTiny T q (fun w => mass (rightEdge (freeSet q w.2) d w.2)) := by
  have hc : 0 < Real.log 4 := Real.log_pos (by norm_num)
  refine winTiny_of_log hq hq2 ht (show 0 < 2*((Real.log 4 + 5)*d) by positivity) ?_
  rw [eventually_curry_iff]
  filter_upwards [eventually_gt_atTop 0] with D hD
  filter_upwards [eventually_ge_atTop D] with N hn
  have hN := hD.trans_le hn
  have hl : Real.log (D*N:ℕ) ≤ 2*Real.log N := by
    rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity),two_mul]
    exact add_le_add (Real.log_le_log (by positivity) (by exact_mod_cast hn)) le_rfl
  have he := free_edge_bound q d (hD.trans_le hn)
  have hm := mass_mono (freeSet_mono q (Nat.le_mul_of_pos_left N hD))
  linarith only [he,mul_le_mul_of_nonneg_right hl (mass_nonneg (rightEdge (freeSet q N) d N)),
    mul_le_mul_of_nonneg_left hm (show (0:ℝ) ≤ (Real.log 4 + 5)*d by positivity)]

def winPart (w : ℕ × ℕ) (A : Finset ℕ) := A.filter (w.2 < ·)

lemma down_window_tiny {q : ℕ} (hq : q.Prime) (hq2 : 2 < q) {T : Finset ℕ}
    (ht : ∀ p ∈ T, Nat.Prime p) {A : ℕ → Finset ℕ} (ha : ∀ X, A X ⊆ Icc 1 X)
    (hc : ∀ X, ∀ n ∈ A X, ∀ k, k ∣ n → k ∈ A X)
    (h : ∀ ⦃B : ℝ⦄, 0 < B → ∀ᶠ X in atTop, B*mass (A X) ≤ mass (freeSet q X)) :
    WinTiny T q (fun w => mass (winPart w (A (w.1*w.2)))) := by
  refine winTiny_of_log hq hq2 ht (show (0:ℝ) < 1 by norm_num) ?_
  rw [eventually_curry_iff]
  filter_upwards [eventually_gt_atTop 0] with D hd
  have hl : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hb := h (show 0 < (Real.log 4 + 5)*D by positivity)
  have hm : Tendsto (fun N => D*N) atTop atTop := tendsto_atTop_mono
    (fun N => Nat.le_mul_of_pos_left N hd) tendsto_id
  filter_upwards [eventually_gt_atTop 0,hm.eventually hb] with N hn hN
  have hh := rightEdge_bound (d:=D) (by positivity : 0 < D*N) (ha _) (hc _)
  have hs : winPart (D,N) (A (D*N)) ⊆ rightEdge (A (D*N)) D (D*N) := by
    intro n h
    obtain ⟨ha,h'⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨ha,Nat.mul_lt_mul_of_pos_left h' hd⟩
  rw [one_mul]
  exact (mul_le_mul_of_nonneg_left (mass_mono hs) (log_nat_nonneg _)).trans (hh.trans hN)

lemma slow_window_tiny {q d : ℕ} (hq : q.Prime) (hq2 : 2 < q) {T : Finset ℕ}
    (ht : ∀ p ∈ T, Nat.Prime p) (hd : ¬q ∣ d) :
    WinTiny T q (fun w => mass (winPart w (freeSlow q d (w.1*w.2)))) := by
  apply down_window_tiny hq hq2 ht (A := freeSlow q d) _ _ (fun _ hb => freeSlow_small hq hq2 hd hb)
  · exact fun _ => Subset.trans (filter_subset ..) (filter_subset ..)
  intro X n hn k hk
  obtain ⟨hn,hs⟩ := mem_filter.mp hn
  obtain ⟨hf,hu⟩ := freeSet_mem.mp hn
  exact mem_filter.mpr ⟨freeSet_mem.mpr ⟨hf.down hk,(Nat.le_of_dvd hf.pos hk).trans hu⟩,
    fun h => hs (h.trans (carmichael_dvd hk))⟩

lemma stale_window_tiny {q : ℕ} (hq : q.Prime) (hq2 : 2 < q) {T : Finset ℕ}
    (ht : ∀ p ∈ T, Nat.Prime p ∧ p < q) :
    WinTiny T q (fun w => mass (winPart w (stale T (w.1*w.2)))) := by
  apply down_window_tiny hq hq2 (fun p h => (ht p h).1) (A:=stale T) _ _
    (fun _ hb => stale_small hq ht hb)
  · intro X m hm
    obtain ⟨p,_,hm⟩ := mem_biUnion.mp hm
    exact (mem_filter.mp hm).1
  intro X n hn k hk
  obtain ⟨p,hp,hn⟩ := mem_biUnion.mp hn
  exact mem_biUnion.mpr ⟨p,hp,slowLam_down hn _ hk⟩
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

noncomputable def edgeBelow (q d : ℕ) (w : ℕ × ℕ) :=
  mass (rightEdge (freeSet q w.2) d w.2)

noncomputable def edgeAbove (q d : ℕ) (w : ℕ × ℕ) :=
  mass (rightEdge (freeSet q (w.1*w.2)) d (w.1*w.2))

lemma win_image_le {T : Finset ℕ} {q d : ℕ} {w : ℕ × ℕ} {A : Finset ℕ}
    (hd : 0 < d) (ha : ∀ n ∈ A, ∃ m, d*m = n ∧
      FreeAt q m ∧ screen T m ∧ w.2 < n ∧ n ≤ w.1*w.2) :
    mass A ≤ mass (winSet T q w)/d + edgeBelow q d w := by
  have hs : A ⊆ (winSet T q w ∪ rightEdge (freeSet q w.2) d w.2).image (d*·) := by
    intro n hn
    obtain ⟨m,rfl,hf,ht,hl,hu⟩ := ha n hn
    refine mem_image.mpr ⟨m,?_,rfl⟩
    by_cases h : w.2 < m
    · exact mem_union_left _ (winSet_mem.mpr
        ⟨hf,ht,h,(Nat.le_mul_of_pos_left m hd).trans hu⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨freeSet_mem.mpr ⟨hf,le_of_not_gt h⟩,hl⟩)
  have h := mass_mono hs
  rw [mass_scaling _ hd] at h
  refine h.trans ((div_le_div_of_nonneg_right (mass_union_le ..) (by positivity)).trans ?_)
  rw [add_div]
  exact add_le_add le_rfl (div_le_self (mass_nonneg _) (by exact_mod_cast hd))

lemma win_part_le {d : ℕ} (hd : 0 < d) (T : Finset ℕ) (q : ℕ) (w : ℕ × ℕ) :
    mass (partDvd (winSet T q w) d) ≤ mass (winSet T q w)/d + edgeBelow q d w := by
  apply win_image_le hd
  intro n hn
  obtain ⟨hn,m,rfl⟩ := mem_filter.mp hn
  obtain ⟨hf,hs,h⟩ := winSet_mem.mp hn
  exact ⟨m,rfl,hf.down (dvd_mul_left ..),screen_down hs (dvd_mul_left ..),h⟩

lemma win_part_ge {T : Finset ℕ} {q d : ℕ} (ht : ∀ p ∈ T, Nat.Prime p)
    (hq : q.Prime) (hd : Nat.Prime d ∧ FreeAt q d) (hdt : d ∉ T) (w : ℕ × ℕ) :
    mass (winSet T q w)/d - edgeAbove q d w ≤ mass (partDvd (winSet T q w) d) := by
  have hs : (winSet T q w).image (d*·) ⊆ partDvd (winSet T q w) d ∪
      (rightEdge (freeSet q (w.1*w.2)) d (w.1*w.2)).image (d*·) := by
    intro n hn
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
    obtain ⟨hf,hs,hl,hu⟩ := winSet_mem.mp hm
    by_cases h : d*m ≤ w.1*w.2
    · exact mem_union_left _ (mem_filter.mpr ⟨winSet_mem.mpr ⟨hd.2.mul hf hq,
        screen_mul ht hd.1 hdt hs,hl.trans_le (Nat.le_mul_of_pos_left _ hd.1.pos),h⟩,
        dvd_mul_right ..⟩)
    exact mem_union_right _ (mem_image.mpr ⟨m,mem_filter.mpr ⟨freeSet_mem.mpr ⟨hf,hu⟩,
      lt_of_not_ge h⟩,rfl⟩)
  have h := (mass_mono hs).trans (mass_union_le ..)
  rw [mass_scaling _ hd.1.pos,mass_scaling _ hd.1.pos] at h
  exact sub_le_iff_le_add.mpr (h.trans (add_le_add le_rfl
    (div_le_self (mass_nonneg _) (by exact_mod_cast hd.1.pos))))

lemma win_total_ge {T S : Finset ℕ} {q : ℕ} (ht : ∀ p ∈ T, Nat.Prime p)
    (hq : q.Prime) (hf : FreePrimes q S) (hs : ∀ l ∈ S, l ∉ T) (w : ℕ × ℕ) :
    mass S * mass (winSet T q w) - (∑ d ∈ S, edgeAbove q d w) ≤ divTotal S (winSet T q w) := by
  have h := sum_le_sum fun p hp => win_part_ge ht hq (hf p hp) (hs p hp) w
  rw [sum_sub_distrib] at h
  refine le_trans (le_of_eq ?_) h
  rw [show mass S = ∑ p ∈ S, 1/(p:ℝ) from rfl,sum_mul]
  congr 1
  exact sum_congr rfl fun _ _ => by ring
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma win_two_parts {q p l : ℕ} (T : Finset ℕ) (w : ℕ × ℕ)
    (hp : Nat.Prime p ∧ FreeAt q p) (hl : Nat.Prime l ∧ FreeAt q l) :
    mass (partDvd (partDvd (winSet T q w) p) l) ≤
      (1/(p:ℝ)) * (1/(l:ℝ)) * mass (winSet T q w) +
      (if l = p then mass (winSet T q w) / p else 0) +
      edgeBelow q (if l = p then p else p*l) w := by
  by_cases h : l = p
  · rw [if_pos h,if_pos h]
    refine ((mass_mono (filter_subset _ _)).trans (win_part_le hp.1.pos T q w)).trans ?_
    exact add_le_add (le_add_of_nonneg_left (mul_nonneg (by positivity) (mass_nonneg _))) le_rfl
  rw [if_neg h,if_neg h,add_zero]
  have ht : partDvd (partDvd (winSet T q w) p) l ⊆ partDvd (winSet T q w) (p*l) := by
    intro n hn
    obtain ⟨hn,hl'⟩ := mem_filter.mp hn
    obtain ⟨hn,hp'⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨hn,((Nat.coprime_primes hp.1 hl.1).mpr (Ne.symm h)).mul_dvd_of_dvd_of_dvd
      hp' hl'⟩
  refine ((mass_mono ht).trans (win_part_le (Nat.mul_pos hp.1.pos hl.1.pos) T q w)).trans_eq ?_
  rw [Nat.cast_mul]
  ring

noncomputable def winVarErr (q : ℕ) (S : Finset ℕ) (w : ℕ × ℕ) :=
  ∑ p ∈ S, ∑ l ∈ S, edgeBelow q (if l = p then p else p*l) w

lemma win_sq_le {q : ℕ} {S : Finset ℕ} (T : Finset ℕ) (w : ℕ × ℕ) (hs : FreePrimes q S) :
    (∑ m ∈ winSet T q w, (divCount S m)^2 * (1/(m:ℝ))) ≤
      (mass S^2 + mass S) * mass (winSet T q w) + winVarErr q S w := by
  rw [divCount_sq]
  have h := sum_le_sum fun p hp => sum_le_sum fun l hl =>
    win_two_parts T w (hs p hp) (hs l hl)
  refine h.trans_eq ?_
  unfold winVarErr
  simp only [sum_add_distrib,sum_ite_eq',←sum_mul,←mul_sum]
  have he (p : ℕ) (hp : p ∈ S) :
      (if p ∈ S then mass (winSet T q w) / p else 0) =
        1/(p:ℝ)*mass (winSet T q w) := by rw [if_pos hp];ring
  rw [sum_congr rfl he,←sum_mul,add_mul,sq]
  rfl

lemma win_var_small {T S : Finset ℕ} {q : ℕ} (ht : ∀ p ∈ T, Nat.Prime p)
    (hq : q.Prime) (hq2 : 2 < q) (hf : FreePrimes q S) (hs : ∀ l ∈ S, l ∉ T)
    (hp : 0 < mass S) :
    ∀ᶠ w in windowLimit, divVar S (winSet T q w) ≤ 2*mass S*mass (winSet T q w) := by
  have he : WinTiny T q (winVarErr q S) := by
    unfold winVarErr
    refine WinTiny.sum S _ (fun p hp => WinTiny.sum S _ (fun l hl => ?_))
    exact lowerEdge_tiny hq hq2 ht (by
      split
      · exact (hf p hp).1.pos
      exact Nat.mul_pos (hf p hp).1.pos (hf l hl).1.pos)
  have hg := WinTiny.sum S (edgeAbove q) (fun p hp => upperEdge_tiny hq hq2 ht (hf p hp).1.pos)
  have hh := he.add (hg.smul (show 0 < 2 * mass S by positivity))
  filter_upwards [hh (show 0 < (mass S)⁻¹ by positivity)] with w h
  rw [inv_mul_le_iff₀ hp] at h
  rw [divVar_formula]
  linarith only [win_sq_le T w hf,h,mul_le_mul_of_nonneg_left (win_total_ge ht hq hf hs w) hp.le]

lemma win_divTotal {T S : Finset ℕ} {q : ℕ} (ht : ∀ p ∈ T, Nat.Prime p)
    (hq : q.Prime) (hq2 : 2 < q) (hf : FreePrimes q S) (hs : ∀ l ∈ S, l ∉ T)
    {B : ℝ} (hb : 0 < B) (hB : B^2 ≤ mass S) :
    ∀ᶠ w in windowLimit, ∀ A ⊆ winSet T q w, B * divTotal S A ≤
      B * mass S * mass A + 3 * mass S * mass (winSet T q w) := by
  filter_upwards [win_var_small ht hq hq2 hf hs ((sq_pos_of_pos hb).trans_le hB)] with w hw
  intro A ha
  refine (divTotal_le S A B).trans ?_
  linarith only [(divVar_mono S ha).trans hw,mul_le_mul hB (mass_mono ha)
    (mass_nonneg A) (mass_nonneg S)]
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

def winClass {q : ℕ} (T : Finset ℕ) (a : ZMod q) (w : ℕ × ℕ) :=
  (winSet T q w).filter (fun m => a*m = (carmichael m:ZMod q))

lemma winClass_sub {q : ℕ} (a : ZMod q) (T : Finset ℕ) (w : ℕ × ℕ) :
    winClass T a w ⊆ winSet T q w := filter_subset ..

lemma winClass_pieces {T : Finset ℕ} (ht : ∀ p ∈ T, Nat.Prime p)
    {q l : ℕ} {a b : ZMod q} (hq : q.Prime)
    (hl : l.Prime ∧ FreeAt q l) (he : b*l = a) (hlt : l ∉ T) (w : ℕ × ℕ) :
    mass (winClass T a w) ≤
      (l:ℝ)*mass (partDvd (winClass T b w) l) + (mass (winSet T q w)/l + edgeBelow q l w) +
      mass (winPart w (freeSlow q (l-1) (w.1*w.2))) + edgeAbove q l w := by
  let X := w.1*w.2
  let A := (winClass T a w).filter (fun m => l*m ≤ X)
  let U := A.filter (fun m => ¬l ∣ m ∧ l-1 ∣ carmichael m)
  have hs : winClass T a w ⊆ U ∪ partDvd (winSet T q w) l ∪ winPart w (freeSlow q (l-1) X) ∪
      rightEdge (freeSet q X) l X := by
    intro m hm
    have hw := (mem_filter.mp hm).1
    obtain ⟨hf,_,hlo,hup⟩ := winSet_mem.mp hw
    have hx : m ∈ freeSet q X := freeSet_mem.mpr ⟨hf,hup⟩
    by_cases hu : l*m ≤ X
    · refine mem_union_left _ ?_
      by_cases hd : l-1 ∣ carmichael m
      · refine mem_union_left _ ?_
        by_cases hn : l ∣ m
        · exact mem_union_right _ (mem_filter.mpr ⟨hw,hn⟩)
        exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hm,hu⟩,hn,hd⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hx,hd⟩,hlo⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hx,lt_of_not_ge hu⟩)
  have hu : U.image (l*·) ⊆ partDvd (winClass T b w) l := by
    intro n hn
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
    obtain ⟨hm,hn,hd⟩ := mem_filter.mp hm
    obtain ⟨hm,hx⟩ := mem_filter.mp hm
    obtain ⟨hm,hc⟩ := mem_filter.mp hm
    obtain ⟨hf,hs,hlow,_⟩ := winSet_mem.mp hm
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨winSet_mem.mpr ⟨hl.2.mul hf hq,
      screen_mul ht hl.1 hlt hs,hlow.trans_le (Nat.le_mul_of_pos_left _ hl.1.pos),hx⟩,
      ?_⟩,dvd_mul_right ..⟩
    rw [Nat.cast_mul,←mul_assoc,he,lam_preserved hl.1 hn hd,hc]
  have hp := hl.1.pos
  have h := mass_mono hu
  rw [mass_scaling _ hp,div_le_iff₀ (by positivity),mul_comm] at h
  refine (mass_mono hs).trans ((mass_union_le ..).trans (add_le_add ?_ le_rfl))
  exact (mass_union_le ..).trans (add_le_add ((mass_union_le ..).trans
    (add_le_add h (win_part_le hp T q w))) le_rfl)

lemma winClass_move {T : Finset ℕ} (ht : ∀ p ∈ T, Nat.Prime p)
    {q l : ℕ} {a b : ZMod q} (hq : q.Prime) (hq2 : 2 < q)
    (hl : l.Prime ∧ FreeAt q l) (he : b*l = a) {B : ℝ} (hb : 0 < B) (hbl : B ≤ l) (hlt : l ∉ T) :
    ∀ᶠ w in windowLimit, 1/(l:ℝ) * (B*mass (winClass T a w)) ≤
      B*mass (partDvd (winClass T b w) l) + 1/(l:ℝ) * (3 * mass (winSet T q w)) := by
  have hd := ((freeAt_prime hl.1).mp hl.2).2
  have hh := ((lowerEdge_tiny hq hq2 ht hl.1.pos).add (slow_window_tiny hq hq2 ht hd)).add
    (upperEdge_tiny hq hq2 ht hl.1.pos)
  filter_upwards [hh hb] with w hs
  have hp := hl.1.pos
  have hu : B * (mass (winSet T q w)/l) ≤ mass (winSet T q w) :=
    (mul_le_mul_of_nonneg_right hbl (div_nonneg (mass_nonneg _) (by positivity))).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  apply le_of_mul_le_mul_left _ (show 0 < (l:ℝ) by positivity)
  rw [←mul_assoc,mul_one_div_cancel (by positivity),one_mul,mul_add,
    ←mul_assoc _ (1/(l:ℝ)),mul_one_div_cancel (by positivity),one_mul]
  have h := winClass_pieces ht hq hl he hlt w
  unfold edgeBelow edgeAbove at h
  linarith only [hs,hu,mass_nonneg (winSet T q w),mul_le_mul_of_nonneg_left h hb.le]
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma winClass_compare {T : Finset ℕ} (ht : ∀ p ∈ T, Nat.Prime p) {q : ℕ} {a b : ZMod q} (hq : q.Prime) (hq2 : 2 < q)
    (ha : a ≠ 0) (hb : b ≠ 0) {B : ℝ} (hB : 0 < B) :
    ∀ᶠ X in windowLimit, B * mass (winClass T a X) ≤ B * mass (winClass T b X) +
      6 * mass (winSet T q X) := by
  by_cases he : a=b
  · subst b
    exact Eventually.of_forall fun X => le_add_of_nonneg_right
      (mul_nonneg (by norm_num) (mass_nonneg _))
  obtain ⟨S,hS,hf,h⟩ := many_movers hq ha hb he (B+(↑(T.sup id:ℕ):ℝ)+1)
  have hx : B ≤ B+(↑(T.sup id:ℕ):ℝ)+1 := by linarith [Nat.cast_nonneg (α:=ℝ) (T.sup id)]
  have hs : B^2 ≤ mass S := (pow_le_pow_left₀ hB.le hx 2).trans hS
  have hlt (l : ℕ) (hl : l ∈ S) : l ∉ T := by
    intro h'
    have hu : (l:ℝ) ≤ ↑(T.sup id:ℕ) := Nat.cast_le.mpr (le_sup (f:=id) h')
    linarith only [hu,(h l hl).2,hB]
  have hh : ∀ᶠ X in windowLimit, ∀ l ∈ S, 1/(l:ℝ) * (B*mass (winClass T a X)) ≤
      B*mass (partDvd (winClass T b X) l) + 1/(l:ℝ) * (3 * mass (winSet T q X)) :=
    (eventually_all_finset S).mpr fun l hl =>
      winClass_move ht hq hq2 (hf l hl) (h l hl).1 hB (hx.trans (h l hl).2) (hlt l hl)
  filter_upwards [hh,win_divTotal ht hq hq2 hf hlt hB hs] with X hx ht
  have hu := sum_le_sum hx
  rw [sum_add_distrib,←sum_mul,←sum_mul,←mul_sum] at hu
  apply le_of_mul_le_mul_left _ ((sq_pos_of_pos hB).trans_le hs)
  have h' := ht _ (winClass_sub b T X)
  unfold divTotal at h'
  rw [show mass S = ∑ l ∈ S, 1/(l:ℝ) from rfl] at h' ⊢
  linarith only [hu,h']

lemma win_partition {q : ℕ} [Fact q.Prime] (T : Finset ℕ) (X : ℕ × ℕ) :
    (∑ a ∈ univ.erase (0:ZMod q), mass (winClass T a X)) =
      mass (winSet T q X) := by
  let g := fun m : ℕ => (carmichael m:ZMod q) / (m:ZMod q)
  have hn (m : ℕ) (hm : m ∈ winSet T q X) : (m:ZMod q) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff ..).mp (winSet_mem.mp hm).1.1
  have hg (m : ℕ) (hm : m ∈ winSet T q X) : g m ∈ univ.erase (0:ZMod q) :=
    mem_erase.mpr ⟨div_ne_zero (mt (ZMod.natCast_eq_zero_iff ..).mp
      (winSet_mem.mp hm).1.2) (hn m hm),mem_univ _⟩
  rw [mass,←sum_fiberwise_of_maps_to hg]
  refine sum_congr rfl fun a _ => ?_
  have he : winClass T a X = (winSet T q X).filter fun m => g m = a := by
    unfold winClass
    apply filter_congr
    intro m hm
    rw [show g m = (carmichael m:ZMod q) / m from rfl,div_eq_iff (hn m hm),eq_comm]
  rw [he]; rfl

lemma winClass_lower {T : Finset ℕ} (ht : ∀ p ∈ T, Nat.Prime p)
    {q : ℕ} {a : ZMod q} (hq : q.Prime) (hq2 : 2 < q)
    (ha : a ≠ 0) {B : ℝ} (hb : 0 < B) :
    ∀ᶠ X in windowLimit, B * (mass (winSet T q X) -
      ((q:ℝ)-1)*mass (winClass T a X)) ≤
      6*((q:ℝ)-1) * mass (winSet T q X) := by
  let : Fact q.Prime := ⟨hq⟩
  let S := univ.erase (0:ZMod q)
  have hS : (S.card:ℝ) = (q:ℝ)-1 := by
    rw [show S.card = q-1 by unfold S; rw [card_erase_of_mem
      (mem_univ (0:ZMod q)),card_univ,ZMod.card],Nat.cast_sub hq.one_lt.le,Nat.cast_one]
  have h : ∀ᶠ X in windowLimit, ∀ b ∈ S,
      B*mass (winClass T b X) ≤
      B*mass (winClass T a X) + 6*mass (winSet T q X) :=
    (eventually_all_finset S).mpr fun _ h' =>
      winClass_compare ht hq hq2 (mem_erase.mp h').1 ha hb
  filter_upwards [h] with X hx
  have hh := sum_le_sum hx
  rw [←mul_sum,sum_const,nsmul_eq_mul,hS,show S = univ.erase (0:ZMod q) from rfl,
    win_partition] at hh
  linarith only [hh]

lemma winClass_surplus {T : Finset ℕ} (ht : ∀ p ∈ T, Nat.Prime p)
    {q : ℕ} {a : ZMod q} (hq : q.Prime) (hq2 : 2 < q) (ha : a ≠ 0) :
    ∀ᶠ X in windowLimit, mass (winSet T q X) ≤
      2*(q:ℝ)*(q-1:ℝ)*(mass (winClass T a X)-mass (winSet T q X)/q) := by
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq.pos
  filter_upwards [winClass_lower ht hq hq2 ha (show 0 < 12*(q:ℝ)*q by positivity)] with X hx
  have hd : (q:ℝ)*(mass (winSet T q X)/q) = mass (winSet T q X) :=
    mul_div_cancel₀ _ hq0.ne'
  apply le_of_mul_le_mul_left _ (show 0 < (6:ℝ)*q by positivity)
  linarith only [hx,mass_nonneg (winSet T q X),
    congrArg (fun t : ℝ => (q:ℝ)*(q-1)*t) hd]

end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

def winI (w : ℕ × ℕ) := winPart w (Icc 1 (w.1*w.2))

lemma winI_mem {w : ℕ × ℕ} {n : ℕ} : n ∈ winI w ↔ w.2 < n ∧ n ≤ w.1*w.2 := by
  rw [winI,winPart,mem_filter,mem_Icc]
  omega

lemma winI_sub (w : ℕ × ℕ) : winI w ⊆ Icc 1 (w.1*w.2) := filter_subset ..

lemma win_drop {q : ℕ} (hq : q.Prime) (hq2 : 2 < q) (T : Finset ℕ) (w : ℕ × ℕ) :
    mass (winPart w (screened T (dropped q (w.1*w.2)))) ≤
      mass (winSet T q w)/q + edgeBelow q q w := by
  apply win_image_le hq.pos
  intro n hn
  obtain ⟨hn,hl⟩ := mem_filter.mp hn
  obtain ⟨hn,ht⟩ := mem_filter.mp hn
  have hu := (mem_Icc.mp (mem_filter.mp hn).1).2
  rw [dropped_image hq hq2] at hn
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
  exact ⟨m,rfl,(freeSet_mem.mp hm).1,screen_down ht (dvd_mul_left ..),hl,hu⟩

noncomputable def winGated (T : Finset ℕ) (q : ℕ) (w : ℕ × ℕ) :=
  ∑ m ∈ screened T (winI w), (skipDiv q m - skipDiv q (gapPrime m)) * (1/(m:ℝ))

lemma winGated_eq (T : Finset ℕ) (q : ℕ) (w : ℕ × ℕ) :
    winGated T q w = mass (winClass T (1:ZMod q) w) -
      mass (winPart w (screened T (dropped q (w.1*w.2)))) := by
  let X := w.1*w.2
  have he : ∀ A ⊆ Icc 1 X, ∑ m ∈ screened T (winI w), (if m ∈ A then 1 else 0 : ℝ) * (1/(m:ℝ)) =
      mass (winPart w (screened T A)) := by
    intro A ha
    have hh : (screened T (winI w)).filter (· ∈ A) = winPart w (screened T A) := by
      ext m
      simp only [screened,winI,winPart,mem_filter]
      exact ⟨fun h => ⟨⟨h.2,h.1.2⟩,h.1.1.2⟩,fun h => ⟨⟨⟨ha h.1.1,h.2⟩,h.1.2⟩,h.1.1⟩⟩
    simp only [ite_mul,one_mul,zero_mul,←sum_filter,hh,mass]
  have h₁ : relClass (1:ZMod q) X ⊆ Icc 1 X := (relClass_sub _ _).trans (filter_subset ..)
  have h₂ : dropped q X ⊆ Icc 1 X := filter_subset ..
  have h : winClass T (1:ZMod q) w = winPart w (screened T (relClass (1:ZMod q) X)) := by
    ext m
    simp only [winClass,winPart,screened,winSet,relClass,mem_filter,X]
    tauto
  rw [h,←he _ h₁,←he _ h₂,←sum_sub_distrib]
  exact sum_congr rfl fun m hm => by
    rw [skipDiv_difference (winI_sub w (screened_sub _ _ hm)),sub_mul]

noncomputable def winDrift (T : Finset ℕ) (w : ℕ × ℕ) :=
  ∑ m ∈ winI w, (sieveBit T m - sieveBit T (gapPrime m)) * (1/(m:ℝ))

lemma winGated_error (T : Finset ℕ) (q : ℕ) (w : ℕ × ℕ) :
    |winDrift (insert q T) w - winGated T q w| ≤ mass (winPart w (stale T (w.1*w.2))) := by
  let f := fun m => (sieveBit T m - sieveBit T (gapPrime m)) * skipDiv q (gapPrime m)
  have h : winDrift (insert q T) w - winGated T q w =
      ∑ m ∈ winI w, f m * (1/(m:ℝ)) := by
    rw [winDrift,winGated,screened,sum_filter,←sum_sub_distrib]
    refine sum_congr rfl fun m _ => ?_
    rw [sieveBit_insert,sieveBit_insert]
    unfold f sieveBit
    split_ifs <;> ring
  have hs : winPart w (stale T (w.1*w.2)) ⊆ winI w := filter_subset_filter _ (stale_sub ..)
  have hz (m : ℕ) (hm : m ∈ winI w) (hn : m ∉ winPart w (stale T (w.1*w.2))) :
      f m * (1/(m:ℝ)) = 0 := by
    unfold f
    rw [sieveBit_stable (winI_sub w hm) (fun h => hn (mem_filter.mpr ⟨h,(winI_mem.mp hm).1⟩)),
      sub_self,zero_mul,zero_mul]
  rw [h,←sum_subset hs hz]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun m hm => ?_)
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1/(m:ℝ))]
  refine mul_le_of_le_one_left (by positivity) ?_
  unfold f
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (by unfold skipDiv;split <;> norm_num)).trans
    (sieveBit_diff ..)
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma win_surplus {q : ℕ} (hq : q.Prime) (hq2 : 2 < q)
    {T : Finset ℕ} (ht : ∀ p ∈ T, Nat.Prime p ∧ p < q) :
    ∀ᶠ w in windowLimit, mass (winSet T q w) ≤ 4*(q:ℝ)*(q-1:ℝ)*winDrift (insert q T) w := by
  let : Fact q.Prime := ⟨hq⟩
  have h1 : 1 < (q:ℝ) := by exact_mod_cast hq.one_lt
  have ht' : ∀ p ∈ T, Nat.Prime p := fun p h => (ht p h).1
  have hK : 0 < 4*(q:ℝ)*(q-1:ℝ) := by positivity
  have h := (lowerEdge_tiny hq hq2 ht' hq.pos).add (stale_window_tiny hq hq2 ht)
  filter_upwards [winClass_surplus ht' hq hq2 (one_ne_zero : (1:ZMod q) ≠ 0),h hK] with w hw he
  have hh := (abs_le.mp (winGated_error T q w)).1
  rw [winGated_eq] at hh
  have hd := win_drop hq hq2 T w
  unfold edgeBelow at hd
  linarith only [hw,he,mul_le_mul_of_nonneg_left hh hK.le,mul_le_mul_of_nonneg_left hd hK.le]

lemma win_surplus_rate {q : ℕ} (hq : q.Prime) (hq2 : 2 < q)
    {T : Finset ℕ} (ht : ∀ p ∈ T, Nat.Prime p ∧ p < q) {B : ℝ} (hb : 0 < B) :
    ∀ᶠ w in windowLimit, B*(Real.log (w.1*w.2 : ℕ))^((1:ℝ)-(q.totient:ℝ)⁻¹) ≤
      Real.log (w.1*w.2 : ℕ) * winDrift (insert q T) w := by
  obtain ⟨C,hc,hC⟩ := free_mass_lower hq
  have h1 : 1 < (q:ℝ) := by exact_mod_cast hq.one_lt
  let K := 4*(q:ℝ)*(q-1:ℝ)
  have hk : 0 < K := by unfold K; positivity
  filter_upwards [win_surplus hq hq2 ht,window_top.eventually hC,
    win_lower hq hq2 (fun p h => (ht p h).1) (show 0 < K*B*C by positivity)] with w h hw hu
  apply le_of_mul_le_mul_left _ hk
  change mass (winSet T q w) ≤ K*winDrift (insert q T) w at h
  linarith only [mul_le_mul_of_nonneg_left hw (mul_pos hk hb).le,hu,
    mul_le_mul_of_nonneg_left h (log_nat_nonneg (w.1*w.2))]
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

open scoped Classical in
noncomputable def longGaps (X : ℕ) :=
  (Icc 1 (2*X)).filter fun k => Odd k ∧ 1 ≤ Real.log X * relGap k

lemma longGaps_mem {k X : ℕ} : k ∈ longGaps X ↔
    (1 ≤ k ∧ k ≤ 2*X) ∧ Odd k ∧ 1 ≤ Real.log X * relGap k := by
  classical
  rw [longGaps,mem_filter,mem_Icc]

lemma longGaps_down {k X : ℕ} (hk : k ∈ longGaps X) (d : ℕ) (hd : d ∣ k) :
    d ∈ longGaps X := by
  obtain ⟨⟨hl,hu⟩,ho,h⟩ := longGaps_mem.mp hk
  exact longGaps_mem.mpr ⟨⟨Nat.pos_of_dvd_of_pos hd hl,(Nat.le_of_dvd hl hd).trans hu⟩,
    ho.of_dvd_nat hd,h.trans (mul_le_mul_of_nonneg_left (relGap_anti hl hd) (log_nat_nonneg _))⟩

lemma longGaps_pp {k X : ℕ} (hx : 2 ≤ Real.log X) (hk : k ≤ X) (ho : Odd k)
    (hpp : IsPrimePow k) : k ∈ longGaps X := by
  obtain ⟨p,a,hp,ha,rfl⟩ := (isPrimePow_nat_iff _).mp hpp
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  have ho' := ho.of_dvd_nat (dvd_pow_self p (Nat.succ_ne_zero a))
  have h2 : p ≠ 2 := by have := Nat.odd_iff.mp ho';omega
  have hp1 := hp.pos
  have hh : p^(a+1) ≤ 2*carmichael (p^(a+1)) := by
    rw [carmichael_pow_of_prime_ne_two _ hp h2,Nat.totient_prime_pow_succ hp,
      pow_succ,mul_left_comm]
    exact Nat.mul_le_mul_left _ (by have := hp.two_le;omega)
  have hh' : 1 ≤ 2*relGap (p^(a+1)) := by
    rw [relGap,←mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast hh
  exact longGaps_mem.mpr ⟨⟨Nat.one_le_iff_ne_zero.mpr (by positivity),by omega⟩,ho,hh'.trans
    (mul_le_mul_of_nonneg_right hx (relGap_nn _))⟩

lemma longGaps_mass (X : ℕ) :
    mass (longGaps X) ≤ (Real.log X)^((1:ℝ)/8) *
      ∑ k ∈ longGaps X, moment 8 k * (k:ℝ)⁻¹ := by
  rw [mass,mul_sum]
  apply sum_le_sum
  intro k hk
  have ht := Real.one_le_rpow (longGaps_mem.mp hk).2.2 (by norm_num : (0:ℝ) ≤ 1/8)
  rw [Real.mul_rpow (log_nat_nonneg _) (relGap_nn _)] at ht
  rw [←mul_assoc,one_div]
  refine le_mul_of_one_le_left (by positivity) ?_
  simpa [moment] using ht

lemma win_log_top : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma log_double {X : ℕ} (hx : 2 ≤ X) :
    Real.log X ≤ Real.log (2*X:ℕ) ∧ Real.log (2*X:ℕ) ≤ 2*Real.log X := by
  have hp : 0 < X := by omega
  have hh := Real.log_le_log (show 0 < ((2:ℕ):ℝ) by norm_num) (Nat.cast_le.mpr hx)
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
  constructor <;> linarith [log_nat_nonneg 2]

lemma longGaps_count :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      ((longGaps X).card:ℝ)*Real.log X ≤ C*X*(Real.log X)^((1:ℝ)/4) := by
  obtain ⟨C,hc,h⟩ := odd_moment_sum (by norm_num : (0:ℝ) < 1/8) (by decide : 0 < 8)
  have h4 := Real.log_pos (by norm_num : (1:ℝ) < 4)
  refine ⟨(Real.log 4 + 5)*4*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 2,win_log_top.eventually (eventually_ge_atTop 1)] with X hx hl
  have hd := log_double hx
  have hu := h (2*X) (by omega) (hl.trans hd.1) (longGaps X)
    (fun _ hk => ⟨(longGaps_mem.mp hk).2.1,(longGaps_mem.mp hk).1.2⟩)
  have hp : 0 < Real.log X := by linarith
  have he : (Real.log (2*X:ℕ))^((1:ℝ)/8) ≤ 2*(Real.log X)^((1:ℝ)/8) := by
    refine (Real.rpow_le_rpow (log_nat_nonneg _) hd.2 (by norm_num : (0:ℝ) ≤ 1/8)).trans ?_
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hp.le]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by norm_num)
      (by norm_num)) (by positivity)
  have hm : mass (longGaps X) ≤ 2*C*(Real.log X)^((1:ℝ)/4) := by
    refine (longGaps_mass X).trans ((mul_le_mul_of_nonneg_left
      (hu.trans (mul_le_mul_of_nonneg_left he hc.le)) (by positivity)).trans_eq ?_)
    rw [show (1:ℝ)/4 = 1/8+1/8 by norm_num,Real.rpow_add hp]
    ring
  have hh := downset_count (show longGaps X ⊆ Icc 1 (2*X) from filter_subset ..)
    (fun _ hk => longGaps_down hk)
  refine ((mul_le_mul_of_nonneg_left hd.1 (Nat.cast_nonneg _)).trans hh).trans ?_
  refine (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (Real.log 4 + 5)*(↑(2*X:ℕ):ℝ))).trans_eq ?_
  push_cast
  ring
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

noncomputable def rim (X : ℕ) := Ioc X (X + ⌊2*(X:ℝ)/Real.log X⌋₊)

lemma rim_cost (X : ℕ) (hx : 0 < Real.log X) :
    ((rim X).card:ℝ) * Real.log X ≤ 2*X := by
  rw [rim,Nat.card_Ioc,Nat.add_sub_cancel_left]
  exact (le_div_iff₀ hx).mp (Nat.floor_le (by positivity))

lemma short_gap {k X : ℕ} (hk : 0 < k) (hu : k ≤ 2*X) (ho : Odd k)
    (h : k ∉ longGaps X) : Real.log X * carmichael k ≤ k := by
  have h' : Real.log X * relGap k ≤ 1 := (lt_of_not_ge
    (fun ht => h (longGaps_mem.mpr ⟨⟨hk,hu⟩,ho,ht⟩))).le
  rwa [relGap,←mul_div_assoc,div_le_iff₀ (by positivity),one_mul] at h'

lemma short_rim {k X : ℕ} (hx : 0 < Real.log X) (hk : X < k)
    (hu : k ≤ 2*X) (ho : Odd k) (h : k ∉ longGaps X) (hg : gapPrime k ≤ X) :
    k ∈ rim X := by
  have hb := short_gap (by omega) hu ho h
  have hc : k-X ≤ carmichael k := by unfold gapPrime at hg;omega
  have ht : carmichael k ≤ ⌊2*(X:ℝ)/Real.log X⌋₊ := by
    apply Nat.le_floor
    rw [le_div_iff₀ hx,mul_comm]
    exact hb.trans (by exact_mod_cast hu)
  exact mem_Ioc.mpr ⟨hk,by omega⟩

def winBack (T : Finset ℕ) (w : ℕ × ℕ) :=
  (winI w).filter fun k => screen T (gapPrime k)

noncomputable def winCost (T : Finset ℕ) (w : ℕ × ℕ) (k : ℕ) :=
  let X := w.1*w.2
  let L := Real.log X
  (if k ∈ winBack T w then (w.2:ℝ)*L*(1/(k:ℝ)) else 0) + 2 +
    (if k ∈ longGaps X then L else 0) + (if k ∈ rim X then L else 0)

lemma winCost_nn (T : Finset ℕ) (w : ℕ × ℕ) (k : ℕ) : 0 ≤ winCost T w k := by
  have h := log_nat_nonneg (w.1*w.2)
  unfold winCost
  dsimp only
  split_ifs <;> positivity

lemma winCost_covers {T : Finset ℕ} {w : ℕ × ℕ} {k : ℕ}
    (hx : 0 < Real.log (w.1*w.2 : ℕ)) (hk : 0 < k) (ho : Odd k) (hku : k ≤ 2*(w.1*w.2))
    (hm : gapPrime k ∈ screened T (winI w)) :
    (w.2:ℝ)*Real.log (w.1*w.2 : ℕ)*(1/(gapPrime k:ℝ)) ≤ winCost T w k := by
  let X := w.1*w.2
  let L := Real.log X
  obtain ⟨hm,hs⟩ := mem_filter.mp hm
  obtain ⟨hl,hu⟩ := winI_mem.mp hm
  have h0 : 0 < gapPrime k := by omega
  have h1 : (w.2:ℝ)*L*(1/(gapPrime k:ℝ)) ≤ L := by
    rw [mul_one_div,div_le_iff₀ (by positivity),mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hl.le) hx.le
  have hd : 0 < L := hx
  have hle : (w.2:ℝ)*L*(1/(gapPrime k:ℝ)) ≤ winCost T w k := by
    by_cases he : k ∈ longGaps X
    · refine h1.trans ?_
      unfold winCost
      change L ≤ _ + (if k ∈ longGaps X then L else 0) + _
      rw [if_pos he]
      exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (by dsimp [L,X] at *;split <;> positivity))
        (by split <;> positivity)
    by_cases hu' : X < k
    · have hr := short_rim hd hu' (by omega) ho he hu
      refine h1.trans ?_
      unfold winCost
      change L ≤ _ + (if k ∈ rim X then L else 0)
      rw [if_pos hr]
      exact le_add_of_nonneg_left (by dsimp [L,X] at *;split_ifs <;> positivity)
    have hb : k ∈ winBack T w :=
      mem_filter.mpr ⟨winI_mem.mpr ⟨hl.trans_le (gapPrime_le _),le_of_not_gt hu'⟩,hs⟩
    have hh : (w.2:ℝ)*L*(1/(gapPrime k:ℝ)) ≤ (w.2:ℝ)*L*(1/(k:ℝ)) + 2 := by
      have h' := short_gap hk (by omega : k ≤ 2*X) ho he
      have hn : (w.2:ℝ) ≤ gapPrime k := Nat.cast_le.mpr hl.le
      have hi : (k:ℝ) = gapPrime k + (carmichael k:ℝ) := by
        exact_mod_cast (Nat.sub_add_cancel (lam_le_self hk)).symm
      have h'' : L * carmichael k ≤ k := h'
      field_simp
      nlinarith only [mul_le_mul hn h'' (by positivity) (by positivity),
        congrArg (fun t : ℝ => (w.2:ℝ)*L*t) hi,mul_nonneg (Nat.cast_nonneg (α:=ℝ) (gapPrime k))
          (Nat.cast_nonneg k)]
    refine hh.trans ?_
    unfold winCost
    dsimp only
    rw [if_pos hb]
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by split <;> positivity))
      (by split <;> positivity)
  exact hle
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma win_indicator_le {A B : Finset ℕ} {L : ℝ} (hl : 0 ≤ L) :
    (∑ k ∈ B, if k ∈ A then L else 0) ≤ (A.card:ℝ)*L := by
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    (card_le_card (fun _ hk => (mem_filter.mp hk).2))) hl

lemma winCost_sum {w : ℕ × ℕ} (T : Finset ℕ) (hx : 0 < Real.log (w.1*w.2 : ℕ)) :
    ∑ k ∈ Icc 1 (2*(w.1*w.2)), winCost T w k ≤
      (w.2:ℝ)*Real.log (w.1*w.2 : ℕ)*mass (winBack T w) +
      ((longGaps (w.1*w.2)).card:ℝ)*Real.log (w.1*w.2 : ℕ) + 6*(↑(w.1*w.2:ℕ):ℝ) := by
  let X := w.1*w.2
  let L := Real.log X
  let B := Icc 1 (2*X)
  have h : B.filter (· ∈ winBack T w) = winBack T w := by
    ext k
    rw [mem_filter]
    refine and_iff_right_of_imp ?_
    intro hk
    obtain ⟨hl,hx⟩ := winI_mem.mp (mem_filter.mp hk).1
    exact mem_Icc.mpr ⟨by omega,by dsimp [X];omega⟩
  have h1 : (∑ k ∈ B, if k ∈ winBack T w then (w.2:ℝ)*L*(1/(k:ℝ)) else 0) =
      (w.2:ℝ)*L*mass (winBack T w) := by rw [←sum_filter,h,←mul_sum,mass]
  have h2 : (∑ _k ∈ B, (2:ℝ)) = 4*X := by simp [B,Nat.card_Icc];ring
  have h3 := win_indicator_le (A:=longGaps X) (B:=B) hx.le
  have h4 := (win_indicator_le (A:=rim X) (B:=B) hx.le).trans (rim_cost X hx)
  simp only [winCost,sum_add_distrib]
  linarith only [h1,h2,h3,h4]

lemma winDrift_eq (T : Finset ℕ) (w : ℕ × ℕ) :
    winDrift T w = mass (screened T (winI w)) - mass (winBack T w) := by
  simp only [winDrift,sub_mul,sieveBit,ite_mul,zero_mul,one_mul,sum_sub_distrib,
    ←sum_filter,mass,screened,winBack]

lemma win_scaled_mass {w : ℕ × ℕ} {A B : Finset ℕ} (ha : A ⊆ winI w) (hb : A ⊆ B) :
    (w.2:ℝ)*Real.log (w.1*w.2 : ℕ)*mass A ≤ (B.card:ℝ)*Real.log (w.1*w.2 : ℕ) := by
  have hl := log_nat_nonneg (w.1*w.2)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hb)) hl)
  rw [mass,mul_sum,show (A.card:ℝ)*Real.log (w.1*w.2 : ℕ) = ∑ _k ∈ A, Real.log (w.1*w.2 : ℕ) by simp]
  apply sum_le_sum
  intro k hk
  have h := (winI_mem.mp (ha hk)).1
  have hk0 : 0 < k := by omega
  rw [mul_one_div,div_le_iff₀ (by positivity),mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h.le) hl

lemma win_covered {w : ℕ × ℕ} {T : Finset ℕ} (ht : 2 ∈ T)
    (hn : 1 ≤ w.2) (hx : 0 < Real.log (w.1*w.2 : ℕ)) :
    (w.2:ℝ)*Real.log (w.1*w.2 : ℕ)*
        mass (screened T (winI w) \ earlyMiss T (w.1*w.2)) ≤
      ∑ k ∈ Icc 1 (2*(w.1*w.2)), winCost T w k := by
  rw [mass,mul_sum]
  apply charge_cover _ _ gapPrime _ _ (fun k _ => winCost_nn T w k)
  intro m hm
  obtain ⟨hm,he⟩ := mem_sdiff.mp hm
  obtain ⟨hi,hs⟩ := mem_filter.mp hm
  obtain ⟨hl,hu⟩ := winI_mem.mp hi
  have hh : m ∈ (Icc 1 (2*m)).image gapPrime := by
    by_contra ht'
    exact he (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hu⟩,hs⟩,ht'⟩)
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hh
  obtain ⟨hk,hh⟩ := mem_Icc.mp hk
  have ho := (gapPrime_odd_input (screen_odd ht hs) (by omega)).2
  exact ⟨k,mem_Icc.mpr ⟨hk,by omega⟩,rfl,winCost_covers hx hk ho (by omega) hm⟩

lemma win_earlyMiss {w : ℕ × ℕ} {T : Finset ℕ} (ht : 2 ∈ T)
    (hn : 1 ≤ w.2) (hx : 0 < Real.log (w.1*w.2 : ℕ)) :
    (w.2:ℝ)*Real.log (w.1*w.2 : ℕ)*winDrift T w ≤
      ((earlyMiss T (w.1*w.2)).card:ℝ)*Real.log (w.1*w.2 : ℕ) +
      ((longGaps (w.1*w.2)).card:ℝ)*Real.log (w.1*w.2 : ℕ) + 6*(↑(w.1*w.2:ℕ):ℝ) := by
  let A := screened T (winI w)
  let B := earlyMiss T (w.1*w.2)
  have hs : A = (A \ B) ∪ (A ∩ B) := by ext; simp; tauto
  have hh : mass A ≤ mass (A \ B) + mass (A ∩ B) :=
    (congrArg mass hs).le.trans (mass_union_le ..)
  have he := win_scaled_mass ((inter_subset_left (s₁:=A) (s₂:=B)).trans
    (screened_sub T (winI w))) inter_subset_right
  have hu := (win_covered ht hn hx).trans (winCost_sum T hx)
  rw [winDrift_eq]
  linarith only [he,hu,mul_le_mul_of_nonneg_left hh (show 0 ≤ (w.2:ℝ)*Real.log (w.1*w.2 : ℕ)
    by positivity)]
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma earlyMiss_never {T : Finset ℕ} {Z X : ℕ} (ht : 2 ∈ T)
    (hs : Nat.primesLE Z ⊆ T) (hx : 2 ≤ Real.log X) :
    (earlyMiss T X).card ≤ (neverHit Z X).card + (longGaps X).card := by
  refine le_trans (card_le_card ?_) (card_union_le ..)
  intro m hm
  obtain ⟨⟨hl,hu⟩,hh,_⟩ := earlyMiss_iff.mp hm
  by_cases hp : IsPrimePow m
  · exact mem_union_right _ (longGaps_pp hx hu (screen_odd ht hh) hp)
  exact mem_union_left _ (neverHit_mem.mpr ⟨⟨hl,hu⟩,fun p h hd => lt_of_not_ge
    (fun he => hh p (hs (Nat.mem_primesLE.mpr ⟨he,h⟩)) hd),earlyMiss_permanent ht hm hp⟩)

lemma win_never_budget :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ w in windowLimit, ∀ T : Finset ℕ, 2 ∈ T →
      ∀ Z, Nat.primesLE Z ⊆ T →
      (w.2:ℝ)*Real.log (w.1*w.2 : ℕ)*winDrift T w ≤
        ((neverHit Z (w.1*w.2)).card:ℝ)*Real.log (w.1*w.2 : ℕ) +
        C*(↑(w.1*w.2:ℕ):ℝ)*(Real.log (w.1*w.2 : ℕ))^((1:ℝ)/4) := by
  obtain ⟨C,hc,h⟩ := longGaps_count
  refine ⟨2*C+6,by positivity,?_⟩
  filter_upwards [window_size 1,window_top.eventually h,
    window_top.eventually (win_log_top.eventually (eventually_ge_atTop 2))] with w hw hh hl
  intro T ht Z hs
  let X := w.1*w.2
  change 2 ≤ Real.log X at hl
  have h0 : 0 < Real.log X := by linarith
  have he : ((earlyMiss T X).card:ℝ) ≤ (neverHit Z X).card + ((longGaps X).card:ℝ) :=
    by exact_mod_cast earlyMiss_never ht hs hl
  linarith only [win_earlyMiss ht hw.2.1 h0,hh,mul_le_mul_of_nonneg_right he h0.le,
    mul_le_mul_of_nonneg_left (Real.one_le_rpow (show 1 ≤ Real.log X by linarith)
      (by norm_num : (0:ℝ) ≤ 1/4)) (Nat.cast_nonneg (α:=ℝ) X)]

lemma win_never_rate {q : ℕ} (hq : q.Prime) (hq2 : 2 < q)
    {T : Finset ℕ} (ht : ∀ p ∈ T, Nat.Prime p ∧ p < q) (ht2 : 2 ∈ T)
    {Z : ℕ} (hs : Nat.primesLE Z ⊆ T) :
    ∀ᶠ w in windowLimit, (w.2:ℝ) ≤
      ((neverHit Z (w.1*w.2)).card:ℝ)*(Real.log (w.1*w.2 : ℕ))^((q.totient:ℝ)⁻¹) := by
  obtain ⟨C,hc,h⟩ := win_never_budget
  let t := (q.totient:ℝ)⁻¹
  have he : 2 ≤ (q.totient:ℝ) := by exact_mod_cast (show 2 ≤ q.totient by
    rw [Nat.totient_prime hq];omega)
  have ht' : (1:ℝ)/4 < 1-t := by
    have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) he
    rw [one_div,one_div] at h
    unfold t; linarith
  have hd : ∀ᶠ w in windowLimit, C*(w.1:ℝ)*(Real.log (w.1*w.2 : ℕ))^((1:ℝ)/4) ≤
      (Real.log (w.1*w.2 : ℕ))^(1-t) := by
    rw [eventually_curry_iff]
    filter_upwards [eventually_gt_atTop 0] with D hd
    have hm : Tendsto (fun N => D*N) atTop atTop := tendsto_atTop_mono
      (fun N => Nat.le_mul_of_pos_left N hd) tendsto_id
    exact hm.eventually (log_dominates ht' (C*D))
  filter_upwards [h,hd,win_surplus_rate hq hq2 ht (by norm_num : (0:ℝ)<2),
    window_top.eventually (win_log_top.eventually (eventually_gt_atTop 0))] with w hw hd hh hl
  let X := w.1*w.2
  change 0 < Real.log X at hl
  have hu := hw (insert q T) (mem_insert_of_mem ht2) Z (hs.trans (subset_insert ..))
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hl (1-t))
  rw [mul_assoc,←Real.rpow_add hl,show (q.totient:ℝ)⁻¹+(1-t) = 1 by unfold t;ring,Real.rpow_one]
  have hX : (X:ℝ) = (w.1:ℝ)*w.2 := Nat.cast_mul .. 
  have h0 : C*(X:ℝ)*(Real.log X)^((1:ℝ)/4) ≤ (w.2:ℝ)*(Real.log X)^(1-t) := by
    nth_rw 1 [hX]
    linarith only [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α:=ℝ) w.2)]
  linarith only [hu,h0,mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) w.2)]
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma neverHit_mono {X Y : ℕ} (h : X ≤ Y) (Z : ℕ) : neverHit Z X ⊆ neverHit Z Y := by
  intro m hm
  obtain ⟨⟨hl,hu⟩,ht,hh⟩ := neverHit_mem.mp hm
  exact neverHit_mem.mpr ⟨⟨hl,hu.trans h⟩,ht,hh⟩

lemma neverHit_sub (Z X : ℕ) : neverHit Z X ⊆ missingRough Z X := by
  intro m hm
  obtain ⟨⟨hl,hu⟩,ht,hh⟩ := neverHit_mem.mp hm
  refine missingRough_mem.mpr ⟨mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega,hu⟩,?_⟩,ht⟩
  intro h
  obtain ⟨k,_,he⟩ := mem_image.mp h
  exact hh k he

lemma win_to_all {Z : ℕ} {t ε : ℝ} (ht : 0 ≤ t) (he : t < ε)
    (h : ∀ᶠ w in windowLimit, (w.2:ℝ) ≤
      ((neverHit Z (w.1*w.2)).card:ℝ)*(Real.log (w.1*w.2 : ℕ))^t) :
    ∀ᶠ X : ℕ in atTop, (X:ℝ) < ((neverHit Z X).card:ℝ)*(Real.log X)^ε := by
  rw [eventually_curry_iff] at h
  obtain ⟨D,hD,hd⟩ := (h.and (eventually_gt_atTop 0)).exists
  have hu := Nat.tendsto_div_const_atTop hd.ne'
  filter_upwards [hu.eventually hD,hu.eventually (eventually_gt_atTop 0),
    log_dominates he (2*D)] with X h hn hl
  let N := X/D
  have hN : 0 < N := hn
  have hp : D*N ≤ X := Nat.mul_div_le .. 
  have hx : X < 2*D*N := by
    have h' : X < D*N+D := by
      have hm := Nat.mod_lt X hd
      have he := Nat.mod_add_div X D
      unfold N; omega
    rw [mul_assoc,two_mul]
    exact h'.trans_le (Nat.add_le_add_left (Nat.le_mul_of_pos_right D hN) _)
  have hh : (N:ℝ) ≤ ((neverHit Z X).card:ℝ)*(Real.log X)^t := by
    exact h.trans (mul_le_mul (Nat.cast_le.mpr (card_le_card (neverHit_mono hp Z)))
      (Real.rpow_le_rpow (log_nat_nonneg (D*N))
        (Real.log_le_log (by positivity) (Nat.cast_le.mpr hp)) ht)
      (Real.rpow_nonneg (log_nat_nonneg (D*N)) _) (by positivity))
  calc
    (X:ℝ) < 2*D*(N:ℝ) := by exact_mod_cast hx
    _ ≤ 2*D*(((neverHit Z X).card:ℝ)*(Real.log X)^t) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ = ((neverHit Z X).card:ℝ)*(2*D*(Real.log X)^t) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)

theorem neverHit_count (Z : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, (X:ℝ) < ((neverHit Z X).card:ℝ)*(Real.log X)^ε := by
  obtain ⟨N,hn⟩ := exists_nat_gt ε⁻¹
  obtain ⟨q,hq,hpr⟩ := Nat.exists_infinite_primes (N+Z+3)
  let T := Nat.primesLE (Z+2)
  have ht : ∀ p ∈ T, Nat.Prime p ∧ p < q :=
    fun _ hp => ⟨(Nat.mem_primesLE.mp hp).2,(Nat.mem_primesLE.mp hp).1.trans_lt (by omega)⟩
  have hu : ε⁻¹ < (q.totient:ℝ) :=
    hn.trans_le (Nat.cast_le.mpr (by rw [Nat.totient_prime hpr];omega))
  have hδ : (q.totient:ℝ)⁻¹ < ε := by
    simpa using (one_div_lt_one_div_of_lt (inv_pos.mpr he) hu)
  exact win_to_all (by positivity) hδ (win_never_rate hpr (by omega) ht
    (Nat.mem_primesLE.mpr ⟨by omega,Nat.prime_two⟩) (Nat.primesLE_mono (by omega)))

theorem missingRough_all (Z : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, (X:ℝ) < ((missingRough Z X).card:ℝ)*(Real.log X)^ε := by
  filter_upwards [neverHit_count Z he] with X h
  exact h.trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (neverHit_sub Z X)))
    (Real.rpow_nonneg (log_nat_nonneg _) _))
end OMA.A277312

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma stock_lower_all (a : ℝ) (Z : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, Real.log X - ε * sieveScale X ≤ Real.log (stock a X Z) := by
  apply ((missingRough_all Z he).and (eventually_ge_atTop 2)).mono
  rintro X ⟨hx,hX⟩
  have hp : 0 < heightLog X := Real.log_pos (by exact_mod_cast (by omega : 1 < 2*X))
  have ht : Real.log X ≤ heightLog X :=
    Real.log_le_log (by positivity) (Nat.cast_le.mpr (by omega : X ≤ 2*X))
  have hu : (X:ℝ) / (heightLog X)^ε ≤ stock a X Z := by
    rw [div_le_iff₀ (by positivity)]
    exact hx.le.trans (mul_le_mul (le_add_of_nonneg_right (by positivity : 0 ≤ (X:ℝ)/(heightLog X)^a))
      (Real.rpow_le_rpow (log_nat_nonneg _) ht he.le)
      (Real.rpow_nonneg (log_nat_nonneg _) _) ((stock_pos a (by omega : 0 < X) Z).le))
  have hh := Real.log_le_log (by positivity) hu
  rw [Real.log_div (by positivity) (by positivity),Real.log_rpow hp] at hh
  exact hh

theorem lossOver_all (hf : {n : ℕ | 1 ≤ n ∧ a n = prime n ^ 2}.Finite)
    {a β c : ℝ} (hb : 0 ≤ β) (ha : a+β ≤ 2) (hc : c < a-1) (Z : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ Y, closeCut β Y X →
      c * sieveScale X < lossOver a X Z Y := by
  let ε := (a-1-c)/3
  have he : 0 < ε := by unfold ε;linarith
  have ht : ∀ᶠ X : ℕ in atTop, ∀ Y, closeCut β Y X →
      Real.log (stock a X Y) ≤ Real.log X + (ε-a)*sieveScale X + Real.log 2 :=
    stock_small hf hb ha he
  have hh : ∀ᶠ X : ℕ in atTop, (7+Real.log 2)/ε < sieveScale X :=
    sieveScale_top.eventually (eventually_gt_atTop _)
  apply ((stock_lower_all a Z he).and (ht.and (hh.and (primeSlice_log.and
    ((eventually_ge_atTop (Z^3)).and (eventually_ge_atTop 1)))))).mono
  rintro X ⟨hl,hu,hs,hp,hz,hx⟩ Y hy
  obtain ⟨hl',hu'⟩ := closeCut_bounds hz hy
  have h := (div_lt_iff₀ he).mp hs
  unfold ε at hl hu h
  linarith only [hl,hu Y hy,h,hp Z Y hu',stock_upper a hx hl']

theorem lossEnergy_all (hf : {n : ℕ | 1 ≤ n ∧ a n = prime n ^ 2}.Finite)
    {a β c : ℝ} (hb : 0 ≤ β) (ha : a+β ≤ 2) (h1 : 1 < a) (hc : c < (a-1)^2) (Z : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ Y, closeCut β Y X →
      c * sieveScale X < lossEnergy a X Z Y := by
  let d := ((a-1)^2-c)/(4*(a-1))
  have hd : 0 < d := by unfold d; positivity
  have h : a-1-d < a-1 := by linarith
  have ht : ∀ᶠ X : ℕ in atTop, 14*(a-1)^2 / ((a-1)^2-c) < sieveScale X :=
    sieveScale_top.eventually (eventually_gt_atTop _)
  apply ((lossOver_all hf hb ha h Z).and (ht.and
    (primeSlice_log.and (eventually_ge_atTop (Z^3))))).mono
  rintro X ⟨hl,hs,hp,hz⟩ Y hy
  have he : d * (4*(a-1)) = (a-1)^2-c := div_mul_cancel₀ _ (by positivity)
  have h2 := (div_lt_iff₀ (sub_pos.mpr hc)).mp hs
  linarith only [lossEnergy_bound a (a-1) X Z Y,
    mul_le_mul_of_nonneg_left (hp Z Y (closeCut_bounds hz hy).2) (sq_nonneg (a-1)),
    mul_lt_mul_of_pos_left (hl Y hy) (show 0 < 2*(a-1) by positivity),h2,
    congrArg (fun t : ℝ => t*sieveScale X) he]
theorem main_of_often_lossEnergy {a c : ℝ} (h1 : 1 < a) (ha : a ≤ 2)
    (hc : c < (a-1)^2) (Z : ℕ)
    (h : ∃ᶠ X : ℕ in atTop, lossEnergy a X Z X.sqrt ≤ c*sieveScale X) :
    {n : ℕ | 1 ≤ n ∧ OMA.S_oeis_a277312.a n = prime n ^ 2}.Infinite := by
  by_contra hf
  have hf' := lossEnergy_all (Set.not_infinite.mp hf)
    (show (0:ℝ) ≤ 0 from le_rfl) (by rwa [add_zero] : a+0 ≤ 2) h1 hc Z
  obtain ⟨X,hl,hx,hs⟩ := (h.and_eventually (hf'.and sqrt_closeCut)).exists
  exact (hx _ hs).not_ge hl

end OMA.A277312
open OMA.A277312 in
theorem OMA.solution : type_of% @OMA.S_oeis_a277312.main := by
  apply main_of_often_lossEnergy
