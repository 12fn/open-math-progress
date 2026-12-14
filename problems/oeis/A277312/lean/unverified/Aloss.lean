import Asmall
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

lemma primes_mass (c : ℝ) : ∃ S : Finset ℕ, (∀ l ∈ S, Nat.Prime l) ∧
    c < ∑ l ∈ S, 1/(l:ℝ) := by
  by_contra! h
  apply not_summable_one_div_on_primes
  apply summable_of_sum_le (c := c)
  · intro i
    simp only [Set.indicator_apply,Pi.zero_apply]
    split <;> positivity
  intro s
  simp only [Set.indicator_apply,Set.mem_ofPred_eq,← sum_filter]
  exact h _ fun _ hl => (mem_filter.mp hl).2

lemma loss_pos {S : Finset ℕ} (hS : ∀ l ∈ S, Nat.Prime l) (k : ℕ) :
    0 < loss S k := prod_pos fun l hl => pow_pos (hS l hl).pos _

lemma log_loss {k R : ℕ} {S : Finset ℕ} (hS : ∀ l ∈ S, Nat.Prime l)
    (hc : ∀ l ∈ S, R ≤ l * cnt l k) :
    (R:ℝ) * (∑ l ∈ S, 1/(l:ℝ)) - S.card ≤ 2 * Real.log (loss S k) := by
  have hn (l : ℕ) (hl : l ∈ S) : ((l ^ (cnt l k - 1) : ℕ) : ℝ) ≠ 0 := by
    have := (hS l hl).pos
    positivity
  rw [loss,Nat.cast_prod,Real.log_prod hn,mul_sum,mul_sum]
  have hid : (S.card:ℝ) = ∑ _l ∈ S, (1:ℝ) := by simp
  rw [hid,← sum_sub_distrib]
  refine sum_le_sum fun l hl => ?_
  have hp := hS l hl
  have hl0 : (0:ℝ) < l := by exact_mod_cast hp.pos
  have hr : (R:ℝ)/l ≤ cnt l k :=
    (div_le_iff₀ hl0).mpr (by rw [mul_comm]; exact_mod_cast hc l hl)
  have h2 := Real.log_le_log (by norm_num : (0:ℝ) < 2)
    (by exact_mod_cast hp.two_le : (2:ℝ) ≤ l)
  have hh : (cnt l k:ℝ) ≤ ((cnt l k - 1:ℕ):ℝ)+1 := by
    exact_mod_cast (show cnt l k ≤ cnt l k - 1 + 1 by omega)
  rw [Nat.cast_pow,Real.log_pow,mul_one_div]
  nlinarith [Real.log_two_gt_d9, Nat.cast_nonneg (α:=ℝ) (cnt l k - 1)]

lemma log_loss_large {k R a : ℕ} {S : Finset ℕ} (hS : ∀ l ∈ S, Nat.Prime l)
    (ht : 10*(a:ℝ)+2 < ∑ l ∈ S, 1/(l:ℝ)) (hr : S.card < R)
    (hc : ∀ l ∈ S, R ≤ l * cnt l k) :
    ((2:ℝ)^(5*R))^a < loss S k := by
  have hl := log_loss hS hc
  have hr' : (S.card:ℝ) < R := by exact_mod_cast hr
  have hr0 : (0:ℝ) < R := (Nat.cast_nonneg _).trans_lt hr'
  have hp := loss_pos hS k
  apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_pow,Real.log_pow]
  push_cast
  have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  nlinarith only [hl,hr',hr0,mul_lt_mul_of_pos_left ht hr0,
    mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ a * (R:ℝ) by positivity)]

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

theorem tiny_window_typical (a B N : ℕ) :
    Typical fun R p => p > N ∧ p.Prime ∧ levelR R < p ∧ 2*p ≤ sizeR R ∧ ∀ k < p^2, k - carmichael k = p →
      p < k ∧ ((k:ℝ)-p) * Real.log p ^ a < p ∧
      (∀ l ≤ B, Nat.Prime l → l ∣ k-p ∧ ¬ l ∣ k) := by
  obtain ⟨S,hS,hmass⟩ := primes_mass (10*((a+1:ℕ):ℝ)+2)
  let T := S ∪ Nat.primesLE B
  have hT : ∀ l ∈ T, Nat.Prime l := by
    intro l hl
    rcases mem_union.mp hl with h|h
    · exact hS l h
    · exact (Nat.mem_primesLE.mp h).2
  obtain ⟨s,hs,htyp⟩ := many_residues_typical T hT
  refine ⟨s,hs,?_⟩
  filter_upwards [eventually_gt_atTop S.card,
    level_tendsto.eventually (eventually_ge_atTop (B+N+16)),
    htyp] with R hr hb hh p hp' hnot
  obtain ⟨hp,hpr,ht,h2p,h⟩ := hh p hp' hnot
  refine ⟨by omega,hpr,hp,h2p,?_⟩
  intro k hk he
  have hc := h k hk he
  obtain ⟨hpk,ho,hs,hn⟩ := witness_shape hpr (by omega) hk he
  have hkl := two_lam_lt (by omega) ho hs hn
  have hdiff : k-p = carmichael k := by omega
  have hdiff' : (k:ℝ)-p = carmichael k := by
    rw [← Nat.cast_sub hpk.le, hdiff]
  refine ⟨hpk,?_,?_⟩
  · have h2 : 2 ≤ Real.log p := by
      have hx := Real.log_le_log (by norm_num : (0:ℝ) < 2^4)
        (by exact_mod_cast (show 2^4 ≤ p by omega) : (2:ℝ)^4 ≤ p)
      rw [Real.log_pow] at hx; norm_num at hx
      linarith [Real.log_two_gt_d9]
    have hl := log_loss_large hS hmass hr (k := k) fun l hl => hc l (mem_union_left _ hl)
    have hk2 : (k:ℝ) < 2*p := by exact_mod_cast (show k < 2*p by omega)
    have hlep : (loss S k:ℝ)*carmichael k ≤ k := by exact_mod_cast loss_le hs ho hS
    have hd : 2 * Real.log p ^ a < (loss S k:ℝ) := calc
      _ ≤ Real.log p * Real.log p ^ a :=
        mul_le_mul_of_nonneg_right h2 (pow_nonneg (by linarith) _)
      _ = Real.log p ^ (a+1) := (pow_succ' ..).symm
      _ ≤ ((2:ℝ)^(5*R))^(a+1) := pow_le_pow_left₀ (by linarith) ht _
      _ < _ := hl
    rw [hdiff']
    linarith only [mul_le_mul_of_nonneg_right hd.le (Nat.cast_nonneg (α:=ℝ) (carmichael k)),hlep,hk2]
  · intro l hl hprl
    have h1 := hc l (mem_union_right _ (Nat.mem_primesLE.mpr ⟨hl,hprl⟩))
    have hcnt : 0 < cnt l k := by
      by_contra! hz
      rw [show cnt l k = 0 by omega,mul_zero] at h1
      omega
    have hd := divides_lam ho hprl hcnt
    refine ⟨hdiff.symm ▸ hd,fun hd' => ?_⟩
    have heq := (Nat.prime_dvd_prime_iff_eq hprl hpr).mp (show l ∣ p from he ▸ Nat.dvd_sub hd' hd)
    omega

theorem tiny_window (a B N : ℕ) :
    ∃ p > N, p.Prime ∧ ∀ k < p^2, k - carmichael k = p →
      p < k ∧ ((k:ℝ)-p) * Real.log p ^ a < p ∧
      (∀ l ≤ B, Nat.Prime l → l ∣ k-p ∧ ¬ l ∣ k) := by
  obtain ⟨_,p,_,_,hp,pr,_,_,h⟩ := ((tiny_window_typical a B N).choose small_negligible).exists
  exact ⟨p,hp,pr,h⟩
