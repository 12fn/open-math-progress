import Aloss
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

lemma negligible_of_bound (s : ℕ → Finset ℕ) (D : ℝ) (hd : 0 < D)
    (hs : ∀ᶠ R : ℕ in atTop,
      (threshold R:ℝ) * (s R).card ≤
        D * sizeR R * (1 + Real.log (sizeR R))^2) : Negligible s := by
  intro C hc
  filter_upwards [hs,log_size_upper,log_size_top.eventually (eventually_ge_atTop (4*C*D)),
    log_size_top.eventually (eventually_ge_atTop 1)] with R h hu ht h1
  let L := Real.log (sizeR R)
  have h0 : 0 < L := lt_of_lt_of_le zero_lt_one h1
  have hpow : L^4 ≤ threshold R := by
    refine (pow_le_pow_left₀ h0.le hu _).trans ?_
    unfold threshold
    rw [← pow_mul,show 5*R*4 = 20*R by omega,Nat.cast_pow,Nat.cast_ofNat]
  have hbound : L^4 * ((s R).card:ℝ) ≤ D * sizeR R * (2*L)^2 := by
    refine (mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)).trans (h.trans ?_)
    have hl : 1+Real.log (sizeR R) ≤ 2*L := by unfold L; linarith
    have hl' : 0 ≤ 1+Real.log (sizeR R) := by linarith
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl' hl _) (by positivity)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < L^3)
  change 4*C*D ≤ L at ht
  change L^3*(C*L*((s R).card:ℝ)) ≤ _
  nlinarith only [mul_le_mul_of_nonneg_left hbound hc.le,
    mul_le_mul_of_nonneg_right ht (show 0 ≤ (sizeR R:ℝ)*L^2 by positivity)]

lemma overlap_neg : Negligible (fun R => overlap (sizeR R) (threshold R)) := by
  apply negligible_of_bound _ 1 (by norm_num)
  exact Eventually.of_forall fun R => by
    rw [one_mul,mul_comm]
    exact (le_div_iff₀ (by unfold threshold; positivity)).mp
      (overlap_count (by unfold threshold; positivity) _)

lemma crowded_neg : Negligible (fun R => crowded (sizeR R) R) := by
  apply negligible_of_bound _ (Real.exp 4 ^ 2) (by positivity)
  filter_upwards [size_tendsto.eventually (eventually_ge_atTop 2)] with R hx
  have ht : (threshold R:ℝ) ≤ (2:ℝ)^(40*R) := by
    unfold threshold
    exact_mod_cast Nat.pow_le_pow_right (show 0 < 2 by decide) (show 20*R ≤ 40*R by omega)
  exact (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _)).trans
    ((crowded_count hx R).trans (le_of_eq (by ring)))

lemma Negligible.image {s : ℕ → Finset ℕ} (hs : Negligible s) (f : ℕ → ℕ) :
    Negligible (fun R => (s R).image f) := by
  intro C hc
  filter_upwards [hs C hc, log_size_top.eventually (eventually_ge_atTop 0)] with R h hl
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr card_image_le)
    (mul_nonneg hc.le hl)).trans h
