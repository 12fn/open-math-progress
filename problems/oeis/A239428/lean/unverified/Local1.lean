import LocalCore
namespace A239428.Sift
open OMA.S_oeis_a239428 A239428.Sharp A239428.Gaps
open Nat hiding log
open Finset
open Real (log)

noncomputable def euler (p : ℕ) : ℝ := (1-(p:ℝ)⁻¹)^2

theorem euler_pos {p : ℕ} (hp : p.Prime) : 0 < euler p := by
  have h : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  exact pow_pos (sub_pos.mpr (inv_lt_one_of_one_lt₀ h)) _

theorem product_bound (Y : ℕ) (_hy : 1 ≤ Y) :
    log Y ^ 2 * ∏ p ∈ Y.primesLE, euler p ≤ 1 := by
  let A := Y.factorial
  have ha : 0 < A := factorial_pos _
  have h : log Y * A.totient ≤ A := calc
    _ ≤ (harmonic Y : ℝ) * A.totient := by
      have := log_le_harmonic_floor (Y:ℝ) (by positivity)
      rw [Nat.floor_natCast] at this
      exact mul_le_mul_of_nonneg_right this (by positivity)
    _ = ∑ i ∈ Icc 1 Y, (i:ℝ)⁻¹ * A.totient := by
      simp [harmonic_eq_sum_Icc,sum_mul]
    _ ≤ ∑ i ∈ Icc 1 Y, (↑(totient (A/i)) : ℝ) := by
      apply sum_le_sum
      intro i hi
      obtain ⟨hl,hu⟩ := mem_Icc.mp hi
      have hd : i ∣ A := dvd_factorial hl hu
      have hh := tot_mul_le i (A/i)
      rw [Nat.mul_div_cancel' hd] at hh
      rw [inv_mul_le_iff₀ (by positivity)]
      exact_mod_cast hh
    _ ≤ ∑ i ∈ A.divisors, (↑(totient (A/i)) : ℝ) := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro i hi
        obtain ⟨hl,hu⟩ := mem_Icc.mp hi
        exact Nat.mem_divisors.mpr ⟨dvd_factorial hl hu,ha.ne'⟩
      · intros; positivity
    _ = A := by rw [← Nat.cast_sum, Nat.sum_div_divisors, sum_totient]
  have he : A.primeFactors = Y.primesLE := by
    ext p
    rw [mem_primeFactors,mem_primesLE]
    exact ⟨fun h => ⟨(h.1.dvd_factorial).mp h.2.1,h.1⟩,
      fun h => ⟨h.2,h.2.dvd_factorial.mpr h.1,ha.ne'⟩⟩
  have hp := Nat.totient_eq_mul_prod_factors A
  rw [he] at hp
  have hp' : (A.totient : ℝ) = A * ∏ p ∈ Y.primesLE, (1-(p:ℝ)⁻¹) := by
    simpa only [Rat.cast_natCast, Rat.cast_prod, Rat.cast_mul, Rat.cast_sub, Rat.cast_one, Rat.cast_inv] using congrArg (fun z : ℚ => (z:ℝ)) hp
  have hl := Real.log_natCast_nonneg Y
  have ht := pow_le_pow_left₀ (by positivity) h 2
  rw [hp',mul_pow,mul_pow] at ht
  unfold euler
  rw [Finset.prod_pow]
  apply le_of_mul_le_mul_left _ (show 0 < (A:ℝ)^2 by positivity)
  linarith only [ht]

theorem prime_log_bound (Y : ℕ) (hy : 1 ≤ Y) :
    (∑ p ∈ Y.primesLE, log p / p) ≤ 2*log Y := by
  apply le_of_mul_le_mul_left _ (show 0 < (Y:ℝ) by positivity)
  calc
    _ ≤ 2 * (∑ p ∈ Y.primesLE, (↑(Y/p) : ℝ) * log p) := by
      rw [mul_sum,mul_sum]
      apply sum_le_sum
      intro p hp
      obtain ⟨hl,hp⟩ := mem_primesLE.mp hp
      have hh := Nat.lt_mul_div_succ Y hp.pos
      have ht : 1 ≤ Y/p := Nat.div_pos hl hp.pos
      have hn : (Y:ℝ) ≤ 2 * ↑(Y/p) * p := by
        exact_mod_cast (show Y ≤ 2*(Y/p)*p by nlinarith [Nat.mul_le_mul_right p ht])
      have ha : (0:ℝ) < p := by exact_mod_cast hp.pos
      rw [← mul_div_assoc, div_le_iff₀ ha]
      nlinarith only [mul_le_mul_of_nonneg_right hn (Real.log_natCast_nonneg p)]
    _ ≤ 2 * L Y := by
      rw [L_expand le_rfl]
      gcongr
      apply le_trans (b := ∑ p ∈ Y.primesLE, (↑(Y/p) : ℝ) * ArithmeticFunction.vonMangoldt p)
      · apply sum_le_sum
        intro p hp
        rw [ArithmeticFunction.vonMangoldt_apply_prime (mem_primesLE.mp hp).2]
      · apply sum_le_sum_of_subset_of_nonneg
        · intro p hp
          exact mem_Ioc.mpr ⟨(mem_primesLE.mp hp).2.pos,(mem_primesLE.mp hp).1⟩
        · intro i _ _
          exact mul_nonneg (by positivity) ArithmeticFunction.vonMangoldt_nonneg
    _ ≤ _ := by
      have h : L Y ≤ ∑ _i ∈ range Y, log Y := by
        apply sum_le_sum
        intro i hi
        exact Real.log_le_log (by positivity) (by exact_mod_cast mem_range.mp hi)
      rw [sum_const,card_range,nsmul_eq_mul] at h
      linarith

noncomputable def v (T : Finset ℕ) (p : ℕ) : ℝ :=
  if p ∈ T then 1 else 2/((p:ℝ)-2)

def primes (K Y : ℕ) := Y.primesLE \ K.primesLE
theorem prime_info {K Y p : ℕ} :
    p ∈ primes K Y ↔ p.Prime ∧ K < p ∧ p ≤ Y := by
  simp only [primes, mem_sdiff, mem_primesLE]
  grind

theorem v_bounds (T : Finset ℕ) {p : ℕ} (hp : 5 ≤ p) :
    0 < v T p ∧ v T p ≤ 1 := by
  have h : (5:ℝ) ≤ p := by exact_mod_cast hp
  unfold v
  split
  · norm_num
  · exact ⟨div_pos (by norm_num) (by linarith),
      (div_le_one (by linarith : (0:ℝ) < p-2)).mpr (by linarith)⟩

theorem euler_local (T : Finset ℕ) {p : ℕ} (hp : 9 ≤ p) :
    (if p ∈ T then (3/2:ℝ) else 1) ≤ (1+v T p)*euler p := by
  have h : (9:ℝ) ≤ p := by exact_mod_cast hp
  have h' : (0:ℝ) < p-2 := by linarith
  unfold v euler
  split
  · field_simp
    nlinarith
  · field_simp
    nlinarith

theorem euler_full (K Y : ℕ) (T : Finset ℕ) (hk : 8 ≤ K) (hy : K ≤ Y)
    (ht : T ⊆ primes K Y) :
    (3/2:ℝ)^T.card * (∏ p ∈ K.primesLE, euler p) * log Y ^ 2 ≤
      ∏ p ∈ primes K Y, (1+v T p) := by
  have he : (3/2:ℝ)^T.card ≤
      (∏ p ∈ primes K Y, (1+v T p)) * ∏ p ∈ primes K Y, euler p := by
    rw [← prod_mul_distrib]
    calc
      _ = ∏ p ∈ primes K Y, (if p ∈ T then (3/2:ℝ) else 1) := by
        rw [← prod_filter,filter_mem_eq_inter,inter_eq_right.mpr ht,prod_const]
      _ ≤ _ := by
        apply prod_le_prod
        · intro p _
          split <;> norm_num
        · intro p hp
          exact euler_local T (by have := (prime_info.mp hp).2.1; omega)
  have hs : K.primesLE ⊆ Y.primesLE := fun p hp =>
    mem_primesLE.mpr ⟨(mem_primesLE.mp hp).1.trans hy,(mem_primesLE.mp hp).2⟩
  have h₁ : 0 ≤ ∏ p ∈ K.primesLE, euler p :=
    prod_nonneg fun p hp => (euler_pos (mem_primesLE.mp hp).2).le
  have h₂ : 0 ≤ ∏ p ∈ primes K Y, (1+v T p) := by
    apply prod_nonneg
    intro p hp
    have := (v_bounds T (by have := (prime_info.mp hp).2.1; omega : 5 ≤ p)).1
    linarith
  have h₃ := product_bound Y (by omega)
  rw [← prod_sdiff hs] at h₃
  unfold primes at he h₂ ⊢
  linarith only [mul_le_mul_of_nonneg_right he (mul_nonneg h₁ (sq_nonneg (log Y))),
    mul_le_mul_of_nonneg_left h₃ h₂]

def modulus (P : Finset ℕ) := ∏ p ∈ P, p
noncomputable def mass (T P : Finset ℕ) := ∏ p ∈ P, v T p
def small (P : Finset ℕ) (Y : ℕ) := P.powerset.filter fun D => modulus D ≤ Y^10
noncomputable def total (T P : Finset ℕ) (Y : ℕ) := ∑ D ∈ small P Y, mass T D

theorem weighted_sum (T P : Finset ℕ) (hp : ∀ p ∈ P, 5 ≤ p) :
    (∑ D ∈ P.powerset, mass T D * log (modulus D)) =
      (∏ p ∈ P, (1+v T p)) * ∑ p ∈ P, (v T p / (1+v T p)) * log p := by
  induction P using Finset.induction with
  | empty => simp [modulus,mass]
  | @insert a P ha ih =>
    have hv := (v_bounds T (hp a (mem_insert_self ..))).1
    have hm := ih fun p h => hp _ (mem_insert_of_mem h)
    have ht : (∑ D ∈ P.powerset, mass T (insert a D) * log (modulus (insert a D))) =
        v T a * (∑ D ∈ P.powerset, mass T D * log (modulus D)) +
        (v T a * log a) * (∑ D ∈ P.powerset, mass T D) := by
      rw [mul_sum,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro D hD
      have hh : a ∉ D := fun h => ha (mem_powerset.mp hD h)
      have h₁ : 0 < modulus D := prod_pos fun p h =>
        lt_of_lt_of_le (by decide) (hp p (mem_insert_of_mem (mem_powerset.mp hD h)))
      have h₂ := hp a (mem_insert_self ..)
      unfold mass modulus
      unfold modulus at h₁
      rw [prod_insert hh,prod_insert hh,Nat.cast_mul,
        Real.log_mul (by positivity) (by positivity)]
      ring
    rw [sum_powerset_insert ha, ht, hm, prod_insert ha, sum_insert ha]
    have hs : (∑ D ∈ P.powerset, mass T D) = ∏ p ∈ P, (1+v T p) :=
      (prod_one_add _).symm
    rw [hs]
    field_simp
    ring

theorem log_cost {K Y : ℕ} {T : Finset ℕ} (hk : 8 ≤ K) (hy : K ≤ Y)
    (ht : T ⊆ primes K Y) (hm : modulus T ≤ Y) :
    (∑ p ∈ primes K Y, (v T p / (1+v T p)) * log p) ≤ 5*log Y := by
  have hl : 0 < modulus T := prod_pos fun p h => (prime_info.mp (ht h)).1.pos
  have hl' : ∑ p ∈ T, log p ≤ log Y := by
    have h := Real.log_le_log (show 0 < (modulus T:ℝ) by positivity)
      (show (modulus T:ℝ) ≤ Y by exact_mod_cast hm)
    unfold modulus at h
    rw [Nat.cast_prod, Real.log_prod (by
      intro p hp
      have := (prime_info.mp (ht hp)).1.pos
      positivity)] at h
    exact h
  calc
    _ ≤ ∑ p ∈ primes K Y, (2*(log p/p) + (if p ∈ T then log p else 0)) := by
      apply sum_le_sum
      intro p h
      have hn := (prime_info.mp h).2.1
      have hp : (8:ℝ) < p := by exact_mod_cast lt_of_le_of_lt hk hn
      have hh := Real.log_natCast_nonneg p
      have h' : (0:ℝ) < p-2 := by linarith
      unfold v
      split
      · have : 0 ≤ log p / p := by positivity
        linarith
      · apply le_of_eq
        field_simp
        ring
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr ht]
      have hs : ∑ p ∈ primes K Y, log p/p ≤ 2*log Y :=
        le_trans (sum_le_sum_of_subset_of_nonneg (sdiff_subset (s := Y.primesLE) (t := K.primesLE))
          (fun p _ _ => div_nonneg (Real.log_natCast_nonneg _) (by positivity)))
          (prime_log_bound Y (by omega))
      linarith

theorem retained {K Y : ℕ} {T : Finset ℕ} (hk : 8 ≤ K) (hy : K ≤ Y)
    (ht : T ⊆ primes K Y) (hm : modulus T ≤ Y) :
    (3/2:ℝ)^T.card * (∏ p ∈ K.primesLE, euler p) * log Y ^ 2 ≤
       2 * total T (primes K Y) Y := by
  let P := primes K Y
  let F := ∏ p ∈ P, (1+v T p)
  have hp : ∀ p ∈ P, 5 ≤ p := by
    intro p h
    have := (prime_info.mp h).2.1
    omega
  have hF : 0 ≤ F := by
    apply prod_nonneg
    intro p h
    have := (v_bounds T (hp p h)).1
    linarith
  have hl : 0 < log Y := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
  have hv : 10 * log Y * F ≤
      (∑ D ∈ P.powerset, mass T D * log (modulus D)) +
        10 * log Y * total T P Y := by
    have hh : F = ∑ D ∈ P.powerset, mass T D := prod_one_add _
    rw [hh,total,small,sum_filter,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro D hd
    have hn : 0 ≤ mass T D := prod_nonneg fun p h =>
      (v_bounds T (hp p (mem_powerset.mp hd h))).1.le
    split
    · exact le_add_of_nonneg_left (mul_nonneg hn (Real.log_natCast_nonneg _))
    · rename_i h
      have hY : 0 < Y := by omega
      have hb := Real.log_le_log (show 0 < (↑(Y^10 : ℕ):ℝ) by positivity)
        (show (↑(Y^10 : ℕ):ℝ) ≤ modulus D by exact_mod_cast (le_of_not_ge h))
      rw [Nat.cast_pow,Real.log_pow] at hb
      norm_num at hb
      linarith only [mul_le_mul_of_nonneg_left hb hn]
  rw [weighted_sum T P hp] at hv
  have hh := mul_le_mul_of_nonneg_left (log_cost hk hy ht hm) hF
  refine (euler_full K Y T hk hy ht).trans ?_
  apply le_of_mul_le_mul_left _ hl
  unfold F P at *
  linarith only [hv,hh]
end A239428.Sift
