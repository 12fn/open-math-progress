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
noncomputable def mass (T : ℕ → ℝ) (P : Finset ℕ) := ∏ p ∈ P, T p
def small (P : Finset ℕ) (Y : ℕ) := P.powerset.filter fun D => modulus D ≤ Y^10
noncomputable def total (T : ℕ → ℝ) (P : Finset ℕ) (Y : ℕ) := ∑ D ∈ small P Y, mass T D

theorem weighted_sum (T : ℕ → ℝ) (P : Finset ℕ) (hp : ∀ p ∈ P, 0 < T p ∧ 5 ≤ p) :
    (∑ D ∈ P.powerset, mass T D * log (modulus D)) =
      (∏ p ∈ P, (1+T p)) * ∑ p ∈ P, (T p / (1+T p)) * log p := by
  induction P using Finset.induction with
  | empty => simp [modulus,mass]
  | @insert a P ha ih =>
    have hv := (hp a (mem_insert_self ..)).1
    have hm := ih fun p h => hp _ (mem_insert_of_mem h)
    have ht : (∑ D ∈ P.powerset, mass T (insert a D) * log (modulus (insert a D))) =
        T a * (∑ D ∈ P.powerset, mass T D * log (modulus D)) +
        (T a * log a) * (∑ D ∈ P.powerset, mass T D) := by
      rw [mul_sum,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro D hD
      have hh : a ∉ D := fun h => ha (mem_powerset.mp hD h)
      have h₁ : 0 < modulus D := prod_pos fun p h =>
        lt_of_lt_of_le (by decide) (hp p (mem_insert_of_mem (mem_powerset.mp hD h))).2
      have h₂ := (hp a (mem_insert_self ..)).2
      unfold mass modulus
      unfold modulus at h₁
      rw [prod_insert hh,prod_insert hh,Nat.cast_mul,
        Real.log_mul (by positivity) (by positivity)]
      ring
    rw [sum_powerset_insert ha, ht, hm, prod_insert ha, sum_insert ha]
    have hs : (∑ D ∈ P.powerset, mass T D) = ∏ p ∈ P, (1+T p) :=
      (prod_one_add _).symm
    rw [hs]
    field_simp
    ring

theorem log_cost {K Y : ℕ} {T : Finset ℕ} (hk : 8 ≤ K) (_hy : K ≤ Y)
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
       2 * total (v T) (primes K Y) Y := by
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
      (∑ D ∈ P.powerset, mass (v T) D * log (modulus D)) +
        10 * log Y * total (v T) P Y := by
    have hh : F = ∑ D ∈ P.powerset, mass (v T) D := prod_one_add _
    rw [hh,total,small,sum_filter,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro D hd
    have hn : 0 ≤ mass (v T) D := prod_nonneg fun p h =>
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
  rw [weighted_sum (v T) P (fun p h => ⟨(v_bounds T (hp p h)).1,hp p h⟩)] at hv
  have hh := mul_le_mul_of_nonneg_left (log_cost hk hy ht hm) hF
  refine (euler_full K Y T hk hy ht).trans ?_
  apply le_of_mul_le_mul_left _ hl
  unfold F P at *
  linarith only [hv,hh]
end A239428.Sift

namespace A239428.Sift
open Nat Finset

theorem modulus_pos {U : Finset ℕ} (h : ∀ p ∈ U, p.Prime) :
    0 < modulus U := prod_pos fun p hp => (h p hp).pos

noncomputable def tensor (w : ℕ → ℕ → ℝ) (D : Finset ℕ) (x : ℕ) :=
  ∏ p ∈ D, w p (x%p)

theorem tensor_mod (w : ℕ → ℕ → ℝ) {D U : Finset ℕ} (hs : D ⊆ U) (x : ℕ) :
    tensor w D (x % modulus U) = tensor w D x := by
  apply prod_congr rfl
  intro p hp
  rw [Nat.mod_mod_of_dvd _ (show p ∣ modulus U from dvd_prod_of_mem (fun i => i) (hs hp))]

theorem tensor_total (w : ℕ → ℕ → ℝ) {D : Finset ℕ} (hd : ∀ p ∈ D, p.Prime) :
    ∑ x ∈ range (modulus D), tensor w D x = ∏ p ∈ D, ∑ i ∈ range p, w p i := by
  induction D using Finset.induction with
  | empty => simp [modulus,tensor]
  | @insert p D hp ih =>
    have hh : ∀ q ∈ D, q.Prime := fun q h => hd q (mem_insert_of_mem h)
    have h₁ := hd p (mem_insert_self ..)
    have h₂ := modulus_pos hh
    have hc : p.Coprime (modulus D) := by
      apply coprime_prod_right_iff.mpr
      intro q hq
      exact (coprime_primes h₁ (hh q hq)).mpr (by rintro rfl; contradiction)
    rw [show modulus (insert p D) = p*modulus D from prod_insert hp, prod_insert hp,← ih hh]
    let d := modulus D
    have he : (∑ z ∈ range p ×ˢ range d, w p z.1 * tensor w D z.2) =
        (∑ i ∈ range p, w p i) * ∑ x ∈ range d, tensor w D x := by
      rw [sum_product]
      simp only [← mul_sum, ← sum_mul]
    rw [← he]
    apply sum_bij (fun x _ => (x%p,x%d))
    · exact fun x _ => mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ h₁.pos),
        mem_range.mpr (Nat.mod_lt _ h₂)⟩
    · intro x hx y hy he
      have hh' : x ≡ y [MOD p*d] := (modEq_and_modEq_iff_modEq_mul hc).mp
        ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩
      exact hh'.eq_of_lt_of_lt (mem_range.mp hx) (mem_range.mp hy)
    · rintro ⟨a,b⟩ hab
      obtain ⟨ha,hb⟩ := mem_product.mp hab
      let z := Nat.chineseRemainder hc a b
      have ha' : z.val%p=a%p := z.property.1
      have hb' : z.val%d=b%d := z.property.2
      refine ⟨z.val%(p*d),mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos h₁.pos h₂)),?_⟩
      simp only [mod_mod_of_dvd _ (dvd_mul_right p d),mod_mod_of_dvd _ (dvd_mul_left d p),
        ha',hb',Nat.mod_eq_of_lt (mem_range.mp ha),Nat.mod_eq_of_lt (mem_range.mp hb)]
    · intro x _
      change tensor w (insert p D) x = w p (x%p) * tensor w D (x%modulus D)
      rw [tensor_mod w (Subset.refl D),tensor,prod_insert hp]
      rfl

theorem partial_period {d : ℕ} (hd : 0 < d) (f : ℕ → ℝ) (a : ℝ) (ha : 0 ≤ a)
    (hz : ∑ i ∈ range d, f i ≤ d*a) (hs : ∀ i, f (d+i) = f i) (hf : ∀ i, f i ≤ 1) :
    ∀ n : ℕ, ∑ i ∈ range n, f i ≤ n*a+d := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases lt_or_ge n d with hn | hn
    · have h := sum_le_card_nsmul (range n) f 1 (fun i _ => hf i)
      rw [card_range,nsmul_eq_mul,mul_one] at h
      exact h.trans ((show (n:ℝ) ≤ d by exact_mod_cast hn.le).trans
        (le_add_of_nonneg_left (by positivity)))
    · rw [← Nat.add_sub_of_le hn,sum_range_add]
      simp only [hs,Nat.cast_add]
      linarith only [hz,ih (n-d) (by omega)]

structure Tests (T : ℕ → ℝ) (P : Finset ℕ) (w : ℕ → ℕ → ℝ) : Prop where
  prime : ∀ p ∈ P, p.Prime
  pos : ∀ p ∈ P, 0 < T p
  bound : ∀ p ∈ P, ∀ i < p, |w p i| ≤ 1
  zero : ∀ p ∈ P, ∑ i ∈ range p, w p i = 0
  diag : ∀ p ∈ P, ∑ i ∈ range p, w p i ^ 2 ≤ p * T p

variable {T : ℕ → ℝ} {P : Finset ℕ} {w : ℕ → ℕ → ℝ}

theorem diag_mean (h : Tests T P w) {D : Finset ℕ} (hd : D ⊆ P) :
    ∑ x ∈ range (modulus D), tensor w D x * tensor w D x ≤ modulus D * mass T D := by
  have he : ∀ x, tensor w D x * tensor w D x = tensor (fun p i => w p i ^ 2) D x := by
    intro x
    simp only [tensor,sq,prod_mul_distrib]
  simp_rw [he]
  rw [tensor_total _ (fun p hp => h.prime p (hd hp)),mass,modulus,Nat.cast_prod,← prod_mul_distrib]
  exact prod_le_prod (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _))
    (fun p hp => h.diag p (hd hp))

theorem restrict_eq (w : ℕ → ℕ → ℝ) {D U : Finset ℕ} (hd : D ⊆ U) (x : ℕ) :
    (∏ p ∈ U, if p ∈ D then w p (x%p) else 1) = tensor w D x := by
  rw [← prod_filter,filter_mem_eq_inter,inter_eq_right.mpr hd]
  rfl

theorem off_mean (h : Tests T P w) {D E : Finset ℕ} (hd : D ⊆ P) (he : E ⊆ P)
    (hne : D ≠ E) :
    ∑ x ∈ range (modulus (D ∪ E)), tensor w D x * tensor w E x = 0 := by
  let W := fun p i => (if p ∈ D then w p i else 1) * (if p ∈ E then w p i else 1)
  have hh : ∀ x, tensor w D x * tensor w E x = tensor W (D ∪ E) x := by
    intro x
    unfold tensor W
    rw [prod_mul_distrib, restrict_eq w subset_union_left,restrict_eq w subset_union_right]
    rfl
  simp_rw [hh]
  rw [tensor_total _ (fun p hp => h.prime p (union_subset hd he hp))]
  obtain ⟨p,hp⟩ : ∃ p, ¬(p ∈ D ↔ p ∈ E) := by
    by_contra! hn
    exact hne (Finset.ext hn)
  by_cases hp' : p ∈ D
  · have hn : p ∉ E := by tauto
    exact prod_eq_zero (mem_union_left _ hp') (by simpa [W,hp',hn] using h.zero p (hd hp'))
  · have hn : p ∈ E := by tauto
    exact prod_eq_zero (mem_union_right _ hn) (by simpa [W,hp',hn] using h.zero p (he hn))

theorem tensor_le (h : Tests T P w) {D : Finset ℕ} (hd : D ⊆ P) (x : ℕ) :
    |tensor w D x| ≤ 1 := by
  rw [tensor,Finset.abs_prod]
  exact prod_le_one (fun _ _ => abs_nonneg _) fun p hp =>
    h.bound p (hd hp) _ (Nat.mod_lt _ (h.prime p (hd hp)).pos)

theorem gram (h : Tests T P w) {D E : Finset ℕ} {Y : ℕ}
    (hd : D ∈ small P Y) (he : E ∈ small P Y) (X : ℕ) :
    (∑ x ∈ range X, tensor w D x * tensor w E x) ≤
      (if D = E then X * mass T D else 0) + (Y:ℝ)^20 := by
  have hd' := mem_powerset.mp (mem_filter.mp hd).1
  have he' := mem_powerset.mp (mem_filter.mp he).1
  let U := D ∪ E
  let d := modulus U
  let a := if D = E then mass T D else 0
  have hu : U ⊆ P := union_subset hd' he'
  have hpos := modulus_pos (U := U) (fun p hp => h.prime p (hu hp))
  have ha : 0 ≤ a := by
    unfold a
    split
    · exact prod_nonneg fun p hp => (h.pos p (hd' hp)).le
    · exact le_rfl
  have hm : (∑ x ∈ range d, tensor w D x * tensor w E x) ≤ d*a := by
    unfold a d U
    split
    · rename_i hh
      subst E
      rw [union_idempotent]
      exact diag_mean h hd'
    · rename_i hh
      rw [off_mean h hd' he' hh,mul_zero]
  have ht : ∀ x, tensor w D (d+x) * tensor w E (d+x) = tensor w D x * tensor w E x := by
    intro x
    have aux (A : Finset ℕ) (hA : A ⊆ U) : tensor w A (d+x) = tensor w A x := by
      rw [← tensor_mod w hA (d+x),show (d+x)%modulus U = x%modulus U from Nat.add_mod_left ..,
        tensor_mod w hA]
    rw [aux D subset_union_left,aux E subset_union_right]
  have hx : ∀ x, tensor w D x * tensor w E x ≤ 1 := by
    intro x
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_one₀ (tensor_le h hd' _) (abs_nonneg _) (tensor_le h he' _)
  have hb : d ≤ Y^20 := by
    have hh : d * modulus (D ∩ E) = modulus D * modulus E := prod_union_inter ..
    have hp := modulus_pos (U := D ∩ E) (fun p hp => h.prime p (hd' (mem_inter.mp hp).1))
    have hm := Nat.le_mul_of_pos_right d hp
    rw [hh] at hm
    rw [show 20 = 10+10 by rfl,pow_add]
    exact hm.trans (Nat.mul_le_mul (mem_filter.mp hd).2 (mem_filter.mp he).2)
  have hh := partial_period hpos _ a ha hm ht hx X
  rw [show (X:ℝ)*a=(if D = E then X * mass T D else 0) by unfold a; split <;> simp] at hh
  exact hh.trans (add_le_add le_rfl (by exact_mod_cast hb))

theorem small_size {Y : ℕ} (hp : ∀ p ∈ P, p.Prime) : (small P Y).card ≤ Y^10 := by
  rw [← show (Ioc 0 (Y^10)).card = Y^10 by simp]
  apply card_le_card_of_injOn modulus
  · intro D hd
    have hd' := mem_powerset.mp (mem_filter.mp hd).1
    exact mem_Ioc.mpr ⟨modulus_pos (fun p h => hp p (hd' h)),(mem_filter.mp hd).2⟩
  · intro D hd E he hh
    have h₁ := mem_powerset.mp (mem_filter.mp hd).1
    have h₂ := mem_powerset.mp (mem_filter.mp he).1
    have hh' := congrArg Nat.primeFactors hh
    unfold modulus at hh'
    rwa [primeFactors_prod (fun p h => hp p (h₁ h)),primeFactors_prod (fun p h => hp p (h₂ h))] at hh'

theorem second_moment (h : Tests T P w) (Y X : ℕ) :
    (∑ x ∈ range X, (∑ D ∈ small P Y, tensor w D x)^2) ≤
      X*total T P Y + (Y:ℝ)^40 := by
  let A := small P Y
  calc
    _ = ∑ D ∈ A, ∑ E ∈ A, ∑ x ∈ range X, tensor w D x * tensor w E x := by
      simp only [sq,sum_mul,mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro q _
      rw [sum_comm]
      simp only [mul_comm]
      rfl
    _ ≤ ∑ D ∈ A, ∑ E ∈ A, ((if D = E then X * mass T D else 0) + (Y:ℝ)^20) :=
      sum_le_sum fun _ hd => sum_le_sum fun _ he => gram h hd he X
    _ = X*total T P Y + (A.card:ℝ)^2 * (Y:ℝ)^20 := by
      trans ∑ D ∈ A, (X*mass T D + A.card*(Y:ℝ)^20)
      · apply sum_congr rfl
        intro D hd
        simp [sum_add_distrib,hd]
      · rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,total]
        unfold A
        ring
    _ ≤ _ := by
      have ht : (A.card:ℝ) ≤ (Y:ℝ)^10 := by exact_mod_cast small_size h.prime
      apply _root_.add_le_add le_rfl
      calc
        _ ≤ ((Y:ℝ)^10)^2 * (Y:ℝ)^20 := by gcongr
        _ = _ := by ring

theorem sieve_bound (h : Tests T P w) {Y X : ℕ} (hy : 1 ≤ Y) (hx : Y^40 ≤ X)
    {A : Finset ℕ} (ha : A ⊆ range X)
    (hs : ∀ x ∈ A, ∀ p ∈ P, w p (x%p) = T p) :
    (A.card:ℝ)*total T P Y ≤ 2*X := by
  let G := total T P Y
  have hg : 1 ≤ G := by
    have hh : ∅ ∈ small P Y := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by rw [modulus,prod_empty]; exact Nat.one_le_pow 10 Y (by omega)⟩
    have h' := single_le_sum (f := mass T) (s := small P Y)
      (fun D hd => prod_nonneg (fun p hp =>
        (h.pos p (mem_powerset.mp (mem_filter.mp hd).1 hp)).le)) hh
    simpa [G,total,mass] using h'
  have ht : (A.card:ℝ)*G^2 ≤ X*G + (Y:ℝ)^40 := calc
    _ = ∑ _x ∈ A, G^2 := by simp
    _ = ∑ x ∈ A, (∑ D ∈ small P Y, tensor w D x)^2 := by
      apply sum_congr rfl
      intro x hx
      have hm : ∀ D ∈ small P Y, tensor w D x = mass T D := by
        intro D hd
        exact prod_congr rfl fun p hp => hs x hx p (mem_powerset.mp (mem_filter.mp hd).1 hp)
      exact congrArg (fun x : ℝ => x^2) (sum_congr rfl hm).symm
    _ ≤ _ := (sum_le_sum_of_subset_of_nonneg ha (fun x _ _ => sq_nonneg _)).trans
      (second_moment h Y X)
  have he : (Y:ℝ)^40 ≤ X := by exact_mod_cast hx
  change A.card*G ≤ 2*(X:ℝ)
  apply le_of_mul_le_mul_left _ (by linarith : 0 < G)
  nlinarith [Nat.cast_nonneg (α := ℝ) X]
end A239428.Sift

namespace A239428.Sift
open Nat hiding log
open Finset Real

def support (A : Finset ℕ) (p : ℕ) := A.image (· % p)
noncomputable def cost (T : ℕ → ℝ) (A : Finset ℕ) (p : ℕ) : ℝ :=
  T p * (support A p).card / ((p:ℝ) - (support A p).card)
noncomputable def test (T : ℕ → ℝ) (A : Finset ℕ) (p i : ℕ) : ℝ :=
  if i ∈ support A p then T p else -cost T A p


theorem cost_aux {T : ℕ → ℝ} {A : Finset ℕ} {p : ℕ} (hv : 0 < T p)
    (hlt : (support A p).card < p)
    (hh : T p * (support A p).card ≤ (p:ℝ) - (support A p).card) :
    (support A p).card < p ∧ 0 ≤ cost T A p ∧ cost T A p ≤ 1 := by
  have he : 0 < (p:ℝ) - (support A p).card := sub_pos.mpr (by exact_mod_cast hlt)
  unfold cost
  exact ⟨hlt,by positivity, (div_le_one he).mpr hh⟩

theorem test_zero {T : ℕ → ℝ} {A : Finset ℕ} {p : ℕ} (hp : (support A p).card < p) :
    (∑ i ∈ range p, test T A p i) = 0 := by
  have hs : support A p ⊆ range p := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (Nat.mod_lt _ (by omega))
  have hh : ∀ i, test T A p i =
      (if i ∈ support A p then T p + cost T A p else 0) - cost T A p := by
    intro i
    unfold test
    split <;> ring
  simp_rw [hh]
  rw [sum_sub_distrib, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hs,
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,card_range]
  have hn : (0:ℝ) < p - ((support A p).card:ℝ) := sub_pos.mpr (by exact_mod_cast hp)
  unfold cost
  field_simp
  ring


theorem admissible_aux {T : ℕ → ℝ} {A P : Finset ℕ}
    (hp : ∀ p ∈ P, p.Prime) (hv : ∀ p ∈ P, 0 < T p ∧ T p ≤ 1)
    (ha : ∀ p ∈ P, (support A p).card < p ∧ 0 ≤ cost T A p ∧ cost T A p ≤ 1) :
    Tests T P (test T A) := by
  have hb (p) (h : p ∈ P) (i : ℕ) :
      -1 ≤ test T A p i ∧ test T A p i ≤ T p := by
    obtain ⟨_,hl,hu⟩ := ha p h
    have hv := (hv p h).1
    unfold test
    split <;> constructor <;> linarith
  have hz (p) (h : p ∈ P) := test_zero (T := T) (ha p h).1
  refine ⟨hp,fun p h => (hv p h).1,?_,hz,?_⟩
  · intro p h i _
    exact abs_le.mpr ⟨(hb p h i).1,(hb p h i).2.trans (hv p h).2⟩
  · intro p h
    calc
      _ ≤ ∑ i ∈ range p, ((T p-1)*test T A p i + T p) := by
        apply sum_le_sum
        intro i _
        obtain ⟨hl,hu⟩ := hb p h i
        nlinarith
      _ = _ := by rw [sum_add_distrib,← mul_sum,hz p h,sum_const,card_range,nsmul_eq_mul]; ring

theorem cost_bounds {T A : Finset ℕ} {p : ℕ} (hp : 5 ≤ p)
    (hh : if p ∈ T then 2*(support A p).card ≤ p else (support A p).card + 2 ≤ p) :
    (support A p).card < p ∧ 0 ≤ cost (v T) A p ∧ cost (v T) A p ≤ 1 := by
  have hlt : (support A p).card < p := by split at hh <;> omega
  have he : 0 < (p:ℝ) - (support A p).card := sub_pos.mpr (by exact_mod_cast hlt)
  have hv := (v_bounds T hp).1
  unfold cost
  refine ⟨hlt,by positivity, (div_le_one he).mpr ?_⟩
  unfold v
  split <;> rename_i h
  · rw [if_pos h] at hh
    have h' : (2:ℝ)*(support A p).card ≤ p := by exact_mod_cast hh
    linarith
  · rw [if_neg h] at hh
    have h' : ((support A p).card:ℝ)+2 ≤ p := by exact_mod_cast hh
    have hh₅ : (5:ℝ) ≤ p := by exact_mod_cast hp
    rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith : (0:ℝ) < p-2)]
    nlinarith [Nat.cast_nonneg (α := ℝ) p]

theorem admissible {T A : Finset ℕ} {K Y : ℕ} (hk : 8 ≤ K)
    (ha : ∀ p ∈ primes K Y,
      if p ∈ T then 2*(support A p).card ≤ p else (support A p).card + 2 ≤ p) :
    Tests (v T) (primes K Y) (test (v T) A) := by
  have hp : ∀ p ∈ primes K Y, 5 ≤ p := by
    intro p h
    have := (prime_info.mp h).2.1
    omega
  exact admissible_aux (fun _ h => (prime_info.mp h).1) (fun p h => v_bounds T (hp p h))
    (fun p h => cost_bounds (hp p h) (ha p h))

noncomputable def gain (K : ℕ) (T : Finset ℕ) :=
  (3/2:ℝ)^T.card * ∏ p ∈ K.primesLE, euler p

theorem bound {T A : Finset ℕ} {K Y X : ℕ} (hk : 8 ≤ K) (hy : K ≤ Y)
    (ht : T ⊆ primes K Y) (hm : modulus T ≤ Y) (hx : Y^40 ≤ X)
    (hs : A ⊆ range X)
    (ha : ∀ p ∈ primes K Y,
      if p ∈ T then 2*(support A p).card ≤ p else (support A p).card + 2 ≤ p) :
    A.card * (gain K T * log Y ^ 2) ≤ 4*X := by
  have hb := sieve_bound (admissible hk ha) (by omega : 1 ≤ Y) hx hs (by
    intro x h p _
    exact if_pos (mem_image.mpr ⟨x,h,rfl⟩))
  unfold gain
  linarith only [hb,mul_le_mul_of_nonneg_left (retained hk hy ht hm)
    (Nat.cast_nonneg (α := ℝ) A.card)]
end A239428.Sift

namespace A239428.Sift
open OMA.S_oeis_a239428 A239428.Edge A239428.Short A239428.Residues
open Nat hiding log
open Finset Filter
open Real (log)

theorem no_root {p x : ℕ} (hp : p.Prime) (h₁ : 2 < p) (h₂ : p < x)
    (hx : (2*x-1).Prime) : x%p ≠ (p+1)/2 := by
  intro he
  have ho := hp.eq_two_or_odd
  have ht := Nat.mod_add_div x p
  apply not_prime_of_dvd_of_lt _ hp.two_le (show p < 2*x-1 by omega) hx
  exact ⟨2*(x/p)+1,by rw [mul_add,mul_one,mul_left_comm]; omega⟩

theorem support_two {A : Finset ℕ} {p a b : ℕ}
    (ha : a < p) (hb : b < p) (hne : a ≠ b)
    (h : ∀ x ∈ A, x%p ≠ a ∧ x%p ≠ b) :
    (support A p).card + 2 ≤ p := by
  have he : a ∉ support A p ∧ b ∉ support A p := by
    constructor
    · intro hh
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hh
      exact (h x hx).1 rfl
    · intro hh
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hh
      exact (h x hx).2 rfl
  have hh : insert a (insert b (support A p)) ⊆ range p := by
    intro i hi
    simp only [mem_insert,support,mem_image] at hi
    rcases hi with rfl|rfl|⟨x,_,rfl⟩
    · exact mem_range.mpr ha
    · exact mem_range.mpr hb
    · exact mem_range.mpr (Nat.mod_lt _ (by omega))
  have ht := card_le_card hh
  rw [card_insert_of_notMem (by simp [hne,he.1]),card_insert_of_notMem he.2,card_range] at ht
  exact ht

def gateAt (j : ℕ) (b : Bool) (x : ℕ) : Prop :=
  if b then (2*(x+j)-1).Prime else (x+j).Prime

instance (j : ℕ) (b : Bool) (x : ℕ) : Decidable (gateAt j b x) := by
  unfold gateAt
  infer_instance

theorem two_roots {A : Finset ℕ} {j p : ℕ} {b : Bool}
    (hp : p.Prime) (hj : 0 < j) (hl : 2*j+5 < p)
    (ha : ∀ x ∈ A, p < x ∧ (2*x-1).Prime ∧ gateAt j b x) :
    (support A p).card + 2 ≤ p := by
  cases b
  · apply support_two (a := (p+1)/2) (b := p-j) (by omega) (by omega) (by omega)
    intro x hx
    obtain ⟨ht,h₁,h₂⟩ := ha x hx
    refine ⟨no_root hp (by omega) ht h₁,?_⟩
    intro he
    have hd : p ∣ x+j := by
      rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,he,Nat.mod_eq_of_lt (by omega : j < p),
        Nat.sub_add_cancel (by omega),Nat.mod_self]
    exact not_prime_of_dvd_of_lt hd hp.two_le (by omega) h₂
  · apply support_two (a := (p+1)/2) (b := (p+1)/2-j) (by omega) (by omega) (by omega)
    intro x hx
    obtain ⟨ht,h₁,h₂⟩ := ha x hx
    refine ⟨no_root hp (by omega) ht h₁,?_⟩
    intro he
    apply no_root hp (by omega) (by omega : p < x+j) h₂
    rw [Nat.add_mod,he,Nat.mod_eq_of_lt (by omega : j < p),Nat.sub_add_cancel (by omega),
      Nat.mod_eq_of_lt (by omega)]

def enters (N : ℕ) := (good N (2*N)).filter fun x => intervalCount (x-1)+1 = intervalCount x

theorem enter_bound (N : ℕ) :
    primeCounting (intervalCount (2*N)) ≤ primeCounting (intervalCount N) + (enters N).card := by
  rw [← primesLE_card_eq_primeCounting,← primesLE_card_eq_primeCounting]
  apply le_trans (b := ((intervalCount N).primesLE ∪ (enters N).image intervalCount).card)
  · apply card_le_card
    intro p hp
    obtain ⟨hle,hp⟩ := mem_primesLE.mp hp
    rcases le_or_gt p (intervalCount N) with h | h
    · exact mem_union_left _ (mem_primesLE.mpr ⟨h,hp⟩)
    obtain ⟨x,hx,h₁,h₂⟩ := first_in_level (by omega : N ≤ 2*N) h hle
    exact mem_union_right _ (mem_image.mpr ⟨x,mem_filter.mpr
      ⟨mem_filter.mpr ⟨hx,h₁.symm ▸ hp⟩,h₂.trans h₁.symm⟩,h₁⟩)
  · exact (card_union_le ..).trans (Nat.add_le_add_left card_image_le _)

theorem enter_many : ∀ᶠ N : ℕ in atTop, (N:ℝ)/2 ≤ (enters N).card * log N ^ 2 := by
  filter_upwards [level_difference (show 0 < 1 by decide)] with N hh
  simp only [one_mul,show 1+1=2 by rfl] at hh
  have ht : (primeCounting (intervalCount (2*N)) : ℝ) ≤ primeCounting (intervalCount N) +
      ((enters N).card : ℝ) := by exact_mod_cast enter_bound N
  linarith only [hh,mul_le_mul_of_nonneg_right ht (sq_nonneg (log N))]

theorem enter_info {N x : ℕ} (_hN : 1 ≤ N) (hx : x ∈ enters N) :
    N < x ∧ x ≤ 2*N ∧ (intervalCount x).Prime ∧ (2*x-1).Prime := by
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  obtain ⟨hx,hp⟩ := mem_filter.mp hx
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hx
  have h := step_eq (x-1) (by omega)
  rw [Nat.sub_add_cancel (by omega), show 2*(x-1)+1 = 2*x-1 by omega] at h
  refine ⟨hl,hu,hp,?_⟩
  split_ifs at h <;> omega
end A239428.Sift

namespace A239428.Sift
open OMA.S_oeis_a239428 A239428.Edge A239428.Short A239428.Residues
open Nat hiding log
open Finset Filter
open Real (log)

def Bad (q : ℕ) := ∃ r < q, ∃ M : ℕ, ∀ n : ℕ, n%q=r → a n ≤ M

def rich (N L q : ℕ) :=
  (range q).filter fun r => L ≤ (bucket (good N (3*N)) q r).card

theorem thin_cost {q N L : ℕ} (hq : 0 < q) :
    ((good N (3*N)).filter (fun x => x%q ∉ rich N L q)).card ≤ q*L := by
  let R := range q \ rich N L q
  have he : ((good N (3*N)).filter (fun x => x%q ∉ rich N L q)).card =
      ∑ r ∈ R, (bucket (good N (3*N)) q r).card := by
    unfold bucket
    rw [sum_card_fiberwise_eq_card_filter]
    congr 1
    exact filter_congr (fun x _ => by simp [R,Nat.mod_lt x hq])
  rw [he]
  have hl : ∀ r ∈ R, (bucket (good N (3*N)) q r).card ≤ L := by
    intro r hr
    obtain ⟨hr,h'⟩ := mem_sdiff.mp hr
    exact (lt_of_not_ge (fun h => h' (mem_filter.mpr ⟨hr,h⟩))).le
  have hh := sum_le_card_nsmul R (fun r => (bucket (good N (3*N)) q r).card) L hl
  rw [smul_eq_mul] at hh
  exact hh.trans (Nat.mul_le_mul_right _ ((card_le_card sdiff_subset).trans_eq (card_range q)))

theorem half_rich {r q M N L : ℕ} (hr : r < q) (hm : ∀ n : ℕ, n%q=r → a n ≤ M)
    (hs : 12*N*M < L^2) : 2*(rich N L q).card ≤ q := by
  let R := rich N L q
  have h₁ : R ⊆ range q := filter_subset .. 
  have h₂ : R.image (back q r) ⊆ range q := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact mem_range.mpr (Nat.mod_lt _ (by omega))
  have hinj : Set.InjOn (back q r) R := by
    intro x hx y hy he
    have hh := congrArg (back q r) he
    rwa [back_back hr (mem_range.mp (h₁ hx)),back_back hr (mem_range.mp (h₁ hy))] at hh
  have hd : Disjoint R (R.image (back q r)) := by
    rw [disjoint_left]
    intro y hy hh
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hh
    have hh := bucket_sum (b := N) (u := 3*N) (back_add hr (mem_range.mp (h₁ hx)))
    apply hs.not_ge
    calc
      _ ≤ _ := (show L^2 ≤ (bucket (good N (3*N)) q x).card *
          (bucket (good N (3*N)) q (back q r x)).card by
        rw [sq]; exact Nat.mul_le_mul (mem_filter.mp hx).2 (mem_filter.mp hy).2)
      _ ≤ _ := hh
      _ ≤ ∑ _i ∈ classSums N (3*N) q r, 2*M := by
        apply sum_le_sum
        exact fun n hn => Nat.mul_le_mul_left _ (hm n (mem_filter.mp hn).2)
      _ ≤ _ := by
        rw [sum_const,smul_eq_mul]
        have ht : (classSums N (3*N) q r).card ≤ 6*N := by
          apply (card_filter_le ..).trans
          rw [Nat.card_Ioc]
          omega
        nlinarith
  have hc := card_le_card (union_subset h₁ h₂)
  rw [card_union_of_disjoint hd,Finset.card_image_of_injOn hinj,card_range,← two_mul] at hc
  exact hc

theorem bad_half {q : ℕ} (h : Bad q) :
    ∀ᶠ Y : ℕ in atTop, 2*(rich (Y^50) (Y^30) q).card ≤ q := by
  obtain ⟨r,hr,M,hM⟩ := h
  filter_upwards [eventually_gt_atTop (12*M)] with Y hY
  apply half_rich hr hM
  have h₀ : 0 < Y := by omega
  have ht : 12*M < Y^10 := hY.trans_le (Nat.le_self_pow (by decide) Y)
  calc
    _ = Y^50*(12*M) := by ring
    _ < Y^50*Y^10 := Nat.mul_lt_mul_of_pos_left ht (by positivity)
    _ = _ := by ring

def removed (N L : ℕ) (U : Finset ℕ) :=
  U.biUnion fun q => (good N (3*N)).filter (fun x => x%q ∉ rich N L q)

def clean (N L q : ℕ) (U : Finset ℕ) :=
  (enters N).filter fun x => ∀ j ∈ range (q+1), x+j ∉ removed N L U

theorem removed_bound {U : Finset ℕ} (N L : ℕ) (hu : ∀ q ∈ U, 0 < q) :
    (removed N L U).card ≤ (∑ q ∈ U, q)*L := by
  rw [sum_mul]
  exact card_biUnion_le.trans (sum_le_sum fun q h => thin_cost (hu q h))

theorem clean_bound {U : Finset ℕ} (N L q : ℕ) (hu : ∀ p ∈ U, 0 < p) :
    (enters N).card ≤ (clean N L q U).card + (q+1)*(∑ p ∈ U, p)*L := by
  let D := (range (q+1)).biUnion fun j => (removed N L U).image (· - j)
  have hs : enters N ⊆ clean N L q U ∪ D := by
    intro x hx
    by_cases hh : ∀ j ∈ range (q+1), x+j ∉ removed N L U
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,hh⟩)
    push Not at hh
    obtain ⟨i,hi,he⟩ := hh
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,mem_image.mpr ⟨x+i,he,by omega⟩⟩)
  apply ((card_le_card hs).trans (card_union_le ..)).trans
  apply Nat.add_le_add_left
  apply card_biUnion_le.trans
  apply le_trans (b := ∑ _i ∈ range (q+1), (∑ p ∈ U, p)*L)
  · apply sum_le_sum
    intro i _
    exact card_image_le.trans (removed_bound N L hu)
  · rw [sum_const,smul_eq_mul,card_range,mul_assoc]

theorem in_rich {N L q p x j : ℕ} {U : Finset ℕ} (hx : x ∈ clean N L q U)
    (hp : p ∈ U) (hj : j ≤ q) (hg : x+j ∈ good N (3*N)) :
    (x+j)%p ∈ rich N L p := by
  by_contra hn
  exact (mem_filter.mp hx).2 j (mem_range.mpr (by omega))
    (mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hg,hn⟩⟩)

theorem gate_exists {N L q x : ℕ} {U : Finset ℕ}
    (hN : q ≤ N) (hq : q ∈ U) (hq' : 0 < q)
    (hr : 2*(rich N L q).card ≤ q) (hx : x ∈ clean N L q U) :
    ∃ j ∈ Icc 1 q, ∃ b : Bool, gateAt j b x := by
  obtain ⟨hl,hu,hp,_⟩ := enter_info (by omega) (mem_filter.mp hx).1
  by_contra! h
  have he : ∀ j ≤ q, intervalCount (x+j) = intervalCount x := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      have ha : ¬ (x+(j+1)).Prime := h _ (mem_Icc.mpr ⟨by omega,hj⟩) false
      have hb : ¬ (2*(x+(j+1))-1).Prime := h _ (mem_Icc.mpr ⟨by omega,hj⟩) true
      have hh := step_eq (x+j) (by omega)
      rw [show 2*(x+j)+1=2*(x+(j+1))-1 by omega,add_assoc,if_neg ha,if_neg hb] at hh
      exact hh.trans (ih (by omega))
  have hc : (range q).card ≤ (rich N L q).card := by
    apply card_le_card_of_injOn (fun j => (x+j)%q)
    · intro j hj
      have hh := mem_range.mp hj
      apply in_rich hx hq hh.le
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,(he _ hh.le).symm ▸ hp⟩
    · intro i hi j hj he
      exact (Nat.ModEq.add_left_cancel' x (show x+i ≡ x+j [MOD q] from he)).eq_of_lt_of_lt
        (mem_range.mp hi) (mem_range.mp hj)
  rw [card_range] at hc
  omega
end A239428.Sift

namespace A239428.Sift
open OMA.S_oeis_a239428 A239428.Edge A239428.Short A239428.Residues
open Nat hiding log
open Finset Filter
open Real (log)

def piece (N L q : ℕ) (U : Finset ℕ) (z : ℕ × Bool) :=
  (clean N L q U).filter (gateAt z.1 z.2)

theorem piece_bound {Y K N L q : ℕ} {T U : Finset ℕ} {z : ℕ × Bool}
    (hq : 0 < q) (hk : K = 2*q+8) (hy : K ≤ Y)
    (ht : T ⊆ primes K Y) (hm : modulus T ≤ Y) (hn : Y^40 ≤ N)
    (hu : T ⊆ U) (hhalf : ∀ p ∈ U, 2*(rich N L p).card ≤ p)
    (hz : z ∈ Icc 1 q ×ˢ (univ : Finset Bool)) :
    (piece N L q U z).card * (gain K T * log Y ^ 2) ≤ 12*N := by
  have h₁ : Y ≤ N := (Nat.le_self_pow (by decide : 40 ≠ 0) Y).trans hn
  have hz' := mem_Icc.mp (mem_product.mp hz).1
  have hs : piece N L q U z ⊆ range (3*N) := by
    intro x hx
    have hx' := enter_info (by omega : 1 ≤ N) (mem_filter.mp (mem_filter.mp hx).1).1
    exact mem_range.mpr (by omega)
  have ha : ∀ p ∈ primes K Y, if p ∈ T then 2*(support (piece N L q U z) p).card ≤ p
      else (support (piece N L q U z) p).card + 2 ≤ p := by
    intro p hp
    obtain ⟨hpr,hpl,hpu⟩ := prime_info.mp hp
    split
    · rename_i h
      apply le_trans _ (hhalf p (hu h))
      apply Nat.mul_le_mul_left
      apply card_le_card
      intro r hr
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
      have hh : x ∈ clean N L q U := (mem_filter.mp hx).1
      obtain ⟨hl,hr,hg,_⟩ := enter_info (by omega) (mem_filter.mp hh).1
      exact in_rich hh (hu h) (Nat.zero_le q) (mem_filter.mpr ⟨mem_Ioc.mpr
        ⟨by omega,by omega⟩,hg⟩)
    · apply two_roots (j := z.1) (b := z.2) hpr (by omega) (by omega)
      intro x hx
      obtain ⟨hh,hg⟩ := mem_filter.mp hx
      obtain ⟨hl,hr,hg',hp'⟩ := enter_info (by omega) (mem_filter.mp hh).1
      exact ⟨by omega,hp',hg⟩
  have hh := bound (by omega : 8 ≤ K) hy ht hm (by omega : Y^40 ≤ 3*N) hs ha
  push_cast at hh
  linarith

theorem clean_upper {Y K N L q : ℕ} {T U : Finset ℕ}
    (hq : 0 < q) (hk : K = 2*q+8) (hy : K ≤ Y)
    (ht : T ⊆ primes K Y) (hm : modulus T ≤ Y) (hn : Y^40 ≤ N)
    (hu : T ⊆ U) (hqu : q ∈ U) (hhalf : ∀ p ∈ U, 2*(rich N L p).card ≤ p) :
    (clean N L q U).card * (gain K T * log Y ^ 2) ≤ 24*q*N := by
  let J := Icc 1 q ×ˢ (univ : Finset Bool)
  have h₁ : Y ≤ N := (Nat.le_self_pow (by decide : 40 ≠ 0) Y).trans hn
  have hs : clean N L q U ⊆ J.biUnion (piece N L q U) := by
    intro x hx
    obtain ⟨j,hj,b,hb⟩ := gate_exists (by omega) hqu hq (hhalf q hqu) hx
    exact mem_biUnion.mpr ⟨(j,b),mem_product.mpr ⟨hj,mem_univ _⟩,mem_filter.mpr ⟨hx,hb⟩⟩
  have hc : (clean N L q U).card ≤ ∑ z ∈ J, (piece N L q U z).card :=
    (card_le_card hs).trans card_biUnion_le
  have hg : 0 ≤ gain K T := mul_nonneg (by positivity)
    (prod_nonneg fun p hp => (euler_pos (mem_primesLE.mp hp).2).le)
  calc
    _ ≤ (∑ z ∈ J, ((piece N L q U z).card:ℝ)) * (gain K T * log Y ^ 2) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    _ ≤ ∑ _z ∈ J, (12:ℝ)*N := by
      rw [sum_mul]
      exact sum_le_sum fun z hz => piece_bound hq hk hy ht hm hn hu hhalf hz
    _ = _ := by
      have hj : J.card = q*2 := by simp [J, Nat.card_Icc]
      rw [sum_const,nsmul_eq_mul,hj]
      push_cast
      ring
end A239428.Sift

namespace A239428.Sift
open OMA.S_oeis_a239428 A239428.Edge A239428.Short A239428.Residues
open Nat hiding log
open Finset Filter
open Real (log)

theorem clean_lower (q : ℕ) {U : Finset ℕ} (hu : ∀ p ∈ U, 0 < p) :
    ∀ᶠ Y : ℕ in atTop, (Y:ℝ)^50 ≤
      10000 * (clean (Y^50) (Y^30) q U).card * log Y ^ 2 := by
  let R := (q+1)*(∑ p ∈ U, p)
  have he := (tendsto_pow_atTop (by decide : 50 ≠ 0)).eventually enter_many
  filter_upwards [he, eventually_ge_atTop (10000*R), eventually_gt_atTop 1] with Y hy hr hY
  rw [Nat.cast_pow, Real.log_pow] at hy
  norm_num at hy
  have hb : ((enters (Y^50)).card:ℝ) ≤ (clean (Y^50) (Y^30) q U).card +
      (R:ℝ)*Y^30 := by exact_mod_cast clean_bound (Y^50) (Y^30) q hu
  have hs : (10000:ℝ)*R ≤ (Y:ℝ)^18 := by
    exact_mod_cast hr.trans (Nat.le_self_pow (by decide : 18 ≠ 0) Y)
  have hl : log Y ^ 2 ≤ (Y:ℝ)^2 :=
    pow_le_pow_left₀ (Real.log_natCast_nonneg Y) (Real.log_le_self (by positivity)) _
  have hd : (10000:ℝ)*R*Y^30 * log Y ^ 2 ≤ (Y:ℝ)^50 := calc
    _ ≤ ((Y:ℝ)^18 * Y^30) * Y^2 := by gcongr
    _ = _ := by ring
  linarith only [hd,hy,mul_le_mul_of_nonneg_right hb (sq_nonneg (log Y))]

theorem gain_cap {q K : ℕ} {T : Finset ℕ} (hq : 0 < q) (hq' : Bad q)
    (hk : K = 2*q+8) (ht : ∀ p ∈ T, p.Prime ∧ K < p ∧ Bad p) :
    gain K T ≤ 240000*q := by
  let U := insert q T
  have hu : ∀ p ∈ U, 0 < p ∧ Bad p := by
    intro p hp
    rcases mem_insert.mp hp with rfl|hp
    · exact ⟨hq,hq'⟩
    · exact ⟨(ht _ hp).1.pos,(ht _ hp).2.2⟩
  have hh : ∀ᶠ Y : ℕ in atTop, ∀ p ∈ U, 2*(rich (Y^50) (Y^30) p).card ≤ p :=
    (eventually_all_finset U).mpr (fun p hp => bad_half (hu p hp).2)
  have hp : ∀ᶠ Y : ℕ in atTop, ∀ p ∈ T, p ≤ Y :=
    (eventually_all_finset T).mpr (fun p _ => eventually_ge_atTop p)
  obtain ⟨Y,⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩⟩ := ((((hh.and hp).and
    (eventually_ge_atTop K)).and (eventually_ge_atTop (modulus T))).and
    (clean_lower q (fun p h => (hu p h).1))).exists
  have hsn : T ⊆ primes K Y :=
    fun p h => prime_info.mpr ⟨(ht _ h).1,(ht _ h).2.1,h₂ p h⟩
  have hY : 0 < Y := by omega
  have hc := clean_upper hq hk h₃ hsn h₄
    (Nat.pow_le_pow_right hY (by decide : 40 ≤ 50)) (subset_insert ..)
    (show q ∈ U by simp [U]) h₁
  rw [Nat.cast_pow] at hc
  have hg : 0 ≤ gain K T := mul_nonneg (by positivity)
    (prod_nonneg fun p hp => (euler_pos (mem_primesLE.mp hp).2).le)
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < (Y:ℝ)^50)
  linarith only [hc,mul_le_mul_of_nonneg_right h₅ hg]

theorem finite_bad_primes : {q : ℕ | q.Prime ∧ Bad q}.Finite := by
  by_contra h
  have hi : {q : ℕ | q.Prime ∧ Bad q}.Infinite := h
  obtain ⟨q,hq⟩ := hi.nonempty
  let K := 2*q+8
  have he : 0 < ∏ p ∈ K.primesLE, euler p :=
    prod_pos (fun p hp => euler_pos (mem_primesLE.mp hp).2)
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (240000*q / (∏ p ∈ K.primesLE, euler p))
    (show (1:ℝ) < 3/2 by norm_num)
  obtain ⟨T,hT,ht⟩ := (hi.sdiff (Set.finite_Iic K)).exists_subset_card_eq k
  have hu : ∀ p ∈ T, p.Prime ∧ K < p ∧ Bad p := by
    intro p hp
    obtain ⟨⟨ha,hb⟩,hc⟩ := hT hp
    exact ⟨ha,lt_of_not_ge hc,hb⟩
  have hh := gain_cap hq.1.pos hq.2 rfl hu
  change (3/2:ℝ)^T.card * (∏ p ∈ K.primesLE, euler p) ≤ 240000*q at hh
  rw [ht] at hh
  exact ((div_lt_iff₀ he).mp hk).not_ge hh

theorem prime_progressions :
    ∀ᶠ q : ℕ in atTop, q.Prime → ∀ r < q, ∀ M : ℕ, ∃ n, n%q=r ∧ M < a n := by
  obtain ⟨B,hB⟩ := finite_bad_primes.bddAbove
  filter_upwards [eventually_gt_atTop B] with q hq
  intro hp r hr M
  by_contra! hh
  exact hq.not_ge (hB (show q ∈ {q : ℕ | q.Prime ∧ Bad q} from ⟨hp,r,hr,M,hh⟩))
end A239428.Sift

