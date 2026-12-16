import SieveLib
namespace OMA.R_Dickson_infinite_sexy_primes_R1

-- Lower bound for the ordinary sifted count.
def H1 : Prop :=
  ∃ B : ℕ, ∀ X : ℕ, B ≤ X →
    let pool := (Finset.Ioc X (2 * X)).filter fun p =>
      p.Prime ∧ (2 * X + 6) ^ 2 < (p + 6).minFac ^ 9 ∧ (p + 6).primeFactorsList.length ≤ 4
    let scale := (X : ℝ) / (Real.log (X : ℝ)) ^ 2
    9 * scale < 4 * (pool.card : ℝ)

end OMA.R_Dickson_infinite_sexy_primes_R1

/-! ## Sifting the shifted primes in a dyadic interval -/

namespace ShiftSix
open Filter Finset TwinLinear TwinSelberg TwinBilinear
open ShiftedPrimeBrun (modulus modulus_totient modulus_dvd_iff modulus_log modulus_factors
  modulus_squarefree modulus_odd)
open scoped Topology Classical
noncomputable section

/-- Use a reduced residue for every modulus, including those outside the sieve. -/
def residue (q : ℕ) := if Nat.Coprime 6 q then q - 6 % q else 1

lemma residue_coprime (q : ℕ) : (residue q).Coprime q := by
  by_cases hc : Nat.Coprime 6 q
  · have hq : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; norm_num at hc)
    rw [residue, if_pos hc, Nat.coprime_self_sub_left (Nat.mod_lt 6 hq).le]
    change Nat.gcd (6 % q) q = 1
    rw [← Nat.gcd_rec, Nat.gcd_comm]
    exact hc
  simp [residue, hc]

lemma residue_iff {q : ℕ} (hq : 0 < q) (hc : Nat.Coprime 6 q) (p : ℕ) :
    p % q = residue q % q ↔ q ∣ p + 6 := by
  have hz : Nat.ModEq q (residue q + 6) 0 := by
    rw [residue, if_pos hc]
    exact ((Nat.mod_modEq 6 q).symm.add_left (q - 6 % q)).trans (by
      rw [Nat.sub_add_cancel (Nat.mod_lt _ hq).le]
      exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl q))
  rw [← Nat.modEq_zero_iff_dvd]
  exact ⟨fun h => (Nat.ModEq.add_right 6 h).trans hz,
    fun h => Nat.ModEq.add_right_cancel' 6 (h.trans hz.symm)⟩

def b : ℝ := 2223/10000
def s : ℝ := 56/25
def r : ℝ := 499/2000

lemma b_pos : 0 < b := by norm_num [b]
lemma s_pos : 0 < s := by norm_num [s]

lemma profile_value : 0.214 ≤ topNum false s := by
  rw [TwinChen.lower_log (by norm_num [s]) (by norm_num [s])]
  have h := Real.log_le_log (by positivity : 0 < (2:ℝ)^13)
    (show (2:ℝ)^13 ≤ (s-1)^42 by norm_num [s])
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  linarith only [h, Real.log_two_gt_d9]

def prefixMass (q t : ℕ) := ∑ p ∈ (range (t+1)).filter
  (fun p => p.Prime ∧ p%q = residue q%q), Real.log p

def err (x q : ℕ) := prefixMass q (2*x) - prefixMass q x - (x:ℝ)/q.totient

/-- The distribution estimate is uniform at both endpoints. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a85adfac37a280d8fa72ffdcc98417ac1559c5d1/proofs/TwinPrimes.twin_primes.R3.H2.R2.H1.lean#L8630-L8655 (via LTS Wiki)
lemma prefix_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop, ∀ t : ℕ, x ≤ t → t ≤ 2*x →
      (∑ q ∈ support (2*scale r x), |prefixMass q t - (t:ℝ) / q.totient|) ≤
        C*x / Real.log x ^ 2 := by
  obtain ⟨B,C,h⟩ := PrimeCluster.primeBV OAI.LargePrimeGaps.bombieriVinogradov
    2 (by norm_num)
  let D := max C 1
  have hd : 0 < D := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨2*D,by positivity,?_⟩
  filter_upwards [bv_range (r:=r) (by norm_num [r]) (by norm_num [r]) B,
    eventually_ge_atTop 2] with x hs hx
  intro t ht hu
  have ht' : 2 ≤ (t:ℝ) := by exact_mod_cast hx.trans ht
  have hx0 : 0 < (x:ℝ) := by exact_mod_cast (show 0<x by omega)
  have hx1 : 0 < Real.log x := Real.log_pos (by exact_mod_cast (show 1<x by omega))
  have hl := Real.log_le_log hx0 (Nat.cast_le.mpr ht)
  have hp := h t ht' residue residue_coprime
  rw [Nat.floor_natCast,Real.rpow_two] at hp
  refine (sum_le_sum_of_subset_of_nonneg (hs t ht) (fun _ _ _ => abs_nonneg _)).trans
    (hp.trans ?_)
  have hc : C*t ≤ 2*D*x := by
    have hv : (t:ℝ) ≤ 2*x := by exact_mod_cast hu
    refine (mul_le_mul_of_nonneg_right (le_max_left C 1) (Nat.cast_nonneg t)).trans ?_
    exact (mul_le_mul_of_nonneg_left hv hd.le).trans_eq (by ring)
  exact (div_le_div_of_nonneg_right hc (by positivity)).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ hx1.le hl 2))

lemma interval_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop,
      (∑ q ∈ support (2*scale r x), |err x q|) ≤ C*x / Real.log x ^ 2 := by
  obtain ⟨C,hC,h⟩ := prefix_bound
  refine ⟨2*C, by positivity, ?_⟩
  filter_upwards [h] with x hx
  refine le_trans ?_ ((add_le_add (hx (2*x) (by omega) le_rfl)
    (hx x le_rfl (by omega))).trans_eq (by ring))
  rw [← sum_add_distrib]
  refine sum_le_sum fun q _ => ?_
  refine le_trans (le_of_eq ?_) (abs_sub _ _)
  congr 1
  unfold err
  push_cast
  ring

/-- At the primes 2 and 3 the shift vanishes, so no exclusion is needed. -/
def sieving (z : ℕ) := (oddPrimes z).erase 3

lemma sieving_sub (z : ℕ) : sieving z ⊆ oddPrimes z := erase_subset _ _

lemma sieving_rates (z : ℕ) : rates rate (sieving z) :=
  (rates_all z).sub (sieving_sub z)

lemma level_eq {z : ℕ} (hz : 3 ≤ z) : W z = 2 * level rate (sieving z) := by
  have h : 3 ∈ oddPrimes z := mem_prime.mpr ⟨hz, Nat.prime_three, by decide⟩
  unfold W level sieving
  rw [← mul_prod_erase _ _ h]
  norm_num [rate]

lemma sieve_primes {z : ℕ} {J : Finset ℕ} (hJ : J ⊆ sieving z) :
    ∀ q ∈ J, q.Prime ∧ 2 < q :=
  fun _ hq => (mem_prime.mp (sieving_sub z (hJ hq))).2

lemma modulus_coprime {z : ℕ} {J : Finset ℕ} (hJ : J ⊆ sieving z) :
    Nat.Coprime 6 (modulus J) := by
  rw [modulus, Nat.coprime_prod_right_iff]
  intro q hq
  obtain ⟨hp, h2⟩ := sieve_primes hJ q hq
  have h3 := (mem_erase.mp (hJ hq)).1
  apply Nat.Coprime.symm
  apply hp.coprime_iff_not_dvd.mpr
  rw [show 6 = 2 * 3 by rfl, hp.dvd_mul, Nat.prime_dvd_prime_iff_eq hp Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hp Nat.prime_three]
  omega

def events (x : ℕ) := weighted (window x) (fun p => Real.log p) (fun q p => q ∣ p+6)

lemma events_coherent (x : ℕ) : Coherent (events x) :=
  weighted_coherent _ (fun p _ => Real.log_natCast_nonneg p) _

lemma prefix_diff {q : ℕ} (hq : 0 < q) (hc : Nat.Coprime 6 q) (x : ℕ) :
    prefixMass q (2*x) - prefixMass q x =
      ∑ p ∈ window x with q ∣ p + 6, Real.log p := by
  have h : range (x+1) ⊆ range (2*x+1) := range_mono (by omega)
  have he : range (2*x+1) \ range (x+1) = Ioc x (2*x) := by
    ext n
    simp only [Finset.mem_sdiff, mem_range, mem_Ioc]
    omega
  simp only [prefixMass, sum_filter, ← sum_sdiff h, he, add_sub_cancel_right, window, filter_filter]
  refine sum_congr rfl fun p _ => ?_
  simp only [residue_iff hq hc]

lemma event_err {z : ℕ} {J : Finset ℕ} (hJ : J ⊆ sieving z) (x : ℕ) :
    events x (J ∪ ∅) ∅ - (x:ℝ) * ∏ p ∈ J, rate p = err x (modulus J) := by
  have hp : ∀ p ∈ J, p.Prime := fun p h => (sieve_primes hJ p h).1
  have hm := (modulus_odd (sieve_primes hJ)).pos
  have ht : ∏ p ∈ J, rate p = 1 / ((modulus J).totient:ℝ) := modulus_totient hp
  rw [err, prefix_diff hm (modulus_coprime hJ), ht, ← mul_div_assoc, mul_one, union_empty]
  congr 1
  simp [events, weighted, fun p : ℕ => modulus_dvd_iff hp (by omega : p + 6 ≠ 0)]

def nodes (z : ℕ) := allowed rate (sieving z) (s * level rate (sieving z))

lemma node_sub {z : ℕ} {J : Finset ℕ} (hJ : J ∈ nodes z) : J ⊆ sieving z :=
  mem_powerset.mp (mem_filter.mp hJ).1

lemma node_inj (z : ℕ) : Set.InjOn modulus (↑(nodes z)) := by
  intro J hJ K hK h
  have h' := congrArg Nat.primeFactors h
  rwa [modulus_factors (fun p hp => (sieve_primes (node_sub hJ) p hp).1),
    modulus_factors (fun p hp => (sieve_primes (node_sub hK) p hp).1)] at h'

lemma nodes_supported : ∀ᶠ x : ℕ in atTop,
    (nodes (cutoff b x)).image modulus ⊆ support (2*scale r x) := by
  filter_upwards [(cutoff_top b_pos).eventually TwinChen.budget_full] with x hx
  intro d hd
  obtain ⟨J,hJ,rfl⟩ := mem_image.mp hd
  have hp := sieve_primes (node_sub hJ)
  have hv : valid (modulus J) :=
    ⟨modulus_odd hp, modulus_squarefree (fun p h => (hp p h).1)⟩
  refine mem_support.mpr ⟨hv,(below_cap hv.pos).mpr ?_⟩
  rw [modulus_log (fun p h => (hp p h).1)]
  have hh := allowed_mono (rates_all _) (sieving_sub _) s hJ
  refine (hx s (by norm_num [s]) J hh).trans ?_
  have hu := mul_le_mul_of_nonneg_left (cutoff_bound b_pos.le x)
    (show 0 ≤ s+1/1000 by norm_num [s])
  refine hu.trans ?_
  unfold s b scale r
  linarith only [Real.log_natCast_nonneg x]

def errorMass (x : ℕ) :=
  toll (events x) ∅ rate (sieving (cutoff b x)) x (s * level rate (sieving (cutoff b x)))

lemma error_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop, errorMass x ≤ C*x / Real.log x ^ 2 := by
  obtain ⟨C,hC,h⟩ := interval_bound
  refine ⟨C,hC,?_⟩
  filter_upwards [h,nodes_supported] with x hx hs
  refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => abs_nonneg _)).trans hx)
  rw [sum_image (node_inj _)]
  exact le_of_eq (sum_congr rfl fun J hJ => congrArg abs (event_err (node_sub (z:=cutoff b x) hJ) x))

lemma error_small : ∀ᶠ x : ℕ in atTop, errorMass x * Real.log x ≤ 0.005*x := by
  obtain ⟨C,hC,h⟩ := error_bound
  filter_upwards [h, log_nat.eventually_ge_atTop (200*C)] with x hx hl
  have hp : 0 < Real.log x := by linarith
  refine (mul_le_mul_of_nonneg_right hx hp.le).trans ?_
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α:=ℝ) x)]

def mass (x : ℕ) := events x ∅ (sieving (cutoff b x))

lemma lower_sieve {x : ℕ} (hz : 3 ≤ cutoff b x) :
    2 * TwinBuchstab.unitAt b s x * x * topNum false s ≤
      (mass x + errorMass x) * Real.log x := by
  let P := sieving (cutoff b x)
  have hp : 0 < level rate P := level_pos (sieving_rates _)
  have hs := s_pos
  have hn := norm_pos
  have h := (finite_sieve (events_coherent x) ∅ (sieving_rates (cutoff b x))
    (X := x) (Nat.cast_nonneg _) (L := s * level rate P) (by positivity)).1
  change benchmark rate P x (s * level rate P) false ≤ mass x + errorMass x at h
  rw [benchmark, mul_div_cancel_right₀ _ hp.ne'] at h
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h (Real.log_natCast_nonneg x))
  rw [TwinBuchstab.unitAt, level_eq hz]
  change 2 * (Real.log x / (normC * (s * (2 * level rate P)))) * x * topNum false s = _
  field_simp

lemma mass_bound : ∀ᶠ x : ℕ in atTop, 2.2634*x ≤ mass x * Real.log x := by
  have hlim := TwinBuchstab.unit_limit b_pos s_pos
  have hl : (5.30:ℝ) < 2 * TwinMain.singular / (s * b) := by
    apply (lt_div_iff₀ (mul_pos s_pos b_pos)).mpr
    unfold s b
    linarith only [TwinConstant.bounds.1]
  filter_upwards [hlim.eventually_const_lt hl, (cutoff_top b_pos).eventually_ge_atTop 3,
    error_small] with x hu hz he
  have hm := lower_sieve hz
  have hx := Nat.cast_nonneg (α:=ℝ) x
  have hux := mul_le_mul_of_nonneg_right hu.le hx
  have hpos := (show (0:ℝ) < 5.30 by norm_num).trans hu
  have ht := mul_le_mul_of_nonneg_left profile_value
    (show 0 ≤ 2 * TwinBuchstab.unitAt b s x * x by positivity)
  linarith only [he, hm, hux, ht]

def survivors (x : ℕ) := (window x).filter fun p =>
  ∀ q ∈ sieving (cutoff b x), ¬ q ∣ p+6

lemma mass_eq (x : ℕ) : mass x = ∑ p ∈ survivors x, Real.log p := by
  simp [mass, events, weighted, survivors]

lemma count_bound : ∀ᶠ x : ℕ in atTop,
    9 * ((x:ℝ) / Real.log x ^ 2) < 4 * ((survivors x).card : ℝ) := by
  filter_upwards [mass_bound, log_nat.eventually_ge_atTop 250, eventually_gt_atTop 0]
    with x hm hl hx
  have hx' : 0 < (x:ℝ) := by exact_mod_cast hx
  have hp : 0 < Real.log x := by linarith
  have hu : mass x ≤ ((survivors x).card : ℝ) * (1.004 * Real.log x) := by
    rw [mass_eq, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun p h => ?_
    obtain ⟨hi,hp'⟩ := mem_filter.mp (mem_filter.mp h).1
    have hh : (p:ℝ) ≤ 2 * (x:ℝ) := by exact_mod_cast (mem_Ioc.mp hi).2
    refine (Real.log_le_log (by exact_mod_cast hp'.pos) hh).trans ?_
    rw [Real.log_mul (by norm_num) hx'.ne']
    linarith only [hl, Real.log_two_lt_d9]
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
  linarith only [hm, mul_le_mul_of_nonneg_right hu hp.le, hx']

lemma cutoff_large : ∀ᶠ x : ℕ in atTop, ∀ m : ℕ, cutoff b x < m →
    (2*x+6)^2 < m^9 := by
  filter_upwards [log_nat.eventually_ge_atTop 5000, eventually_ge_atTop 6] with x hl hx
  intro m hm
  have hm0 : 0 < m := lt_of_le_of_lt (Nat.zero_le _) hm
  have hlog : b * Real.log x < Real.log m :=
    lt_of_not_ge fun h => (not_le.mpr hm) ((below_cap hm0).mpr h)
  have hx0 : 0 < (x:ℝ) := by exact_mod_cast (show 0 < x by omega)
  have h3 : 2*(x:ℝ)+6 ≤ 3*x := by exact_mod_cast (show 2*x+6 ≤ 3*x by omega)
  have hu := Real.log_le_log (by positivity) h3
  rw [Real.log_mul (by norm_num) hx0.ne'] at hu
  suffices (2*(x:ℝ)+6)^2 < (m:ℝ)^9 by exact_mod_cast this
  apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_pow, Real.log_pow]
  push_cast
  unfold b at hlog
  linarith only [hlog, hu, hl, Real.log_three_lt_d9]

lemma minFac_large {x p : ℕ} (hx : 3 ≤ x) (hp : p ∈ survivors x) :
    cutoff b x < (p+6).minFac := by
  obtain ⟨hw, hf⟩ := mem_filter.mp hp
  obtain ⟨hi, hprime⟩ := mem_filter.mp hw
  have hp3 := hx.trans_lt (mem_Ioc.mp hi).1
  let q := (p+6).minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hd : q ∣ p+6 := Nat.minFac_dvd _
  have hn : ¬q ∣ 6 := by
    intro h
    have he := (Nat.prime_dvd_prime_iff_eq hq hprime).mp ((Nat.dvd_add_left h).mp hd)
    rw [show 6 = 2 * 3 by rfl, hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_three] at h
    omega
  have h2 : q ≠ 2 := fun h => hn (h ▸ (by decide : 2 ∣ 6))
  have h3 : q ≠ 3 := fun h => hn (h ▸ (by decide : 3 ∣ 6))
  by_contra! h
  exact hf q (mem_erase.mpr ⟨h3,mem_prime.mpr ⟨h,hq,by have := hq.two_le; omega⟩⟩) hd

lemma length_bound {n N : ℕ} (hn : n ≠ 0) (hu : n ≤ N) (h : N^2 < n.minFac^9) :
    n.primeFactorsList.length ≤ 4 := by
  have aux (l : List ℕ) (hl : ∀ p ∈ l, n.minFac ≤ p) : n.minFac ^ l.length ≤ l.prod := by
    induction l with
    | nil => simp
    | cons p l ih =>
      rw [List.length_cons, List.prod_cons, pow_succ', Nat.mul_comm p]
      rw [Nat.mul_comm n.minFac]
      exact Nat.mul_le_mul (ih (fun q hq => hl q (List.mem_cons_of_mem p hq))) (hl p (by simp))
  have hprod := aux n.primeFactorsList (fun p hp =>
    Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList hp).two_le
      (Nat.dvd_of_mem_primeFactorsList hp))
  rw [Nat.prod_primeFactorsList hn] at hprod
  by_contra! hlen
  have hm := Nat.minFac_pos n
  have hp := (Nat.pow_le_pow_right hm (show 5 ≤ n.primeFactorsList.length by omega)).trans
    (hprod.trans hu)
  apply h.not_ge
  calc
    n.minFac^9 ≤ n.minFac^(5*2) := Nat.pow_le_pow_right hm (by decide)
    _ = (n.minFac^5)^2 := pow_mul _ _ _
    _ ≤ N^2 := Nat.pow_le_pow_left hp 2

lemma pool_bound : ∀ᶠ x : ℕ in atTop,
    9 * ((x:ℝ) / Real.log x ^ 2) <
      4 * (((Ioc x (2*x)).filter fun p => p.Prime ∧
        (2*x+6)^2 < (p+6).minFac^9 ∧ (p+6).primeFactorsList.length ≤ 4).card : ℝ) := by
  filter_upwards [count_bound, cutoff_large, eventually_ge_atTop 3] with x hc hl hx
  refine hc.trans_le (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card ?_)) (by norm_num))
  intro p hp
  obtain ⟨hi,hprime⟩ := mem_filter.mp (mem_filter.mp hp).1
  have hm := hl _ (minFac_large hx hp)
  exact mem_filter.mpr ⟨hi, hprime, hm,
    length_bound (by omega) (Nat.add_le_add_right (mem_Ioc.mp hi).2 6) hm⟩

end
end ShiftSix

theorem OMA.solution : OMA.R_Dickson_infinite_sexy_primes_R1.H1 := by
  exact Filter.eventually_atTop.mp ShiftSix.pool_bound

#print axioms OMA.solution
