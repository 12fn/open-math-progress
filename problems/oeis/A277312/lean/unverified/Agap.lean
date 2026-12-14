import Aexception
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

lemma lcm_size {s : Finset ℕ} {H : ℕ} {f : ℕ → ℕ} (hH : 0 < H)
    (hf : ∀ p ∈ s, 0 < f p)
    (h : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → Nat.gcd (f p) (f q) ≤ H) :
    s.prod f ≤ H^(s.card^2) * s.lcm f := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hp' := hf p (mem_insert_self ..)
    have hg : Nat.gcd (f p) (s.lcm f) ≤ H^s.card := by
      apply le_trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hp')
        (Nat.gcd_dvd_gcd_of_dvd_right _ (s.lcm_dvd_prod f)))
      apply gcd_prod_bound hp'
      intro q hq
      exact h p (mem_insert_self ..) q (mem_insert_of_mem hq) (by rintro rfl; contradiction)
    have ih' := ih (fun q hq => hf q (mem_insert_of_mem hq))
      fun q hq r hr => h q (mem_insert_of_mem hq) r (mem_insert_of_mem hr)
    rw [prod_insert hp,card_insert_of_notMem hp,lcm_insert]
    calc
      _ ≤ f p * (H^(s.card^2) * s.lcm f) := Nat.mul_le_mul_left _ ih'
      _ = H^(s.card^2) * (Nat.gcd (f p) (s.lcm f) * Nat.lcm (f p) (s.lcm f)) := by
        rw [Nat.gcd_mul_lcm]; ring
      _ ≤ H^(s.card^2) * (H^s.card * Nat.lcm (f p) (s.lcm f)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hg)
      _ ≤ _ := by
        rw [← mul_assoc,← pow_add]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hH (by nlinarith))

lemma gap_lower {R k X : ℕ} (hr : 1 ≤ R) (hs : Squarefree k) (ho : Odd k)
    (hk : k ≤ X) (hc : k ∉ crowded X R)
    (hov : k ∉ overlap X (threshold R)) :
    k ≤ 2^(32040*R^3) * carmichael k := by
  have hk0 := Nat.pos_of_ne_zero hs.ne_zero
  have hn : k.primeFactors.card ≤ 40*R :=
    le_of_not_gt fun h => hc (mem_filter.mpr ⟨mem_Icc.mpr ⟨hk0,hk⟩,hs,h⟩)
  have hq (q : ℕ) (hq : q ∈ k.primeFactors) : carmichael q = q-1 := by
    apply lam_prime (Nat.prime_of_mem_primeFactors hq)
    have hd := Nat.dvd_of_mem_primeFactors hq
    rw [Nat.odd_iff] at ho
    rintro rfl
    omega
  have hH : 0 < threshold R := by unfold threshold; positivity
  have hl : (∏ q ∈ k.primeFactors, carmichael q) ≤
      (threshold R)^(k.primeFactors.card^2) * carmichael k := by
    rw [sqfree_lcm hs]
    apply lcm_size hH (fun q hq => lam_pos (Nat.prime_of_mem_primeFactors hq).pos)
    intro p hp q hq' hne
    rw [hq p hp,hq q hq']
    exact le_of_not_gt fun hg => hov (mem_overlap hk0 hk hp hq' hne hg)
  calc
    k = ∏ q ∈ k.primeFactors, q := (Nat.prod_primeFactors_of_squarefree hs).symm
    _ ≤ ∏ q ∈ k.primeFactors, 2 * carmichael q := by
      apply prod_le_prod'
      intro q h
      rw [hq q h]
      have := (Nat.prime_of_mem_primeFactors h).two_le
      omega
    _ ≤ 2^(40*R)*((threshold R)^((40*R)^2)*carmichael k) := by
      rw [prod_mul_distrib,prod_const]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hn)
        (hl.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hH (Nat.pow_le_pow_left hn 2))))
    _ ≤ _ := by
      rw [← mul_assoc,threshold,← pow_mul,← pow_add]
      apply Nat.mul_le_mul_right
      apply Nat.pow_le_pow_right (by decide)
      nlinarith [Nat.mul_le_mul_left R (show 1 ≤ R^2 by exact one_le_pow₀ hr)]

lemma eventual_exponent (j : ℕ) : ∀ᶠ R : ℕ in atTop,
    (2^(32040*R^3):ℕ)^(j+1) < levelR R := by
  have h := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) 3
    (by norm_num : (1:ℝ) < 2)).const_mul_left ((32040:ℝ)*(j+1))
  filter_upwards [h.bound (by norm_num : (0:ℝ) < 1)] with R hR
  rw [Real.norm_eq_abs,Real.norm_eq_abs,one_mul,abs_of_pos (by positivity : (0:ℝ) < 2^R)] at hR
  have h' := (le_abs_self _).trans hR
  have hn : 32040*(j+1)*R^3 ≤ (2:ℕ)^R := by exact_mod_cast h'
  rw [← pow_mul, levelR]
  apply Nat.pow_lt_pow_right (by decide)
  rw [show 32040*R^3*(j+1) = 32040*(j+1)*R^3 by ring]
  exact hn.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))

def Band (a B j p k : ℕ) : Prop :=
  p < k ∧ Odd k ∧ Squarefree k ∧ p^j < (k-p)^(j+1) ∧
    ((k:ℝ)-p) * Real.log p ^ a < p ∧
    (∀ l ≤ B, Nat.Prime l → l ∣ k-p ∧ ¬ l ∣ k)

lemma band_typical (a B j N : ℕ) :
    Typical fun R p => p > N ∧ p.Prime ∧ 2*p ≤ sizeR R ∧
    ∀ k < p^2, k - carmichael k = p → Band a B j p k := by
  have hexc := (crowded_neg.union overlap_neg).image (fun k => k - carmichael k)
  obtain ⟨s,hs,ht⟩ := tiny_window_typical a B N
  refine ⟨_,hs.union hexc,?_⟩
  filter_upwards [ht,eventual_exponent j,eventually_ge_atTop 1] with R h he hr p hpm hout
  rw [mem_union,not_or] at hout
  obtain ⟨hp,hpr,hv,hx,hw⟩ := h p hpm hout.1
  refine ⟨hp,hpr,hx,?_⟩
  intro k hk heq
  have h2 := (level_ge R).trans_lt hv
  obtain ⟨hpk,ho,hs,hn⟩ := witness_shape hpr (by omega) hk heq
  have hl := two_lam_lt (by omega) ho hs hn
  have hnot : k ∉ crowded (sizeR R) R ∪ overlap (sizeR R) (threshold R) :=
    fun hm => hout.2 (mem_image.mpr ⟨k,hm,heq⟩)
  rw [mem_union,not_or] at hnot
  have hg := gap_lower hr hs ho (by omega) hnot.1 hnot.2
  refine ⟨hpk,ho,hs,?_,(hw k hk heq).2⟩
  rw [show k-p = carmichael k by omega]
  apply Nat.lt_of_mul_lt_mul_right (a := p)
  have hpos := pow_pos (lam_pos (show 0 < k by omega)) (j+1)
  calc
    p^j*p = p^(j+1) := (pow_succ ..).symm
    _ ≤ (2^(32040*R^3) * carmichael k)^(j+1) := Nat.pow_le_pow_left (hpk.le.trans hg) _
    _ = (carmichael k)^(j+1) * (2^(32040*R^3))^(j+1) := by rw [mul_pow,mul_comm]
    _ < _ := Nat.mul_lt_mul_of_pos_left (he.trans hv) hpos

theorem band_primes (a B j N : ℕ) :
    ∃ p > N, p.Prime ∧ ∀ k < p^2, k - carmichael k = p → Band a B j p k := by
  obtain ⟨_,p,_,_,hp,hpr,_,hw⟩ := ((band_typical a B j N).choose small_negligible).exists
  exact ⟨p,hp,hpr,hw⟩
#print axioms band_primes
