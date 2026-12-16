import Mathlib

/-!
# A277312: Smallest k such that k - lambda(k) = prime(n), where lambda(k) = A002322(k).

Source: https://oeis.org/A277312
Credit: @eltociear

`a(n)` (offset 1) is the least `k` with `k - λ(k) = prime(n)`, where `λ` is the Carmichael
function (A002322) and `prime(n)` the `n`-th prime (`4, 9, 25, 49, 15, 169, ...`). The entry
conjectures:

  a(n) = prime(n)^2 for infinitely many n.

`main` states that the set of such `n` is infinite. `λ` is `ArithmeticFunction.carmichael`; for
`k ≥ 1`, `λ(k) ≤ k`, so `k - λ(k)` is exact there (for `k = 0` it is `0`, which is never a prime).
`a n` is the `sInf` of the admissible `k` (`k = prime(n)^2` is always admissible, since
`λ(p^2) = p(p - 1)`). `prime(k)` is `Nat.nth Nat.Prime (k - 1)`.
-/

namespace OMA.S_oeis_a277312

/-- `prime n` is the `n`-th prime, 1-indexed (`prime 1 = 2`). -/
noncomputable def prime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- OEIS A277312: the least `k` with `k - λ(k) = prime(n)`. -/
noncomputable def a (n : ℕ) : ℕ := sInf {k : ℕ | k - ArithmeticFunction.carmichael k = prime n}

end OMA.S_oeis_a277312

-- Problem: A277312: Smallest k such that k - lambda(k) = prime(n), where lambda(k) = A002322(k).
-- Upstream: formal-conjectures statements/oeis-a277312.lean:0 (declaration OMA.S_oeis_a277312.main)

-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.A277312

open ArithmeticFunction Finset Filter Topology OMA.S_oeis_a277312

/-- A representation by two distinct odd primes. -/
def PairRep (p : ℕ) : Prop :=
  ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ 2 ∧ r ≠ 2 ∧ q ≠ r ∧ q*r - carmichael (q*r) = p

lemma lam_prime {q : ℕ} (hq : q.Prime) (ho : q ≠ 2) :
    carmichael q = q - 1 := by
  simpa [Nat.totient_prime hq] using carmichael_pow_of_prime_ne_two 1 hq ho

lemma pair_arith {p q r : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hq2 : q ≠ 2) (hr2 : r ≠ 2) (hne : q ≠ r)
    (he : q*r - carmichael (q*r) = p) :
    q*r < 2*p ∧ ∀ s : ℕ, 2^s ∣ p-1 → 2^s ∣ q-1 ∧ 2^s ∣ r-1 := by
  rw [carmichael_mul ((Nat.coprime_primes hq hr).mpr hne), lam_prime hq hq2,
    lam_prime hr hr2] at he
  let g := Nat.gcd (q-1) (r-1)
  let u := (q-1)/g
  let v := (r-1)/g
  have oq := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
  have or' := Nat.odd_iff.mp (hr.odd_of_ne_two hr2)
  have q2 := hq.two_le
  have r2 := hr.two_le
  have g2 : 2 ∣ g := Nat.dvd_gcd (by omega) (by omega)
  have gp : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have ge : 2 ≤ g := Nat.le_of_dvd gp g2
  have hu : g*u = q-1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have hv : g*v = r-1 := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have hc : u.Coprime v := Nat.coprime_div_gcd_div_gcd gp
  have hl : Nat.lcm (q-1) (r-1) = g*u*v := by
    apply Nat.eq_of_mul_eq_mul_left gp
    calc
      g * Nat.lcm (q-1) (r-1) = (q-1)*(r-1) := Nat.gcd_mul_lcm .. 
      _ = g*(g*u*v) := by rw [← hu, ← hv]; ring
  rw [hl] at he
  have hqr : q*r = (g*u+1)*(g*v+1) := by rw [hu, hv, Nat.sub_add_cancel (by omega),
    Nat.sub_add_cancel (by omega)]
  have hb : 2*(g*u*v) < q*r := by
    rw [hqr]
    nlinarith [Nat.mul_le_mul_right (g*u*v) ge]
  constructor
  · omega
  intro s hs
  let t := u+v+(g-1)*u*v
  have ht : p-1 = g*t := by
    have hh : q*r = g*t + 1 + g*u*v := by
      rw [hqr]
      unfold t
      nth_rw 1 [show g = (g-1)+1 by omega]
      generalize hg : g - 1 = d
      have hgd : g = d + 1 := by omega
      rw [hgd]
      ring
    omega
  have hodd : Odd t := by
    have hn : ¬ (2 ∣ u ∧ 2 ∣ v) := by
      rintro ⟨h1,h2⟩
      have hd := Nat.dvd_gcd h1 h2
      rw [hc.gcd_eq_one] at hd
      omega
    have hg : (g-1)%2 = 1 := by omega
    rw [Nat.odd_iff]
    unfold t
    rcases (show u%2 = 0 ∨ u%2 = 1 by omega) with h|h <;>
      rcases (show v%2 = 0 ∨ v%2 = 1 by omega) with j|j <;>
      first | omega | simp [Nat.add_mod, Nat.mul_mod, h, j, hg]
  rw [ht] at hs
  have hd := ((Nat.coprime_two_left.mpr hodd).pow_left s).dvd_of_dvd_mul_right hs
  exact ⟨hd.trans (Nat.gcd_dvd_left ..), hd.trans (Nat.gcd_dvd_right ..)⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ab3c0e38b9ca5763f4f08210db83dd76c86b73a5/proofs/oeis-a346509.lean#L9-L101
private lemma not_summable_prime_recip_mod {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) :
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
def progression (s x : ℕ) : Finset ℕ :=
  (range x).filter fun n => n.Prime ∧ 2^s ∣ n-1

lemma mem_progression {s x n : ℕ} :
    n ∈ progression s x ↔ n < x ∧ n.Prime ∧ 2^s ∣ n-1 := by
  simp [progression]

noncomputable def mass (S : Finset ℕ) : ℝ := ∑ n ∈ S, 1 / (n : ℝ)

lemma mass_unbounded (s : ℕ) (c : ℝ) : ∃ x, c < mass (progression s x) := by
  by_contra! h
  apply not_summable_prime_recip_mod (isUnit_one (M := ZMod (2^s)))
  apply summable_of_sum_range_le (c := c) (fun n => by split <;> positivity)
  intro x
  apply le_trans _ (h x)
  unfold mass progression
  rw [sum_filter]
  apply sum_le_sum
  intro n _
  by_cases hp : n.Prime
  · have he : (n : ZMod (2^s)) = 1 ↔ 2^s ∣ n-1 := by
      rw [← Nat.modEq_iff_dvd' hp.one_lt.le, ← ZMod.natCast_eq_natCast_iff]
      simp [eq_comm]
    simp only [he, le_refl]
  · simp [hp]

open scoped Classical in
lemma mass_pairs (s x : ℕ) :
    mass ((progression s x).filter PairRep) ≤ 2 * mass (progression s x)^2 := by
  classical
  let S := progression s x
  let A := S.filter PairRep
  let F (t : ℕ × ℕ) := t.1*t.2 - carmichael (t.1*t.2)
  let w (t : ℕ × ℕ) := 2 * (1/(t.1:ℝ) * (1/(t.2:ℝ)))
  have step : ∀ p ∈ A, ∃ t ∈ S ×ˢ S, F t = p ∧ 1/(p:ℝ) ≤ w t := by
    intro p hp
    obtain ⟨hm,q,r,hq,hr,hq2,hr2,hne,he⟩ := mem_filter.mp hp
    obtain ⟨hx,hpr,hd⟩ := mem_progression.mp hm
    obtain ⟨hsize,hdiv⟩ := pair_arith hq hr hq2 hr2 hne he
    obtain ⟨dq,dr⟩ := hdiv s hd
    have hqp : q < p := by nlinarith [hq.pos, hr.two_le]
    have hrp : r < p := by nlinarith [hr.pos, hq.two_le]
    refine ⟨(q,r), mem_product.mpr ⟨mem_progression.mpr ⟨hqp.trans hx,hq,dq⟩,
      mem_progression.mpr ⟨hrp.trans hx,hr,dr⟩⟩, he, ?_⟩
    change 1/(p:ℝ) ≤ 2 * (1/(q:ℝ) * (1/(r:ℝ)))
    have := hpr.pos
    have := hq.pos
    have := hr.pos
    field_simp
    rw [mul_comm _ (2 : ℝ)]
    exact_mod_cast hsize.le
  choose! t ht using step
  have hinj : Set.InjOn t ↑A := by
    intro i hi j hj e
    exact (ht i hi).2.1.symm.trans ((congrArg F e).trans (ht j hj).2.1)
  calc
    mass A ≤ ∑ p ∈ A, w (t p) := sum_le_sum fun p hp => (ht p hp).2.2
    _ = ∑ u ∈ A.image t, w u := (sum_image hinj).symm
    _ ≤ ∑ u ∈ S ×ˢ S, w u := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun u _ _ => by unfold w; positivity)
      intro u hu
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
      exact (ht p hp).1
    _ = 2 * mass S ^ 2 := by
      rw [sum_product, mass, pow_two, sum_mul_sum]
      simp only [w, Finset.mul_sum]

lemma progression_gt {s x n : ℕ} (hn : n ∈ progression s x) : 2^s < n := by
  obtain ⟨_,hp,hd⟩ := mem_progression.mp hn
  have := Nat.le_of_dvd (show 0 < n-1 by have := hp.one_lt; omega) hd
  omega

lemma mass_cutoff (s : ℕ) (hs : 16 ≤ 2^s) :
    ∃ x, 1/8 < mass (progression s x) ∧ mass (progression s x) ≤ 3/16 := by
  classical
  have he := mass_unbounded s (1/8)
  refine ⟨Nat.find he, Nat.find_spec he, ?_⟩
  cases heq : Nat.find he with
  | zero => norm_num [mass, progression]
  | succ n =>
    have hn := le_of_not_gt (Nat.find_min he (show n < Nat.find he by omega))
    have hadd : mass (progression s (n+1)) = mass (progression s n) +
        (if n.Prime ∧ 2^s ∣ n-1 then 1/(n:ℝ) else 0) := by
      simp only [mass, progression, sum_filter, sum_range_succ]
    rw [hadd]
    split
    · rename_i hm
      have hn' : n ∈ progression s (n+1) := mem_progression.mpr ⟨by omega,hm⟩
      have h16 : (16:ℝ) ≤ n := by exact_mod_cast hs.trans (progression_gt hn').le
      have hf : 1/(n:ℝ) ≤ 1/16 := one_div_le_one_div_of_le (by norm_num) h16
      linarith
    · linarith

lemma large_block (B d : ℕ) :
    ∃ S : Finset ℕ, 1/32 < mass S ∧
      ∀ p ∈ S, B < p ∧ p.Prime ∧ 2^d ∣ p-1 ∧ ¬ PairRep p := by
  classical
  let s := B + d + 16
  have hs : s < 2^s := Nat.lt_two_pow_self
  have hB : B < 2^s := by unfold s at *; omega
  obtain ⟨x,hl,hu⟩ := mass_cutoff s (by unfold s at *; omega)
  refine ⟨(progression s x).filter (fun p => ¬ PairRep p), ?_, ?_⟩
  · have hspl : mass ((progression s x).filter PairRep) +
        mass ((progression s x).filter (fun p => ¬ PairRep p)) = mass (progression s x) :=
      sum_filter_add_sum_filter_not _ _ _
    have hnum : ∀ a b c : ℝ, 1/8 < a → a ≤ 3/16 → b ≤ 2*a^2 → b+c = a → 1/32 < c := by
      intro a b c h1 h2 h3 h4
      nlinarith only [h1,h2,h3,h4]
    exact hnum _ _ _ hl hu (mass_pairs s x) hspl
  · intro p hp
    obtain ⟨hm,hn⟩ := mem_filter.mp hp
    obtain ⟨_,hpr,hd⟩ := mem_progression.mp hm
    exact ⟨hB.trans (progression_gt hm), hpr,
      (pow_dvd_pow 2 (show d ≤ s by unfold s; omega)).trans hd, hn⟩

open scoped Classical in
theorem noPairs_diverges (d : ℕ) :
    ¬ Summable (fun p : ℕ =>
      if p.Prime ∧ 2^d ∣ p-1 ∧ ¬ PairRep p then 1/(p:ℝ) else 0) := by
  classical
  intro h
  obtain ⟨T,ht⟩ := summable_iff_vanishing_norm.mp h (1/32) (by norm_num)
  obtain ⟨S,hs,hm⟩ := large_block (T.sup id) d
  have hd : Disjoint S T := disjoint_left.mpr fun p hp ht =>
    (not_le.mpr (hm p hp).1) (le_sup (f := id) ht)
  have hh := ht S hd
  have he : (∑ p ∈ S, if p.Prime ∧ 2^d ∣ p-1 ∧ ¬ PairRep p then 1/(p:ℝ) else 0)
      = mass S := sum_congr rfl fun p hp => if_pos (hm p hp).2
  rw [he, Real.norm_eq_abs] at hh
  exact (not_le.mpr hs) ((le_abs_self _).trans hh.le)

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

lemma short_window {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hpair : ¬ PairRep p) (hk : k < p^2) (he : k - carmichael k = p) :
    p < k ∧ 3*k < 4*p ∧ Odd k ∧ Squarefree k ∧
    ∃ m q : ℕ, 2 < m ∧ ¬ m.Prime ∧ q.Prime ∧ q ≠ 2 ∧ k = m*q := by
  obtain ⟨hpk,ho,hs,hn⟩ := witness_shape hp hp2 hk he
  have hp' := hp.two_le
  obtain ⟨m,q,hm,hq,hq2,rfl⟩ := factor_composite (by omega) ho hn
  have hc := Nat.coprime_of_squarefree_mul hs
  have hnp : ¬ m.Prime := by
    intro hmp
    exact hpair ⟨m,q,hmp,hq,by omega,hq2,(Nat.coprime_primes hmp hq).mp hc,he⟩
  refine ⟨hpk,?_,ho,hs,m,q,hm,hnp,hq,hq2,rfl⟩
  have hl := two_lam_lt hm (Nat.odd_mul.mp ho).1 hs.of_mul_left hnp
  obtain ⟨h,hh,hb,heq⟩ := cofactor hm hq hq2 hc
  have hh' : 4*h < m := by omega
  have ht : 4*carmichael (m*q) < m*q := by
    rw [heq, ← mul_assoc]
    exact Nat.mul_lt_mul_of_lt_of_le hh' (Nat.sub_le ..) (by have := hq.two_le; omega)
  omega

/-- Every prime factor determines a modulus between its cofactor and twice that cofactor.
The least residue of p modulo that integer is exactly the cofactor. -/
lemma cofactor_residue {p m q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : m*q < p^2) (he : m*q - carmichael (m*q) = p) (hq : q.Prime) :
    2 < m ∧ ∃ d : ℕ, d < m ∧ m < 2*d ∧ p % (2*d) = m ∧ p = d*(q-1)+m := by
  obtain ⟨hpk,ho,hs,hn⟩ := witness_shape hp hp2 hk he
  obtain ⟨hm',hq'⟩ := Nat.odd_mul.mp ho
  have hm : 2 < m := by
    have hne : m ≠ 1 := by rintro rfl; simp [hq] at hn
    rw [Nat.odd_iff] at hm'
    omega
  have hq2 : q ≠ 2 := by rw [Nat.odd_iff] at hq'; omega
  obtain ⟨h,hh,hb,hc⟩ := cofactor hm hq hq2 (Nat.coprime_of_squarefree_mul hs)
  have hl := hb.trans_lt (lam_lt (by omega))
  have q2 := hq.two_le
  have eq : p = (m-h)*(q-1)+m := by
    rw [Nat.sub_mul, Nat.mul_sub m q, mul_one]
    rw [hc] at he
    have hx := Nat.mul_le_mul_right (q-1) (show h ≤ m by omega)
    rw [Nat.mul_sub m q, mul_one] at hx
    have hy : m ≤ m*q := Nat.le_mul_of_pos_right m hq.pos
    omega
  refine ⟨hm,m-h,by omega,by omega,?_,eq⟩
  obtain ⟨a,ha⟩ : 2 ∣ q-1 := by rw [Nat.odd_iff] at hq'; omega
  rw [eq, ha, ← mul_assoc, mul_comm (m-h) 2, add_comm, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (by omega)]

lemma exclude_small {p m q B : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : m*q < p^2) (he : m*q - carmichael (m*q) = p) (hq : q.Prime)
    (hB : p ≡ 1 [MOD 2 * B.factorial]) : B+1 < m := by
  obtain ⟨hm,d,hd,hmd,hres,-⟩ := cofactor_residue hp hp2 hk he hq
  by_contra! h
  have hm' := hB.of_dvd (Nat.mul_dvd_mul_left 2 (Nat.dvd_factorial
    (show 0 < d by omega) (show d ≤ B by omega)))
  change p % (2*d) = 1 % (2*d) at hm'
  rw [hres, Nat.mod_eq_of_lt (by omega)] at hm'
  omega

lemma exists_excluding_small (B N : ℕ) :
    ∃ p > N, p.Prime ∧ ∀ m q : ℕ, m*q < p^2 →
      m*q - carmichael (m*q) = p → q.Prime → B+1 < m := by
  obtain ⟨p,hp,hl,hB⟩ := Nat.exists_prime_gt_modEq_one (N+2)
    (show 2 * B.factorial ≠ 0 by positivity)
  exact ⟨p,by omega,hp,fun _ _ hk he hq => exclude_small hp (by omega) hk he hq hB⟩

def Residual (p : ℕ) : Prop :=
  ∃ k : ℕ, p < k ∧ 3*k < 4*p ∧ Odd k ∧ Squarefree k ∧ k - carmichael k = p ∧
    ∃ m q : ℕ, 2 < m ∧ ¬ m.Prime ∧ q.Prime ∧ q ≠ 2 ∧ k = m*q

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

lemma main_of_residual
    (h : ∀ B : ℕ, ∃ p > B, p.Prime ∧ ¬ PairRep p ∧ ¬ Residual p) :
    {n : ℕ | 1 ≤ n ∧ a n = prime n ^ 2}.Infinite := by
  apply Set.Infinite.of_image prime
  rw [Set.infinite_iff_exists_gt]
  intro B
  obtain ⟨p,hpB,hp,hn,hr⟩ := h (B+2)
  refine ⟨p, index_of_clean hp (by omega) ?_, by omega⟩
  intro k hk he
  obtain ⟨hl,hu,ho,hs,hf⟩ := short_window hp (by omega) hn hk he
  exact hr ⟨k,hl,hu,ho,hs,he,hf⟩

open scoped Classical in
lemma main_of_summable_residual (d : ℕ)
    (h : Summable (fun p : ℕ =>
      if p.Prime ∧ 2^d ∣ p-1 ∧ ¬ PairRep p ∧ Residual p then 1/(p:ℝ) else 0)) :
    {n : ℕ | 1 ≤ n ∧ a n = prime n ^ 2}.Infinite := by
  classical
  apply main_of_residual
  intro B
  by_contra! hf
  obtain ⟨T,ht⟩ := summable_iff_vanishing_norm.mp h (1/32) (by norm_num)
  obtain ⟨S,hs,hm⟩ := large_block (max B (T.sup id)) d
  have hd : Disjoint S T := disjoint_left.mpr fun p hp ht =>
    (not_le.mpr (hm p hp).1) ((le_sup (f := id) ht).trans (le_max_right ..))
  have hh := ht S hd
  have he : (∑ p ∈ S, if p.Prime ∧ 2^d ∣ p-1 ∧ ¬ PairRep p ∧ Residual p
      then 1/(p:ℝ) else 0) = mass S := by
    apply sum_congr rfl
    intro p hp
    obtain ⟨hl,hp',hd',hn⟩ := hm p hp
    exact if_pos ⟨hp',hd',hn,hf p ((le_max_left ..).trans_lt hl) hp' hn⟩
  rw [he, Real.norm_eq_abs] at hh
  exact (not_le.mpr hs) ((le_abs_self _).trans hh.le)
