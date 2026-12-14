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

theorem inv_antitoneOn_pos {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    AntitoneOn (fun x:R ↦ x⁻¹) (Set.Ioi 0) := by
  convert inv_sub_antitoneOn_gt (R:=R) 0; ring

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

theorem log_le_sum_inv (y : ℝ) (hy : 1 ≤ y) :
    Real.log y ≤ ∑ d ∈ Finset.Icc 1 (⌊y⌋₊), (d:ℝ)⁻¹ := by
  calc _ ≤ Real.log ↑(Nat.floor y + 1) := ?_
       _ ≤ _ := ?_
  · gcongr
    apply (le_ceil y).trans
    norm_cast
    exact ceil_le_floor_add_one y
  · apply log_add_one_le_sum_inv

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

/-- An interval sieve with weights indexed by the part of the polynomial value
    supported on the sieving primes. -/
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

/-- A union of residue classes in a finite interval has rounding error at most
    the number of classes. -/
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

/-- Chinese remaindering identifies the allowed residue classes for a squarefree
    modulus with the independent choices for its prime factors. -/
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

/-- The unique root of a nonconstant linear polynomial modulo a prime. -/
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

/-- Divisors of a squarefree positive integer enumerate its subsets of primes. -/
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

/-- The upper sieve can use the full local Euler product whenever the
    omitted divisor weights are collectively at most half that product. -/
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

/-- The sieve denominator retains a positive fraction of the local Euler product
    when the sieve level is a fixed sufficiently large power of the prime cutoff. -/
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

theorem singlePrimeWeight_nonneg (p : ℕ) : 0 ≤ singlePrimeWeight p := by
  unfold singlePrimeWeight
  positivity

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

def oddPrimesLE (V : ℕ) := (Nat.primesLE V).erase 2
def oddPrimorial (V : ℕ) := ∏ p ∈ oddPrimesLE V, p
def pairRootCount (a b p : ℕ) : ℕ := if p ∣ a*b then 1 else 2

theorem oddPrimorial_sqfree (V : ℕ) : Squarefree (oddPrimorial V) := by
  apply (squarefree_primorial V).squarefree_of_dvd
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset _ _)

theorem oddPrimorial_factors (V : ℕ) :
    (oddPrimorial V).primeFactors = oddPrimesLE V :=
  Nat.primeFactors_prod fun _ hp => (Nat.mem_primesLE.mp (Finset.mem_of_mem_erase hp)).2

theorem pairRootCount_bounds (a b V : ℕ) {p : ℕ} (hp : p.Prime)
    (hd : p ∣ oddPrimorial V) : 0 < pairRootCount a b p ∧ pairRootCount a b p < p := by
  have hpm := Nat.mem_primeFactors.mpr ⟨hp,hd,(oddPrimorial_sqfree V).ne_zero⟩
  rw [oddPrimorial_factors] at hpm
  have h2 := (Finset.mem_erase.mp hpm).1
  have hp2 := hp.two_le
  unfold pairRootCount
  split_ifs <;> omega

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

theorem pairEulerProduct_ge {a b V : ℕ} (hab : (a*b) ≠ 0) (hV : 2 ≤ V) :
    (Real.log (V : ℝ))^2 * ((a*b).totient : ℝ) / ((a*b : ℕ) : ℝ) / 4 ≤
      ∏ p ∈ oddPrimesLE V, (1 - (pairRootCount a b p : ℝ) / p)⁻¹ := by
  let P := oddPrimesLE V
  let α := primeEulerFactor
  let δ := fun p : ℕ => if p ∣ a*b then α p else 1
  have hp (p : ℕ) (h : p ∈ P) : p.Prime ∧ 3 ≤ p := by
    obtain ⟨hn2,hm⟩ := Finset.mem_erase.mp h
    have hp := (Nat.mem_primesLE.mp hm).2
    have hp2 := hp.two_le
    exact ⟨hp,by omega⟩
  have hα (p : ℕ) (h : p ∈ P) : 0 < α p ∧ α p ≤ 1 := primeEulerFactor_bounds (hp p h).1
  have hprod :
      (∏ p ∈ P, (α p)⁻¹)^2 * ∏ p ∈ P, δ p ≤
        ∏ p ∈ P, (1 - (pairRootCount a b p : ℝ) / p)⁻¹ := by
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod
    · intro p h; dsimp [δ]; split_ifs <;> positivity [(hα p h).1]
    · intro p h
      have hpR : (3:ℝ) ≤ p := by exact_mod_cast (hp p h).2
      have hp0 : (0:ℝ)<p := by linarith
      by_cases hpab : p ∣ a*b
      · simp only [pairRootCount,δ,if_pos hpab,Nat.cast_one]
        rw [inv_pow, show 1-(1:ℝ)/p = α p by simp only [α,primeEulerFactor,one_div]]
        field_simp [(hα p h).1.ne']
        rfl
      · simp only [pairRootCount,δ,if_neg hpab,Nat.cast_ofNat,mul_one,inv_pow]
        have hgap : 0 < 1-(2:ℝ)/p := sub_pos.mpr ((div_lt_one hp0).mpr (by linarith))
        apply inv_anti₀ hgap
        dsimp [α,primeEulerFactor]
        rw [div_eq_mul_inv]
        nlinarith [sq_nonneg ((p:ℝ)⁻¹)]
  have hδ : (∏ p ∈ (a*b).primeFactors, α p) ≤ ∏ p ∈ P, δ p := by
    have he : P.filter (fun p => p ∣ a*b) = P ∩ (a*b).primeFactors := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_inter,Nat.mem_primeFactors]
      exact ⟨fun ⟨h,hpab⟩ => ⟨h,(hp p h).1,hpab,hab⟩,fun ⟨h,_,hpab,_⟩ => ⟨h,hpab⟩⟩
    dsimp [δ]
    rw [← Finset.prod_filter,he]
    apply Finset.prod_le_prod_of_subset_of_le_one Finset.inter_subset_right
    · intro p hp; exact (primeEulerFactor_bounds (Nat.prime_of_mem_primeFactors hp)).1.le
    · intro p hp _; exact (primeEulerFactor_bounds (Nat.prime_of_mem_primeFactors hp)).2
  have h2mem : 2 ∈ Nat.primesLE V := Nat.mem_primesLE.mpr ⟨hV,Nat.prime_two⟩
  have he2 : (α 2)⁻¹ * ∏ p ∈ P, (α p)⁻¹ =
      ∏ p ∈ Nat.primesLE V, (α p)⁻¹ := Finset.mul_prod_erase _ (fun p => (α p)⁻¹) h2mem
  have hh : (α 2)⁻¹ = 2 := by norm_num [α,primeEulerFactor]
  have hpl : Real.log (V : ℝ) / 2 ≤ ∏ p ∈ P, (α p)⁻¹ := by
    have h := primeEulerProduct_ge V
    change Real.log (V : ℝ) ≤ ∏ p ∈ Nat.primesLE V, (α p)⁻¹ at h
    rw [← he2,hh] at h
    linarith
  have hlog : 0 ≤ Real.log (V : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ V by omega))
  have hmain : (Real.log (V : ℝ)/2)^2 * (∏ p ∈ (a*b).primeFactors, α p) ≤
      (∏ p ∈ P, (α p)⁻¹)^2 * ∏ p ∈ P, δ p := by
    apply mul_le_mul (pow_le_pow_left₀ (by positivity) hpl _) hδ
    · exact Finset.prod_nonneg (fun _ hp => (primeEulerFactor_bounds (Nat.prime_of_mem_primeFactors hp)).1.le)
    · positivity
  refine le_trans ?_ (hmain.trans hprod)
  rw [totient_cast_euler]
  have hne : (((a*b : ℕ) : ℝ)) ≠ 0 := by exact_mod_cast hab
  field_simp
  dsimp [α]
  apply le_of_eq
  ring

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

/-- Existential form (keeps the huge constant hidden). -/
lemma exists_card_divisors_pow_le {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ m : ℕ, m.divisors.card ^ k ≤ C * m :=
  ⟨(k ^ k) ^ (2 ^ k), Nat.one_le_pow _ _ (Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))),
    fun m => card_divisors_pow_le' hk m⟩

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
private def products (A : Finset ℕ) : ℕ → Finset ℕ
  | 0 => {1}
  | k+1 => (A ×ˢ products A k).image (fun t => t.1*t.2)

private lemma prod_mem_products {A s : Finset ℕ} {f : ℕ → ℕ} (hf : ∀ p ∈ s, f p ∈ A) :
    ∏ p ∈ s, f p ∈ products A s.card := by
  induction s using Finset.induction_on with
  | empty => simp [products]
  | @insert p s hp ih =>
    rw [card_insert_of_notMem hp,prod_insert hp,products]
    apply mem_image.mpr
    exact ⟨(f p, ∏ i ∈ s, f i), mem_product.mpr ⟨hf _ (mem_insert_self ..),
      ih (fun i hi => hf i (mem_insert_of_mem hi))⟩,rfl⟩

private lemma products_mono {A : Finset ℕ} (hA : 1 ∈ A) : Monotone (products A) := by
  apply monotone_nat_of_le_succ
  intro k x hx
  exact mem_image.mpr ⟨(1,x),mem_product.mpr ⟨hA,hx⟩,one_mul x⟩

private lemma sum_products (A : Finset ℕ) (k : ℕ) :
    (∑ d ∈ products A k, weight d) ≤ (∑ d ∈ A, weight d)^k := by
  induction k with
  | zero => simp [products,weight]
  | succ k ih =>
    unfold products
    refine (Finset.sum_image_le_of_nonneg (fun _ _ => by unfold weight; positivity)).trans ?_
    rw [Finset.sum_product, _root_.pow_succ']
    simp only [weight, Nat.cast_mul, mul_inv]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul]
    apply mul_le_mul_of_nonneg_left ih
    exact sum_nonneg fun _ _ => by positivity

def cofactors (X V R : ℕ) := (Icc 3 (X / V^1000)).filter fun m =>
  m ∈ products (insert 1 (Nat.primesLE X)) R ∧ Squarefree m ∧ m.primeFactors.card ≤ R

lemma mem_cofactors {m X V R : ℕ} (hm : 2 < m) (hs : Squarefree m)
    (hR : m.primeFactors.card ≤ R) (hV : 0 < V) (hX : m * V^1000 ≤ X) :
    m ∈ cofactors X V R := by
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hm,(Nat.le_div_iff_mul_le (by positivity)).mpr hX⟩,?_,hs,hR⟩
  have hle := (Nat.le_mul_of_pos_right m (pow_pos hV 1000)).trans hX
  apply products_mono (mem_insert_self ..) hR
  have hmem : ∀ p ∈ m.primeFactors, id p ∈ insert 1 (Nat.primesLE X) := by
    intro p hp
    exact mem_insert_of_mem (Nat.mem_primesLE.mpr
      ⟨(Nat.le_of_mem_primeFactors hp).trans hle, prime_of_mem_primeFactors hp⟩)
  simpa [Nat.prod_primeFactors_of_squarefree hs] using prod_mem_products hmem

lemma cofactors_sum (X V R : ℕ) (hX : 2 ≤ X) :
    ∑ m ∈ cofactors X V R, (m:ℝ)⁻¹ ≤ W X ^ R := by
  let A := insert 1 (Nat.primesLE X)
  have hs : (∑ p ∈ Nat.primesLE X, (p:ℝ)⁻¹) ≤ Real.log (1+Real.log X) + 6 := by
    refine le_trans (sum_le_sum ?_) (sum_singlePrimeWeight_le hX)
    intro p hp
    have hp2 := (Nat.mem_primesLE.mp hp).2.two_le
    exact inv_anti₀ (by exact_mod_cast (show 0 < p-1 by omega) : (0:ℝ) < ↑(p-1:ℕ))
      (by exact_mod_cast Nat.sub_le p 1)
  have ha : (∑ p ∈ A, weight p) ≤ W X := by
    have h1 : 1 ∉ Nat.primesLE X := by simp [Nat.mem_primesLE, Nat.not_prime_one]
    simp only [A, sum_insert h1, weight, Nat.cast_one, inv_one]
    linarith [W_large (show 1 ≤ X by omega)]
  refine le_trans ?_ ((sum_products A R).trans (pow_le_pow_left₀
    (sum_nonneg fun _ _ => by unfold weight; positivity) ha R))
  exact sum_le_sum_of_subset_of_nonneg (fun _ hp => (mem_filter.mp hp).2.1)
    (fun _ _ _ => by positivity)

noncomputable def coMass (X V R : ℕ) : ℝ :=
  ∑ m ∈ cofactors X V R, (m:ℝ)⁻¹

lemma coMass_nonneg (X V R : ℕ) : 0 ≤ coMass X V R :=
  sum_nonneg fun _ _ => by positivity

lemma coMass_sq (X V R : ℕ) :
    coMass X V R ≤ 2^R * ∏ p ∈ Nat.primesLE X, (1 + (2:ℝ)⁻¹ * (p:ℝ)⁻¹) := by
  let A := cofactors X V R
  let w (s : Finset ℕ) := ∏ p ∈ s, (2:ℝ)⁻¹ * (p:ℝ)⁻¹
  have hf (m : ℕ) (hm : m ∈ A) : Squarefree m ∧ m.primeFactors.card ≤ R :=
    (mem_filter.mp hm).2.2
  have hi : Set.InjOn Nat.primeFactors ↑A := by
    intro i h j h' he
    rw [← Nat.prod_primeFactors_of_squarefree (hf i h).1,
      ← Nat.prod_primeFactors_of_squarefree (hf j h').1, he]
  have hs : A.image Nat.primeFactors ⊆ (Nat.primesLE X).powerset := by
    intro s h
    obtain ⟨m,hm,rfl⟩ := mem_image.mp h
    have hu : m ≤ X := (mem_Icc.mp (mem_filter.mp hm).1).2.trans (Nat.div_le_self ..)
    exact mem_powerset.mpr fun p hp =>
      Nat.mem_primesLE.mpr ⟨(le_of_mem_primeFactors hp).trans hu,prime_of_mem_primeFactors hp⟩
  rw [prod_one_add]
  calc
    coMass X V R ≤ ∑ m ∈ A, (2:ℝ)^R * w m.primeFactors := by
      apply sum_le_sum
      intro m hm
      have hh : w m.primeFactors = ((2:ℝ)^m.primeFactors.card)⁻¹ * (m:ℝ)⁻¹ := by
        unfold w
        rw [prod_mul_distrib,prod_const,inv_pow,prod_inv_distrib,← Nat.cast_prod]
        simp [Nat.prod_primeFactors_of_squarefree (hf m hm).1]
      rw [hh, ← mul_assoc, ← div_eq_mul_inv]
      apply le_mul_of_one_le_left (by positivity)
      exact (one_le_div (by positivity)).mpr (pow_le_pow_right₀ (by norm_num) (hf m hm).2)
    _ = 2^R * ∑ s ∈ A.image Nat.primeFactors, w s := by rw [sum_image hi, mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hs
      fun s _ _ => prod_nonneg fun _ _ => by positivity) (by positivity)

lemma coMass_bound {X V R : ℕ} (hX : 2 ≤ X) :
    (coMass X V R)^2 ≤ ((2:ℝ)^R)^2 * (Real.exp 4 * (1 + Real.log X)) := by
  refine (pow_le_pow_left₀ (coMass_nonneg ..) (coMass_sq X V R) 2).trans ?_
  rw [mul_pow, ← prod_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine le_trans ?_ (primeEulerProduct_le hX)
  apply prod_le_prod (fun _ _ => sq_nonneg _)
  intro p hp
  have hh := (primeEulerFactor_bounds (mem_primesLE.mp hp).2).1
  unfold primeEulerFactor at hh
  rw [← one_div (1-(p:ℝ)⁻¹), le_div_iff₀ hh]
  have h0 : 0 ≤ (p:ℝ)⁻¹ := by positivity
  nlinarith [sq_nonneg (p:ℝ)⁻¹, pow_nonneg h0 3]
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

def cover (X V R : ℕ) := anyCover X V (cofactors X V R)

lemma coprime_big {p E V : ℕ} (hp : p.Prime) (h : V < p) : (modulus E V).Coprime p := by
  apply Nat.Coprime.symm
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  have hm := Nat.mem_primeFactors.mpr ⟨hp,hd,(modulus_sqfree E V).ne_zero⟩
  rw [good_factors] at hm
  exact h.not_ge (good_mem hm).2.1

lemma row_mem_prime {p k X V : ℕ} (hV : 2 ≤ V) (hp : p.Prime) (hpV : V < p)
    (hpk : p < k) (hX : k ≤ X) (hs : Squarefree k)
    (he : k - carmichael k = p) (hn : ¬ k.Prime)
    (hqex : ∃ q ∈ k.primeFactors, V^1000 < q)
    : ∃ m ∈ Icc 3 (X / V^1000), Squarefree m ∧
      ∃ q, q.Prime ∧ k=m*q ∧ ∃ g ∈ divs X m, g = Nat.gcd (carmichael m) (q-1) ∧ p ∈ row X V m g := by
  obtain ⟨q,hqk,hqV⟩ := hqex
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
    ((Nat.mul_le_mul_left m hqV.le).trans hX)⟩,hs.of_mul_left,q,hq,rfl,g,hgd,rfl,
    mem_image.mpr ⟨t,mem_filter.mpr ⟨?_,?_⟩,hpt⟩⟩
  · rw [mem_range,Nat.lt_succ_iff,Nat.le_div_iff_mul_le (by positivity)]
    rw [mul_comm, mul_assoc, show g*t = q-1 by omega]
    exact (Nat.mul_le_mul_left _ (Nat.sub_le ..)).trans hX
  · change (modulus _ _).Coprime ((g*t+1)*(b*t+m))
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

lemma cover_mem {p k X V R : ℕ} (hV : 2 ≤ V) (hp : p.Prime) (hpV : V < p)
    (hpk : p < k) (hX : k ≤ X) (hs : Squarefree k) (hR : k.primeFactors.card ≤ R)
    (he : k - carmichael k = p) (hk : (V^1000)^R < k) (hn : ¬ k.Prime) :
    p ∈ cover X V R := by
  have hV' : 0 < V := by omega
  obtain ⟨q,hqk,hqV⟩ : ∃ q ∈ k.primeFactors, V^1000 < q := by
    by_contra! h
    have hb := prod_le_pow_card k.primeFactors id (V^1000) h
    simp only [id_eq, Nat.prod_primeFactors_of_squarefree hs] at hb
    exact hk.not_ge (hb.trans (Nat.pow_le_pow_right (by positivity) hR))
  apply anyCover_mem hV hp hpV hpk hX hs he hn ⟨q,hqk,hqV⟩
  intro m hm hms hd hmul
  exact mem_cofactors hm hms ((card_le_card (Nat.primeFactors_mono hd hs.ne_zero)).trans hR) hV' hmul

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

lemma fibers_count {X V m : ℕ} (hX : 2 ≤ X) (hV : 2 ≤ V) (hm : 2 < m) (h : m ≤ X)
    (hτ : (divs X m).card ≤ V^350) :
    (((divs X m).biUnion (row X V m)).card : ℝ) ≤
    (4 * X * W X ^ 3 / (Real.log V)^2) * (m:ℝ)⁻¹ + (V:ℝ)^990 := by
  refine le_trans (Nat.cast_le.mpr card_biUnion_le) ?_
  rw [Nat.cast_sum]
  refine (sum_le_sum (fun _ hd => row_count hX hV hm hd)).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  apply _root_.add_le_add
  · refine (mul_le_mul_of_nonneg_left (divs_count hX hm h) (by positivity :
      0 ≤ (4 * (X:ℝ) * W X ^ 2 / (Real.log V)^2) * (m:ℝ)⁻¹)).trans ?_
    exact le_of_eq (by ring)
  · have hc : ((divs X m).card:ℝ) ≤ (V:ℝ)^350 := by exact_mod_cast hτ
    exact (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (V:ℝ)^640)).trans
      (le_of_eq (by rw [← pow_add]))

lemma anyCover_count {X V : ℕ} (hX : 2 ≤ X) (hV : 2 ≤ V)
    (hτ : ∀ m ≤ X, (divs X m).card ≤ V^350) {A : Finset ℕ} (ha : A ⊆ Icc 3 (X / V^1000)) :
    ((anyCover X V A).card : ℝ) ≤
    4 * X * W X ^ 3 * (∑ m ∈ A, (m:ℝ)⁻¹) / (Real.log V)^2 + (X:ℝ)/(V:ℝ)^10 := by
  have hV0 : 0 < V := by omega
  unfold anyCover
  refine le_trans (Nat.cast_le.mpr card_biUnion_le) ?_
  rw [Nat.cast_sum]
  have hstep (m : ℕ) (hm : m ∈ A) :
      (((divs X m).biUnion (row X V m)).card : ℝ) ≤
        (4 * X * W X ^ 3 / (Real.log V)^2) * (m:ℝ)⁻¹ + (V:ℝ)^990 := by
    obtain ⟨hl,hu⟩ := mem_Icc.mp (ha hm)
    have h := hu.trans (Nat.div_le_self ..)
    exact fibers_count hX hV hl h (hτ m h)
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


lemma cover_count {X V R : ℕ} (hX : 2 ≤ X) (hV : 2 ≤ V)
    (hτ : ∀ m ≤ X, (divs X m).card ≤ V^350) :
    ((cover X V R).card : ℝ) ≤
    4 * X * W X ^ 3 * coMass X V R / (Real.log V)^2 + (X:ℝ)/(V:ℝ)^10 := by
  exact anyCover_count hX hV hτ (filter_subset _ _)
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

lemma mass_fourth {R V X : ℕ} (hX : 2 ≤ X) (h : (2:ℝ)^(4*R) ≤ Real.log X) :
    coMass X V R ^ 4 ≤ (2*Real.exp 4)^2 * (Real.log X)^3 := by
  have hlog : 1 ≤ Real.log X := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans h
  have ht := coMass_bound (V := V) (R := R) hX
  have hr : coMass X V R ^ 2 ≤ ((2:ℝ)^R)^2 * (2*Real.exp 4 * Real.log X) := by
    refine ht.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    nlinarith [Real.exp_pos 4]
  calc
    _ = (coMass X V R ^ 2)^2 := by ring
    _ ≤ (((2:ℝ)^R)^2 * (2*Real.exp 4 * Real.log X))^2 :=
      pow_le_pow_left₀ (by positivity) hr _
    _ = (2*Real.exp 4)^2 * (Real.log X)^2 * 2^(4*R) := by rw [mul_comm 4 R,pow_mul]; ring
    _ ≤ (2*Real.exp 4)^2 * (Real.log X)^2 * Real.log X :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

lemma weighted_eventually :
    ∀ᶠ R : ℕ in atTop,
    128 * (exponentR R:ℝ)^2 * W (sizeR R)^3 * coMass (sizeR R) (levelR R) R ≤
      Real.log (sizeR R) := by
  filter_upwards [size_tendsto.eventually (W_eventual 20
    (show 0 < (128:ℝ)^4*(2*Real.exp 4)^2 by positivity)),
    size_tendsto.eventually (eventually_ge_atTop 2)] with R h hx
  let X := sizeR R
  let V := levelR R
  have hlog := Real.log_pos (by exact_mod_cast hx : (1:ℝ) < X)
  have hwp := W_pos (show 1 ≤ X by omega)
  have hm := coMass_nonneg X V R
  have h' : (2:ℝ)^(4*R) ≤ Real.log X :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 4*R ≤ 4*(R+1) by omega)).trans
      (log_size_low R)
  have hb := mass_fourth (V := V) hx h'
  calc
    _ ≤ 128 * W X ^ 2 * W X ^ 3 * coMass X V R := by
      apply mul_le_mul_of_nonneg_right _ hm
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hwp.le _)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (exponent_le_W R) _) (by norm_num)
    _ ≤ Real.log X := by
      apply le_of_pow_le_pow_left₀ (show (4:ℕ) ≠ 0 by decide) hlog.le
      calc
        _ = (128:ℝ)^4 * W X ^ 20 * coMass X V R ^ 4 := by ring
        _ ≤ (128:ℝ)^4 * W X ^ 20 * ((2*Real.exp 4)^2 * (Real.log X)^3) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
        _ = ((128:ℝ)^4 * (2*Real.exp 4)^2 * W X ^ 20) * (Real.log X)^3 := by ring
        _ ≤ Real.log X * (Real.log X)^3 := mul_le_mul_of_nonneg_right h (by positivity)
        _ = _ := by ring

lemma bound_uniform :
    ∀ᶠ R : ℕ in atTop,
      ((cover (sizeR R) (levelR R) R).card : ℝ) + (sizeR R:ℝ) / levelR R <
        ((Nat.primesLE ⌊(sizeR R:ℝ)/2⌋₊).card:ℝ) := by
  filter_upwards [eventually_ge_atTop 4, size_tendsto.eventually prime_lower,
    log_size_upper, weighted_eventually] with R hR hp hu hw
  let A := exponentR R
  let V := levelR R
  let X := sizeR R
  have hv := level_ge R
  have hx : 2 ≤ X := hv.trans (Nat.le_self_pow (by unfold exponentR; omega) (levelR R))
  have hXpos : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hv1 : (1:ℝ) < V := by exact_mod_cast hv
  have hv0 : (0:ℝ) < V := by linarith
  have hvl := Real.log_pos hv1
  have hxl : 0 < Real.log X := Real.log_pos (by exact_mod_cast hx)
  have he : Real.log X = A*Real.log V := (log_sizes R).2
  have h1 : 64 * Real.log X ≤ V :=
    (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 64)).trans (log_size_level R)
  have h2 : (X:ℝ)/V ≤ X / (64 * Real.log X) :=
    div_le_div_of_nonneg_left hXpos.le (by positivity) h1
  have h3 : (X:ℝ)/(V:ℝ)^10 ≤ X / (64 * Real.log X) := by
    exact le_trans (div_le_div_of_nonneg_left hXpos.le hv0
      (le_self_pow₀ hv1.le (by decide))) h2
  have h4 : 4 * X * W X ^ 3 * coMass X V R / (Real.log V)^2 ≤ X / (32 * Real.log X) := by
    change 128*(A:ℝ)^2 * W X ^ 3 * coMass X V R ≤ Real.log X at hw
    rw [he] at hw ⊢
    have ha0 : (0:ℝ) < A := by unfold A exponentR; positivity
    have hw' : 128*(A:ℝ)*W X ^ 3 * coMass X V R ≤ Real.log V := by
      apply le_of_mul_le_mul_left _ ha0
      nlinarith only [hw]
    field_simp
    nlinarith only [hw']
  refine lt_of_lt_of_le ?_ hp
  refine lt_of_le_of_lt (add_le_add (cover_count (R := R) hx hv (fun _ h => divs_uniform hR h)) h2) ?_
  refine lt_of_le_of_lt (add_le_add_left (add_le_add h4 h3) _) ?_
  change (X:ℝ) / (32 * Real.log X) + X / (64 * Real.log X) + X / (64 * Real.log X)
    < X / (8 * Real.log X)
  field_simp
  norm_num

theorem avoids_growing_factors :
    ∀ᶠ R : ℕ in atTop, ∃ p > levelR R, p.Prime ∧ Real.log p ≤ (2:ℝ)^(5*R) ∧
      ∀ k < p^2, k - carmichael k = p → R < k.primeFactors.card := by
  filter_upwards [bound_uniform,log_size_upper] with R hc hu
  let A := exponentR R
  let V := levelR R
  have hv := level_ge R
  let X := V^A
  let P := Nat.primesLE ⌊(X:ℝ)/2⌋₊
  have hv0 : 0 < V := by omega
  have hsmall : V ≤ X/V := by
    rw [Nat.le_div_iff_mul_le hv0, ← sq]
    exact Nat.pow_le_pow_right hv0 (show 2 ≤ A by unfold A exponentR; omega)
  obtain ⟨p,hp,hout⟩ : ∃ p ∈ P, p ∉ cover X V R ∪ Icc 1 (X/V) := by
    by_contra! hn
    have hic : (Icc 1 (X/V)).card = X/V := by rw [Nat.card_Icc]; omega
    have hcard := (card_le_card (show P ⊆ cover X V R ∪ Icc 1 (X/V) from hn)).trans
      (card_union_le _ _)
    rw [hic] at hcard
    have hu : ((X/V:ℕ):ℝ) ≤ (X:ℝ)/V := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self X V
    exact hc.not_ge ((Nat.cast_le (α := ℝ) |>.mpr hcard).trans
      (by rw [Nat.cast_add]; exact add_le_add le_rfl hu))
  obtain ⟨hpl,hpr⟩ := Nat.mem_primesLE.mp hp
  rw [mem_union, not_or, mem_Icc] at hout
  have hp1 := hpr.one_lt
  have hgt : X/V < p := by omega
  have h2p : 2*p ≤ X := by
    have hf := (Nat.cast_le (α := ℝ) |>.mpr hpl).trans
      (Nat.floor_le (by positivity : 0 ≤ (X:ℝ)/2))
    exact_mod_cast (show 2*(p:ℝ) ≤ X by linarith)
  have hpu : Real.log p ≤ Real.log X := Real.log_le_log (by positivity)
    (by exact_mod_cast (show p ≤ X by omega))
  refine ⟨p,by omega,hpr,hpu.trans hu,?_⟩
  intro k hk he
  obtain ⟨hpk,ho,hs,hn⟩ := witness_shape hpr (by omega) hk he
  have hkl := two_lam_lt (by omega) ho hs hn
  have hpow : (V^1000)^R ≤ X/V := by
    rw [Nat.le_div_iff_mul_le hv0, ← pow_mul, ← pow_succ]
    exact Nat.pow_le_pow_right hv0 (show 1000*R+1 ≤ A by unfold A exponentR; omega)
  by_contra! hr
  exact hout.1 (cover_mem hv hpr (by omega) hpk (by omega) hs hr he (by omega) hn)

theorem avoids_bounded_factors (R B : ℕ) :
    ∃ p > B, p.Prime ∧ ∀ k < p^2, k - carmichael k = p → R < k.primeFactors.card := by
  obtain ⟨r,hr,hb,p,hp,hpr,_,ht⟩ := ((eventually_ge_atTop R).and
    ((level_tendsto.eventually (eventually_ge_atTop B)).and avoids_growing_factors)).exists
  exact ⟨p,hb.trans_lt hp,hpr,fun k hk he => hr.trans_lt (ht k hk he)⟩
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

/-- The remaining interval has relative length at most 2/(log p)^(1/5). -/
theorem narrow_window (B : ℕ) :
    ∃ p > B, p.Prime ∧ ∀ k < p^2, k - carmichael k = p →
      p < k ∧ (k-p:ℝ)^5 * Real.log p < (2*(p:ℝ))^5 := by
  obtain ⟨R,hR,hb,p,hp,hpr,hlog,h⟩ := ((eventually_ge_atTop 1).and
    ((level_tendsto.eventually (eventually_ge_atTop B)).and avoids_growing_factors)).exists
  have hp2 := (level_ge R).trans_lt hp
  refine ⟨p,hb.trans_lt hp,hpr,?_⟩
  intro k hk he
  obtain ⟨hpk,ho,hs,hn⟩ := witness_shape hpr (by omega) hk he
  have hlt := lam_many (by omega) ho hs (h k hk he)
  have hl := two_lam_lt (by omega) ho hs hn
  have hk2 : k < 2*p := by omega
  have hc : k-p = carmichael k := by omega
  have hlt' : (k:ℝ)-p ≥ 0 := sub_nonneg.mpr (by exact_mod_cast hpk.le)
  have hu : ((k:ℝ)-p) * 2^R < 2*p := by
    rw [← Nat.cast_sub hpk.le,hc,mul_comm]
    exact_mod_cast hlt.trans hk2
  refine ⟨hpk, ?_⟩
  calc
    _ ≤ ((k:ℝ)-p)^5 * 2^(5*R) := mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = (((k:ℝ)-p)*2^R)^5 := by rw [mul_pow,mul_comm 5 R,pow_mul]
    _ < _ := pow_lt_pow_left₀ hu (by positivity) (by decide)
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

/-- Elementary dyadic Chebyshev bound: `∑_{p ≤ U} log p / p ≤ 6 * log U + 3` for `U ≥ 1`. -/
theorem sum_prime_log_div_le {U : ℝ} (hU : 1 ≤ U) :
    ∑ p ∈ Nat.primesBelow (⌊U⌋₊ + 1), Real.log (p : ℝ) / (p : ℝ) ≤ 6 * Real.log U + 3 := by
  let K : ℕ := ⌊Real.log U / Real.log 2⌋₊ + 1
  have hU_lt : U < (2 : ℝ) ^ K := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlt : Real.log U / Real.log 2 < (K : ℝ) := by
      dsimp [K]; push_cast; exact Nat.lt_floor_add_one _
    have h1 : Real.log U < (K : ℝ) * Real.log 2 := (div_lt_iff₀ hlog2).mp hlt
    rw [← Real.log_pow] at h1
    exact (Real.log_lt_log_iff (by linarith) (by positivity)).mp h1
  have hfl_lt : ⌊U⌋₊ < 2 ^ K := by
    have : (⌊U⌋₊ : ℝ) < (2 : ℝ) ^ K := (Nat.floor_le (by linarith)).trans_lt hU_lt
    exact_mod_cast this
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
  have hcover : Nat.primesBelow (⌊U⌋₊ + 1) ⊆
      (range K).biUnion (fun k => (Nat.primesBelow (2 ^ (k + 1))).filter (fun p => 2 ^ k ≤ p)) := by
    intro p hp
    obtain ⟨hplt, hpr⟩ := Nat.mem_primesBelow.mp hp
    have hp_lt_2K : p < 2 ^ K := by omega
    have hlog_lt : Nat.log 2 p < K := Nat.log_lt_of_lt_pow hpr.ne_zero hp_lt_2K
    refine mem_biUnion.mpr ⟨Nat.log 2 p, mem_range.mpr hlog_lt, mem_filter.mpr
      ⟨Nat.mem_primesBelow.mpr ⟨Nat.lt_pow_succ_log_self (by decide) p, hpr⟩,
       Nat.pow_log_le_self 2 hpr.ne_zero⟩⟩
  have hsum_le : ∑ p ∈ Nat.primesBelow (⌊U⌋₊ + 1), Real.log (p : ℝ) / (p : ℝ) ≤
      ∑ k ∈ range K, ∑ p ∈ (Nat.primesBelow (2 ^ (k + 1))).filter (fun p => 2 ^ k ≤ p),
        Real.log (p : ℝ) / (p : ℝ) := by
    rw [← sum_biUnion hdisj]
    exact sum_le_sum_of_subset_of_nonneg hcover fun p hp _ => by
      obtain ⟨_, _, hpf⟩ := mem_biUnion.mp hp
      have hpr := Nat.prime_of_mem_primesBelow (mem_filter.mp hpf).1
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)) (Nat.cast_nonneg _)
  calc ∑ p ∈ Nat.primesBelow (⌊U⌋₊ + 1), Real.log (p : ℝ) / (p : ℝ)
      ≤ ∑ _k ∈ range K, (3 : ℝ) := hsum_le.trans (sum_le_sum fun k _ => dyadic_prime_block_le k)
    _ = 3 * (K : ℝ) := by simp [mul_comm]
    _ ≤ 3 * (Real.log U / Real.log 2 + 1) := by
        gcongr
        dsimp [K]; push_cast
        have hfl := Nat.floor_le (show 0 ≤ Real.log U / Real.log 2 from
          div_nonneg (Real.log_nonneg hU) (Real.log_pos (by norm_num)).le)
        linarith
    _ ≤ 6 * Real.log U + 3 := by
        have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
        have hdiv : Real.log U / Real.log 2 ≤ 2 * Real.log U := by
          rw [div_le_iff₀ (by linarith)]
          nlinarith [Real.log_nonneg hU]
        linarith

/-- Elementary bound on `∑_{p ∈ F} log p / p^σ ≤ 12 / (σ - 1)` for `1 < σ ≤ 2` and prime `F`. -/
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

/-- Elementary lower bound `1 / (σ - 1) ≤ ‖riemannZeta σ‖` for `1 < σ`. -/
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

set_option maxHeartbeats 800000 in
/-- Mertens lower bound in the progression `p ≡ 1 (mod l)` for any prime `l`. -/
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
  -- Step 2: Uniform lower bound for trivial character `χ = 1`
  have htriv_lb : ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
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
  -- Step 3: Relate `∑_χ log ‖LSeries χ σ‖` to `∑_{p ≡ 1 (mod l)} 1 / p^σ`
  have hprime_tsum_lb : ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
      (1 / ((l - 1 : ℕ) : ℝ)) * Real.log (1 / (σ - 1)) - (C_char / ((l - 1 : ℕ) : ℝ) + 2) ≤
        ∑' p : ℕ, if p.Prime ∧ p % l = 1 then (p : ℝ) ^ (-σ) else 0 := by
    intro σ hσ1 hσ2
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
    have h1 := hsum_log_lb σ hσ1 hσ2
    rw [hsum_orth] at h1
    have h2 : (Real.log (1 / (σ - 1)) - C_char) / ((l - 1 : ℕ) : ℝ) ≤
        ∑' n : ℕ, if n % l = 1 then (Λ n / Real.log (n : ℝ)) * (n : ℝ) ^ (-σ) else 0 :=
      (div_le_iff₀' hd_pos).mpr h1
    have h3 : (Real.log (1 / (σ - 1)) - C_char) / ((l - 1 : ℕ) : ℝ) =
        (1 / ((l - 1 : ℕ) : ℝ)) * Real.log (1 / (σ - 1)) - C_char / ((l - 1 : ℕ) : ℝ) := by ring
    linarith [h2, h3, hsplit_pp]
  -- Step 4: Set `σ = 1 + 1 / log U` and bound tail `p > U` via `sum_prime_log_div_rpow_le`
  refine ⟨C_char / ((l - 1 : ℕ) : ℝ) + 14, fun U hU => ?_⟩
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
  have hlb := hprime_tsum_lb σ hσ1 hσ2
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

set_option maxRecDepth 4096 in
lemma smooth_small :
    ∀ᶠ R : ℕ in atTop,
      ((smoothSet (sizeR R) (levelR R ^ 1000)).card : ℝ) ≤
        (sizeR R:ℝ) / (Real.log (sizeR R))^2 := by
  let C := Real.exp (2*50 * Real.exp 50) * Real.exp 4
  filter_upwards [loglog_upper, log_size_top.eventually (eventually_ge_atTop (2*C)),
    log_size_top.eventually (eventually_ge_atTop 1)] with R hu hc h1
  let Z := levelR R ^ 1000
  let X := sizeR R
  have hv := level_ge R
  have hz : 2 ≤ Z := hv.trans (Nat.le_self_pow (by decide) _)
  have hx : 1 ≤ X := Nat.one_le_pow _ _ (by omega : 0 < levelR R)
  have he : Real.log X = (R+1:ℝ) * Real.log Z := by
    change Real.log (sizeR R) = _
    rw [(log_sizes R).2]
    unfold exponentR Z
    rw [Nat.cast_pow,Real.log_pow]
    push_cast; ring
  have h50 : 50 ≤ Real.log Z := by
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 2) (by exact_mod_cast hv : (2:ℝ) ≤ levelR R)
    unfold Z; rw [Nat.cast_pow,Real.log_pow]; norm_num; linarith [Real.log_two_gt_d9]
  let t := 50 / Real.log Z
  have ht : t ≤ 1 := (div_le_one (by linarith : 0 < Real.log Z)).mpr h50
  have htZ : t * Real.log Z = 50 := div_mul_cancel₀ _ (by linarith)
  have hx0 : 0 < Real.log X := by change 0 < Real.log (sizeR R); linarith
  have htX : Real.log X ^ 4 ≤ Real.exp (t * Real.log X) := by
    apply (Real.log_le_iff_le_exp (by positivity)).mp
    rw [Real.log_pow,show t*Real.log X = (R+1:ℝ)*50 by rw [he,mul_left_comm,htZ]]
    norm_num
    change Real.log (Real.log X) ≤ _ at hu
    linarith [Nat.cast_nonneg (α:=ℝ) R]
  have hxZ : Real.log Z ≤ Real.log X := by rw [he]; nlinarith [Nat.cast_nonneg (α:=ℝ) R]
  have hm : C * (1 + Real.log Z) ≤ (Real.log X)^2 := by
    change 2*C ≤ Real.log X at hc
    have : 0 ≤ C := by unfold C; positivity
    nlinarith
  refine (smooth_estimate (by norm_num : (0:ℝ) < 50) hx hz ht htZ).trans ?_
  rw [← mul_assoc (Real.exp _) (Real.exp 4)]
  change (X:ℝ) / Real.exp (t * Real.log X) * (C * (1+Real.log Z)) ≤ X / (Real.log X)^2
  exact smooth_numeric (Nat.cast_nonneg X) hx0 htX hm
    (mul_nonneg (by unfold C; positivity) (by linarith))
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

lemma W_exp {l : ℕ} (hl : l.Prime) (D C : ℝ) (hc : 0 < C) :
    ∀ᶠ R : ℕ in atTop, C * W (sizeR R) ^ 5 * Real.exp (D - (R:ℝ)/(4*l)) ≤ 1 := W_exp_pow 5 hl D C hc
end OMA.A277312
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

def Negligible (s : ℕ → Finset ℕ) : Prop :=
  ∀ C : ℝ, 0 < C → ∀ᶠ R : ℕ in atTop,
    C * Real.log (sizeR R) * (s R).card ≤ sizeR R

lemma Negligible.union {s t : ℕ → Finset ℕ} (hs : Negligible s) (ht : Negligible t) :
    Negligible (fun R => s R ∪ t R) := by
  intro C hc
  filter_upwards [hs (2*C) (by positivity),ht (2*C) (by positivity),
    log_size_top.eventually (eventually_ge_atTop 1)] with R h1 h2 h3
  have hl : 0 ≤ Real.log (sizeR R) := by linarith
  refine le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr
    (card_union_le (s R) (t R))) (by positivity : 0 ≤ C * Real.log (sizeR R))) ?_
  rw [Nat.cast_add]; linarith

lemma Negligible.biUnion {S : Finset ℕ} {s : ℕ → ℕ → Finset ℕ}
    (hs : ∀ l ∈ S, Negligible (s l)) :
    Negligible (fun R => S.biUnion (fun l => s l R)) := by
  induction S using Finset.induction_on with
  | empty =>
    intro C _
    exact Eventually.of_forall (fun R => by simp)
  | @insert a S ha ih =>
    simp only [mem_insert,forall_eq_or_imp] at hs
    simp only [Finset.biUnion_insert]
    exact hs.1.union (ih hs.2)

def smoothImages (R : ℕ) :=
  (smoothSet (sizeR R) (levelR R ^ 1000)).image fun k => k - carmichael k

lemma smooth_negligible : Negligible smoothImages := by
  intro C hc
  filter_upwards [smooth_small, log_size_top.eventually (eventually_ge_atTop C)] with R hs hl
  have ht := hc.trans_le hl
  have hh : ((smoothImages R).card:ℝ) ≤ (sizeR R:ℝ)/(Real.log (sizeR R))^2 :=
    (Nat.cast_le.mpr card_image_le).trans hs
  have hh' := (le_div_iff₀ (by positivity)).mp hh
  refine le_trans ?_ hh'
  rw [mul_comm _ (((smoothImages R).card):ℝ),sq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl ht.le) (by positivity)

lemma level_error {C : ℝ} (hc : 0 < C) :
    ∀ᶠ R : ℕ in atTop, C * Real.log (sizeR R) ≤ (levelR R:ℝ)^2 := by
  filter_upwards [log_size_upper,(tendsto_natCast_atTop_atTop.comp level_tendsto).eventually
    (eventually_ge_atTop C)] with R hu h
  change C ≤ (levelR R:ℝ) at h
  have hl : Real.log (sizeR R) ≤ levelR R := by
    linarith [log_size_level R,show (0:ℝ) ≤ 2^(5*R) by positivity]
  rw [sq]
  exact mul_le_mul h hl (le_trans (by positivity) (log_size_low R)) (by positivity)

def smallPrimes (R : ℕ) := Icc 1 (levelR R)

lemma small_negligible : Negligible smallPrimes := by
  intro C hc
  filter_upwards [level_error hc] with R he
  have hh : (smallPrimes R).card = levelR R := by simp [smallPrimes,Nat.card_Icc]
  rw [hh]
  refine (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)).trans ?_
  rw [← pow_succ, sizeR, Nat.cast_pow]
  exact pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ levelR R by have := level_ge R; omega))
    (by unfold exponentR; omega)

def exceptional (l R : ℕ) := anyCover (sizeR R) (levelR R) (few (sizeR R) (levelR R) R l)

lemma exceptional_negligible {l : ℕ} (hl : l.Prime) : Negligible (exceptional l) := by
  intro C hc
  obtain ⟨D,hD⟩ := few_exp hl
  filter_upwards [hD,W_exp hl D (8*C) (by positivity),eventually_ge_atTop 4,
    size_tendsto.eventually (eventually_ge_atTop 2),
    level_error (C := 2*C) (by positivity)] with R hd hw hR hX he
  let V := levelR R
  let X := sizeR R
  let A := exponentR R
  have hV := level_ge R
  have hv : (1:ℝ) < V := by exact_mod_cast hV
  have hv' := Real.log_pos hv
  have hX' : 0 ≤ (X:ℝ) := by positivity
  have hx : 0 < Real.log X := Real.log_pos (by exact_mod_cast hX)
  have hwp := W_pos (show 1 ≤ X by omega)
  have hlog : Real.log X = A * Real.log V := (log_sizes R).2
  have hτ : ∀ m ≤ X, (divs X m).card ≤ V^350 := fun _ h => divs_uniform hR h
  have hbound : ((exceptional l R).card:ℝ) ≤
      4 * X * W X ^ 3 * fewMass X V R l / (Real.log V)^2 + (X:ℝ)/(V:ℝ)^10 :=
    anyCover_count hX hV hτ (filter_subset _ _)
  let e := Real.exp (D - (R:ℝ)/(4*l))
  have he0 : 0 < e := Real.exp_pos _
  have hmass := hd V
  change fewMass X V R l ≤ e * Real.log X at hmass
  have ht : 8*C*(A:ℝ)^2 * W X ^ 3 * e ≤ 1 := by
    calc
      _ ≤ 8*C*W X ^ 2 * W X ^ 3 * e := by
        have ha : (A:ℝ) ≤ W X := exponent_le_W R
        gcongr
      _ = 8*C*W X ^ 5*e := by ring
      _ ≤ _ := hw
  have hm : C * Real.log X * (4 * X * W X ^ 3 * fewMass X V R l / (Real.log V)^2)
      ≤ (X:ℝ)/2 := by
    calc
      _ ≤ C * Real.log X * (4 * X * W X ^ 3 * (e * Real.log X) / (Real.log V)^2) := by
        gcongr
      _ = (X:ℝ)/2 * (8*C*(A:ℝ)^2 * W X ^ 3 * e) := by rw [hlog]; field_simp; ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) ht
  have herr : C * Real.log X * ((X:ℝ)/(V:ℝ)^10) ≤ (X:ℝ)/2 := by
    have hl' : 2*C * Real.log X ≤ (V:ℝ)^10 := he.trans
      (pow_le_pow_right₀ hv.le (by decide : 2 ≤ 10))
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [mul_le_mul_of_nonneg_left hl' hX']
  refine (mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ C * Real.log X)).trans ?_
  rw [mul_add]
  linarith only [hm,herr]

lemma Negligible.missing {s : ℕ → Finset ℕ} (hs : Negligible s) :
    ∀ᶠ R : ℕ in atTop, ∃ p ∈ Nat.primesLE ⌊(sizeR R:ℝ)/2⌋₊, p ∉ s R := by
  filter_upwards [hs 16 (by norm_num),size_tendsto.eventually prime_lower,
    size_tendsto.eventually (eventually_ge_atTop 2)] with R hh hp hx
  by_contra! h
  have hl := Real.log_pos (show (1:ℝ) < sizeR R by exact_mod_cast hx)
  have hk := hp.trans (Nat.cast_le (α := ℝ) |>.mpr (card_le_card
    (show Nat.primesLE ⌊(sizeR R:ℝ)/2⌋₊ ⊆ s R from h)))
  have hm := (div_le_iff₀ (by positivity)).mp hk
  linarith [show (1:ℝ) < sizeR R by exact_mod_cast hx]

noncomputable def pool (R : ℕ) := Nat.primesLE ⌊(sizeR R:ℝ)/2⌋₊

def Typical (P : ℕ → ℕ → Prop) : Prop :=
  ∃ s : ℕ → Finset ℕ, Negligible s ∧ ∀ᶠ R : ℕ in atTop, ∀ p ∈ pool R, p ∉ s R → P R p

lemma Typical.choose {P : ℕ → ℕ → Prop} (h : Typical P)
    {bad : ℕ → Finset ℕ} (hb : Negligible bad) :
    ∀ᶠ R : ℕ in atTop, ∃ p ∈ pool R, p ∉ bad R ∧ P R p := by
  obtain ⟨s,hs,ht⟩ := h
  filter_upwards [(hs.union hb).missing,ht] with R hh hr
  obtain ⟨p,hp,hout⟩ := hh
  rw [mem_union,not_or] at hout
  exact ⟨p,hp,hout.2,hr _ hp hout.1⟩

theorem many_residues_typical (S : Finset ℕ) (hS : ∀ l ∈ S, Nat.Prime l) :
    Typical fun R p => levelR R < p ∧ p.Prime ∧ Real.log p ≤ (2:ℝ)^(5*R) ∧ 2*p ≤ sizeR R ∧
      ∀ k < p^2, k - carmichael k = p → ∀ l ∈ S, R ≤ l * cnt l k := by
  have hs := small_negligible.union (smooth_negligible.union
    (Negligible.biUnion (S := S) (s := exceptional) fun l hl =>
      exceptional_negligible (hS l hl)))
  refine ⟨_,hs,?_⟩
  filter_upwards [log_size_upper] with R htop p hp hout
  obtain ⟨hpl,hpr⟩ := Nat.mem_primesLE.mp hp
  simp only [mem_union,not_or,mem_biUnion,not_exists,not_and] at hout
  let X := sizeR R
  let V := levelR R
  have hV := level_ge R
  have hvp : levelR R < p := lt_of_not_ge fun ht =>
    hout.1 (mem_Icc.mpr ⟨hpr.one_lt.le,ht⟩)
  have h2p : 2*p ≤ X := by
    have hf := (Nat.cast_le (α := ℝ) |>.mpr hpl).trans
      (Nat.floor_le (by positivity : 0 ≤ (X:ℝ)/2))
    exact_mod_cast (show 2*(p:ℝ) ≤ X by linarith)
  have hpu : Real.log p ≤ Real.log X := Real.log_le_log (by have := hpr.pos; positivity)
    (by exact_mod_cast (show p ≤ X by omega))
  refine ⟨hvp,hpr,hpu.trans htop,h2p,?_⟩
  intro k hk he l hl
  obtain ⟨hpk,ho,hsq,hn⟩ := witness_shape hpr (by omega) hk he
  have hkl := two_lam_lt (by omega) ho hsq hn
  have hx : k ≤ X := by omega
  have hq : ∃ q ∈ k.primeFactors, V^1000 < q := by
    by_contra! h
    apply hout.2.1
    apply mem_image.mpr
    exact ⟨k,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hx⟩,hsq,
      fun q hq => Nat.mem_primesLE.mpr ⟨h q hq,Nat.prime_of_mem_primeFactors hq⟩⟩,he⟩
  by_contra! hc
  apply hout.2.2 l hl
  refine anyCover_mem hV hpr hvp hpk hx hsq he hn hq ?_
  intro m hm hs' hd hmul
  have hcnt : cnt l m ≤ cnt l k :=
    card_le_card (filter_subset_filter _ (Nat.primeFactors_mono hd hsq.ne_zero))
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hm,(Nat.le_div_iff_mul_le
    (pow_pos (show 0 < V by unfold V; omega) 1000)).mpr hmul⟩,hs',
      lt_of_le_of_lt (Nat.mul_le_mul_left _ hcnt) hc⟩

theorem many_residues (S : Finset ℕ) (hS : ∀ l ∈ S, Nat.Prime l) :
    ∀ᶠ R : ℕ in atTop, ∃ p > levelR R, p.Prime ∧ Real.log p ≤ (2:ℝ)^(5*R) ∧
      ∀ k < p^2, k - carmichael k = p → ∀ l ∈ S, R ≤ l * cnt l k := by
  filter_upwards [(many_residues_typical S hS).choose small_negligible] with R h
  obtain ⟨p,_,_,hp,pr,ht,_,hh⟩ := h
  exact ⟨p,hp,pr,ht,hh⟩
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
end OMA.A277312
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

open scoped Classical in
noncomputable def missed (a B j R : ℕ) : Finset ℕ :=
  (pool R).filter fun p => ¬ ∃ k < p^2, k - carmichael k = p ∧ Band a B j p k

lemma Negligible.subset {s t : ℕ → Finset ℕ} (h : Negligible t)
    (hs : ∀ᶠ R : ℕ in atTop, s R ⊆ t R) : Negligible s := by
  intro C hc
  filter_upwards [h C hc,hs,log_size_top.eventually (eventually_ge_atTop 0)] with R hh ht hl
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card ht))
    (mul_nonneg hc.le hl)).trans hh

lemma main_of_missed (a B j : ℕ) (h : ¬ Negligible (missed a B j)) :
    {n : ℕ | 1 ≤ n ∧ OMA.S_oeis_a277312.a n = prime n ^ 2}.Infinite := by
  classical
  by_contra hf
  rw [Set.not_infinite] at hf
  obtain ⟨N,hN⟩ := (hf.image prime).bddAbove
  obtain ⟨s,hs,ht⟩ := band_typical a B j (N+2)
  apply h
  apply hs.subset
  filter_upwards [ht] with R hr p hp
  obtain ⟨hm,hne⟩ := mem_filter.mp hp
  by_contra hpm
  obtain ⟨hlt,hpr,_,hk⟩ := hr p hm hpm
  have himg := index_of_clean hpr (by omega)
    (fun k h he => hne ⟨k,h,he,hk k h he⟩)
  have hu : p ≤ N := hN himg
  omega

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

lemma Regular.and {P Q : ℕ → ℕ → Prop} (hp : Regular P) (hq : Regular Q) :
    Regular (fun R p => P R p ∧ Q R p) := by
  obtain ⟨s,hs,h⟩ := hp
  obtain ⟨t,ht,g⟩ := hq
  refine ⟨_,hs.union ht,?_⟩
  filter_upwards [h,g] with R hR gR p hp he Y hY hy hnot
  rw [mem_union,not_or] at hnot
  exact ⟨hR p hp he Y hY hy hnot.1,gR p hp he Y hY hy hnot.2⟩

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

open scoped Classical in
noncomputable def badWeight (P : ℕ → ℕ → Prop) (p : ℕ) : ℝ :=
  if p.Prime ∧ ¬ P (scale p) p then 1/(p:ℝ) else 0

lemma Regular.summable {P : ℕ → ℕ → Prop} (hr : Regular P) :
    Summable (badWeight P) := by
  classical
  have ha : Summable fun R => mass (omitted P R) := by
    apply Summable.of_norm_bounded_eventually
      ((Real.summable_one_div_nat_pow.mpr (show 1 < 2 by decide)).mul_left 4)
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [hr.mass_bound] with R h
    rwa [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ mass (omitted P R) from
      sum_nonneg fun _ _ => by positivity)]
  apply summable_of_sum_range_le (c := ∑' R, mass (omitted P R))
    (fun p => by unfold badWeight; split <;> positivity)
  intro n
  let s := (range n).filter (fun p => p.Prime ∧ ¬ P (scale p) p)
  unfold badWeight
  rw [← sum_filter,← sum_fiberwise_of_maps_to (g := scale) (s := s)
    (t := s.image scale) (fun _ h => mem_image_of_mem _ h)]
  refine le_trans ?_ (ha.sum_le_tsum (s.image scale) fun _ _ => sum_nonneg fun _ _ => by positivity)
  apply sum_le_sum
  intro R _
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
  intro p hp
  obtain ⟨hm,he⟩ := mem_filter.mp hp
  obtain ⟨_,hpr,hn⟩ := mem_filter.mp hm
  subst R
  exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by have := scale_le p; omega,hpr⟩,rfl,hn⟩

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

lemma cover_light {A : ℕ → ℕ → Finset ℕ} {e : ℕ → ℝ}
    (ha : ∀ R Y, A R Y ⊆ Icc 3 (Y / levelR R ^ 1000)) (he : Saving e)
    (hmass : ∀ᶠ R : ℕ in atTop, ∀ Y ≤ sizeR R,
      ∑ m ∈ A R Y, (m:ℝ)⁻¹ ≤ e R * Real.log (sizeR R)) :
    Light fun R Y => anyCover Y (levelR R) (A R Y) := by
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
  have hbound := anyCover_count hY2 hV hτ (ha R Y)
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
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma Light.of_bound (s : ℕ → ℕ → Finset ℕ) (D : ℝ) (hd : 0 < D)
    (hs : ∀ R Y : ℕ, 2 ≤ Y →
      (threshold R:ℝ) * (s R Y).card ≤ D * Y * (1 + Real.log Y)^2) : Light s := by
  intro C hc
  filter_upwards [log_size_upper,scale_poly (C := 4*C*D) (by positivity),
    log_size_top.eventually (eventually_ge_atTop 1),eventually_ge_atTop 1] with
    R hu ht h1 hR Y hY hy
  let L := Real.log (sizeR R)
  have h0 : 0 < L := lt_of_lt_of_le zero_lt_one h1
  have hpow : L^4 ≤ threshold R := by
    refine (pow_le_pow_left₀ h0.le hu _).trans ?_
    unfold threshold
    rw [← pow_mul,show 5*R*4 = 20*R by omega,Nat.cast_pow,Nat.cast_ofNat]
  have hy2 : 2 ≤ Y := by have := block_lower hR; have := level_ge R; omega
  have hbound : L^4 * ((s R Y).card:ℝ) ≤ D * Y * (2*L)^2 := by
    refine (mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)).trans ((hs R Y hy2).trans ?_)
    have hlog : Real.log Y ≤ L := Real.log_le_log (by positivity) (by exact_mod_cast hy)
    have hl : 1+Real.log Y ≤ 2*L := by unfold L at *; linarith
    have hl' := Real.log_nonneg (by exact_mod_cast (show 1 ≤ Y by omega) : (1:ℝ) ≤ Y)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl _) (by positivity)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < L^3)
  change 4*C*D*(R:ℝ)^2 ≤ L at ht
  change L^3*(C*(R:ℝ)^2*L*((s R Y).card:ℝ)) ≤ _
  nlinarith only [mul_le_mul_of_nonneg_left hbound (show 0 ≤ C*(R:ℝ)^2 by positivity),
    mul_le_mul_of_nonneg_right ht (show 0 ≤ (Y:ℝ)*L^2 by positivity)]

lemma overlap_light : Light (fun R Y => overlap Y (threshold R)) := by
  apply Light.of_bound _ 1 (by norm_num)
  intro R Y _
  rw [one_mul,mul_comm]
  exact (le_div_iff₀ (by unfold threshold; positivity)).mp
    (overlap_count (by unfold threshold; positivity) _)

lemma crowded_light : Light (fun R Y => crowded Y R) := by
  apply Light.of_bound _ (Real.exp 4 ^ 2) (by positivity)
  intro R Y hx
  have ht : (threshold R:ℝ) ≤ (2:ℝ)^(40*R) := by
    unfold threshold
    exact_mod_cast Nat.pow_le_pow_right (show 0 < 2 by decide) (show 20*R ≤ 40*R by omega)
  exact (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _)).trans
    ((crowded_count hx R).trans (le_of_eq (by ring)))

lemma gap_regular (j : ℕ) :
    Regular fun _ p => ∀ k < p^2, k - carmichael k = p → p^j < (k-p)^(j+1) := by
  refine ⟨_,(crowded_light.union overlap_light).image (fun k => k - carmichael k),?_⟩
  filter_upwards [eventual_exponent j,eventually_ge_atTop 1] with
    R he hr p hpr hsc Y h2p hy hout k hk heq
  have hv := scale_prime hsc hr
  have h2 := (level_ge R).trans_lt hv
  obtain ⟨hpk,ho,hs,hn⟩ := witness_shape hpr (by omega) hk heq
  have hl := two_lam_lt (by omega) ho hs hn
  have hnot : k ∉ crowded Y R ∪ overlap Y (threshold R) :=
    fun hm => hout (mem_image.mpr ⟨k,hm,heq⟩)
  rw [mem_union,not_or] at hnot
  have hg := gap_lower (X := Y) hr hs ho (by omega) hnot.1 hnot.2
  rw [show k-p = carmichael k by omega]
  apply Nat.lt_of_mul_lt_mul_right (a := p)
  have hpos := pow_pos (lam_pos (show 0 < k by omega)) (j+1)
  calc
    p^j*p = p^(j+1) := (pow_succ ..).symm
    _ ≤ (2^(32040*R^3) * carmichael k)^(j+1) := Nat.pow_le_pow_left (hpk.le.trans hg) _
    _ = (carmichael k)^(j+1) * (2^(32040*R^3))^(j+1) := by rw [mul_pow,mul_comm]
    _ < _ := Nat.mul_lt_mul_of_pos_left (he.trans hv) hpos

end OMA.A277312
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

theorem band_regular (a B j N : ℕ) :
    Regular fun _ p => p > N ∧ p.Prime ∧
      ∀ k < p^2, k - carmichael k = p → Band a B j p k := by
  obtain ⟨S,hS,hmass⟩ := primes_mass (10*((a+1:ℕ):ℝ)+2)
  let T := S ∪ Nat.primesLE B
  have hT : ∀ l ∈ T, Nat.Prime l := by
    intro l hl
    rcases mem_union.mp hl with h|h
    · exact hS l h
    · exact (Nat.mem_primesLE.mp h).2
  obtain ⟨s,hs,htyp⟩ := (many_regular T hT).and (gap_regular j)
  refine ⟨s,hs,?_⟩
  filter_upwards [eventually_gt_atTop S.card,
    level_tendsto.eventually (eventually_ge_atTop (B+N+16)),
    htyp,log_size_upper,eventually_ge_atTop 1] with R hr hb hh hu hR p hpr hsc Y h2p hy hnot
  obtain ⟨h,hgap⟩ := hh p hpr hsc Y h2p hy hnot
  have hp := scale_prime hsc hR
  have ht := (Real.log_le_log (by exact_mod_cast hpr.pos : 0 < (p:ℝ))
    (by exact_mod_cast (show p ≤ sizeR R by omega) : (p:ℝ) ≤ sizeR R)).trans hu
  refine ⟨by omega,hpr,?_⟩
  intro k hk he
  have hc := h k hk he
  obtain ⟨hpk,ho,hs,hn⟩ := witness_shape hpr (by omega) hk he
  have hkl := two_lam_lt (by omega) ho hs hn
  have hdiff : k-p = carmichael k := by omega
  have hdiff' : (k:ℝ)-p = carmichael k := by
    rw [← Nat.cast_sub hpk.le, hdiff]
  refine ⟨hpk,ho,hs,hgap k hk he,?_,?_⟩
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


theorem band_summable (a B j N : ℕ) :
    Summable (badWeight fun _ p => p > N ∧ p.Prime ∧
      ∀ k < p^2, k - carmichael k = p → Band a B j p k) :=
  (band_regular a B j N).summable

end OMA.A277312
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

open scoped Classical in
noncomputable def weightOn (S : ℕ → Prop) (p : ℕ) : ℝ :=
  if p.Prime ∧ S p then 1 / (p:ℝ) else 0

lemma Regular.pick {P : ℕ → ℕ → Prop} (hP : Regular P) {S : ℕ → Prop}
    (hS : ¬ Summable (weightOn S)) : ∃ p : ℕ, p.Prime ∧ S p ∧ P (scale p) p := by
  classical
  by_contra h
  apply hS
  refine Summable.of_nonneg_of_le (fun p => by unfold weightOn; split <;> positivity) ?_
    hP.summable
  intro p
  unfold weightOn badWeight
  split
  · rename_i hp
    rw [if_pos ⟨hp.1,fun h' => h ⟨p,hp.1,hp.2,h'⟩⟩]
  · split <;> positivity

lemma Regular.progression {P : ℕ → ℕ → Prop} (hP : Regular P)
    {d : ℕ} [NeZero d] {r : ZMod d} (hr : IsUnit r) :
    ∃ p : ℕ, p.Prime ∧ (p:ZMod d) = r ∧ P (scale p) p := by
  apply hP.pick (S := fun p => (p:ZMod d) = r)
  have he : weightOn (fun p => (p:ZMod d) = r) =
      fun p : ℕ => if p.Prime ∧ (p:ZMod d) = r then 1 / (p:ℝ) else 0 := by
    funext p
    unfold weightOn
    split <;> simp_all
  rw [he]
  exact not_summable_prime_recip_mod hr

theorem band_in_progression (a B j N : ℕ) {d : ℕ} [NeZero d]
    {r : ZMod d} (hr : IsUnit r) : ∃ p > N, p.Prime ∧ (p:ZMod d) = r ∧
    ∀ k < p^2, k - carmichael k = p → Band a B j p k := by
  obtain ⟨p,hpr,hres,hp,_,hw⟩ := (band_regular a B j N).progression hr
  exact ⟨p,hp,hpr,hres,hw⟩

def escapes (a B j p : ℕ) :=
  ¬ ∃ k < p^2, k - carmichael k = p ∧ Band a B j p k

lemma main_of_divergence (a B j : ℕ) (h : ¬ Summable (weightOn (escapes a B j))) :
    {n : ℕ | 1 ≤ n ∧ OMA.S_oeis_a277312.a n = prime n ^ 2}.Infinite := by
  classical
  by_contra hf
  rw [Set.not_infinite] at hf
  obtain ⟨N,hN⟩ := (hf.image prime).bddAbove
  obtain ⟨p,hpr,hne,hp,_,hk⟩ := (band_regular a B j (N+2)).pick h
  have himg := index_of_clean hpr (by omega) (fun k h he => hne ⟨k,h,he,hk k h he⟩)
  have hu : p ≤ N := hN himg
  omega

end OMA.A277312
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

noncomputable def drift (R : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ p ∈ Nat.primesLE (sizeR R), (Real.exp (f p) / p - (p:ℝ)⁻¹)

noncomputable def heavy (f : ℕ → ℝ) (R Y : ℕ) : Finset ℕ :=
  (Icc 3 (Y / levelR R ^ 1000)).filter fun m =>
    Squarefree m ∧ drift R f + 10 * Real.log R < ∑ p ∈ m.primeFactors, f p

lemma heavy_mass {R Y : ℕ} (hr : 1 ≤ R) (hY : Y ≤ sizeR R)
    (hl : 1 ≤ Real.log (sizeR R)) (f : ℕ → ℝ) :
    (∑ m ∈ heavy f R Y, (m:ℝ)⁻¹) ≤ Real.exp 5 / (R:ℝ)^10 * Real.log (sizeR R) := by
  let X := sizeR R
  let g := fun p : ℕ => Real.exp (f p) / p
  have hx : 2 ≤ X := by
    apply le_trans (level_ge R)
    exact Nat.le_self_pow (by unfold exponentR; omega) _
  have hm : ∀ m ∈ heavy f R Y, Squarefree m ∧ m.primeFactors ⊆ Nat.primesLE X := by
    intro m hm
    have hu := ((mem_Icc.mp (mem_filter.mp hm).1).2.trans (Nat.div_le_self ..)).trans hY
    exact ⟨(mem_filter.mp hm).2.1,fun p hp =>
      Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primeFactors hp).trans hu,Nat.prime_of_mem_primeFactors hp⟩⟩
  have hg (p : ℕ) : 0 ≤ g p := by unfold g; positivity
  have hb := (subset_weight hm g hg).trans (weight_prod hx g hg)
  have h : Real.exp (drift R f + 10 * Real.log R) *
      (∑ m ∈ heavy f R Y, (m:ℝ)⁻¹) ≤ Real.exp (drift R f) * (Real.exp 4 * (1+Real.log X)) := by
    refine le_trans ?_ hb
    rw [mul_sum]
    apply sum_le_sum
    intro m h
    unfold g
    rw [shifted_prod (hm m h).1 f,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (mem_filter.mp h).2.2.le) (by positivity)
  have hlog : Real.exp (10 * Real.log R) = (R:ℝ)^10 := by
    simpa using (Real.exp_nat_mul (Real.log R) 10).trans
      (congrArg (fun x : ℝ => x^10) (Real.exp_log (by positivity : 0 < (R:ℝ))))
  rw [Real.exp_add,hlog,mul_assoc] at h
  have h' := le_of_mul_le_mul_left h (Real.exp_pos _)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
  refine h'.trans ?_
  rw [show (5:ℝ) = 4+1 by norm_num,Real.exp_add,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  change 1 ≤ Real.log X at hl
  change 1 + Real.log X ≤ Real.exp 1 * Real.log X
  nlinarith [Real.exp_one_gt_d9]

lemma saving_ten : Saving fun R => Real.exp 5 / (R:ℝ)^10 := by
  refine ⟨fun R => by positivity,fun C hc => ?_⟩
  let D := 14 * Real.exp 14
  filter_upwards [W_linear,eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (C*D^7*Real.exp 5)),
    size_tendsto.eventually (eventually_ge_atTop 1)] with R hw hr hl hx
  have := W_pos hx
  have hr' : (1:ℝ) ≤ R := by exact_mod_cast hr
  rw [← mul_div_assoc,div_le_one (by positivity)]
  calc
    _ ≤ C * (D*R)^7 * Real.exp 5 := by unfold D; gcongr
    _ = C*D^7*Real.exp 5*(R:ℝ)^7 := by ring
    _ ≤ (R:ℝ)*(R:ℝ)^7 := mul_le_mul_of_nonneg_right hl (by positivity)
    _ ≤ _ := by rw [← pow_succ']; exact pow_le_pow_right₀ hr' (by decide)

lemma heavy_light (f : ℕ → ℕ → ℝ) :
    Light fun R Y => anyCover Y (levelR R) (heavy (f R) R Y) := by
  apply cover_light (A := fun R Y => heavy (f R) R Y) (fun _ _ => filter_subset _ _) saving_ten
  filter_upwards [log_size_top.eventually (eventually_ge_atTop 1),eventually_ge_atTop 1] with
    R hl hr Y hy
  exact heavy_mass hr hy hl (f R)


theorem additive_regular (f : ℕ → ℕ → ℝ) (hf : ∀ R q, f R q ≤ 1) :
    Regular fun R p => ∀ k < p^2, k - carmichael k = p →
      ∑ q ∈ k.primeFactors, f R q ≤ drift R (f R) + 10 * Real.log R + 1 := by
  have hs := (smooth_light.image (fun k => k - carmichael k)).union (heavy_light f)
  refine ⟨_,hs,?_⟩
  filter_upwards [eventually_ge_atTop 1] with R hr p hpr he Y h2p hy hout k hk hkp
  rw [mem_union,not_or] at hout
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
  apply hout.2
  refine anyCover_mem_prime hV hpr hvp hpk hx hsq hkp hn hq ?_
  intro m hm hs' hd hmul q hprq heq
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hm,(Nat.le_div_iff_mul_le
    (pow_pos (show 0 < V by unfold V; omega) 1000)).mpr hmul⟩,hs',?_⟩
  rw [heq] at hsq
  rw [heq,Nat.primeFactors_mul hs'.ne_zero hprq.ne_zero,
    sum_union (Nat.coprime_of_squarefree_mul hsq).disjoint_primeFactors,
    hprq.primeFactors,sum_singleton] at hc
  linarith only [hc,hf R q]

theorem additive_summable (f : ℕ → ℕ → ℝ) (hf : ∀ R q, f R q ≤ 1) :
    Summable (badWeight fun R p => ∀ k < p^2, k - carmichael k = p →
      ∑ q ∈ k.primeFactors, f R q ≤ drift R (f R) + 10 * Real.log R + 1) :=
  (additive_regular f hf).summable

end OMA.A277312
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

open scoped Classical in
noncomputable def primeMass (S : ℕ → Prop) (R : ℕ) : ℝ :=
  ∑ q ∈ (Nat.primesLE (sizeR R)).filter S, 1 / (q:ℝ)

open scoped Classical in
noncomputable def occ (S : ℕ → Prop) (k : ℕ) : ℕ :=
  (k.primeFactors.filter S).card

lemma Regular.imp {P Q : ℕ → ℕ → Prop} (hp : Regular P)
    (h : ∀ᶠ R : ℕ in atTop, ∀ p, Nat.Prime p → scale p = R → P R p → Q R p) :
    Regular Q := by
  obtain ⟨s,hs,ht⟩ := hp
  refine ⟨s,hs,?_⟩
  filter_upwards [ht,h] with R h' hR p hp he Y hY hy hnot
  exact hR p hp he (h' p hp he Y hY hy hnot)

lemma Regular.imp_all {P Q : ℕ → ℕ → Prop} (hp : Regular P)
    (h : ∀ R p, Nat.Prime p → scale p = R → P R p → Q R p) : Regular Q :=
  hp.imp (Eventually.of_forall h)

lemma occ_regular (S : ℕ → ℕ → Prop) (t : ℝ) (ht : t ≤ 1) :
    Regular fun R p => ∀ k < p^2, k - carmichael k = p →
      (occ (S R) k:ℝ) * t ≤
        (Real.exp t - 1) * primeMass (S R) R + 10 * Real.log R + 1 := by
  classical
  let f (R q : ℕ) := if S R q then t else 0
  apply (additive_regular f (by intro R q; unfold f; split <;> linarith)).imp_all
  intro R p _ _ h k hk he
  have hd : drift R (f R) = (Real.exp t - 1) * primeMass (S R) R := by
    unfold drift primeMass
    rw [sum_filter,mul_sum]
    apply sum_congr rfl
    intro q hq
    unfold f
    by_cases h : S R q <;> simp [h,div_eq_mul_inv]
    ring
  have hh := h k hk he
  rw [hd] at hh
  unfold f at hh
  rw [← sum_filter,sum_const,nsmul_eq_mul] at hh
  exact hh

theorem occ_lower (S : ℕ → ℕ → Prop) :
    Regular fun R p => ∀ k < p^2, k - carmichael k = p →
      primeMass (S R) R / 2 ≤ (occ (S R) k:ℝ) + 10 * Real.log R + 1 := by
  apply (occ_regular S (-1) (by norm_num)).imp_all
  intro R p _ _ h k hk he
  have h1 : Real.exp (-1) ≤ 1/2 := by
    rw [Real.exp_neg,← one_div (Real.exp 1)]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.exp_one_gt_d9])
  have h0 : 0 ≤ primeMass (S R) R := by unfold primeMass; exact sum_nonneg fun _ _ => by positivity
  linarith only [mul_le_mul_of_nonneg_right h1 h0,h k hk he]

lemma primeMass_without {P : ℕ → ℕ → Prop} (h : Summable (badWeight P)) (S : ℕ → Prop)
    (R : ℕ) :
    primeMass S R - (∑' q, badWeight P q) ≤
      primeMass (fun q => S q ∧ P (scale q) q) R := by
  classical
  rw [sub_le_iff_le_add]
  let s := Nat.primesLE (sizeR R)
  refine le_trans ?_ (add_le_add_right
    (h.sum_le_tsum s (fun q _ => by unfold badWeight; split <;> positivity)) _)
  unfold primeMass
  rw [sum_filter,sum_filter,← sum_add_distrib]
  apply sum_le_sum
  intro q hq
  have hp := (Nat.mem_primesLE.mp hq).2
  unfold badWeight
  by_cases h : P (scale q) q <;> by_cases hs : S q <;> simp [h,hs,hp]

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

lemma size_mono : Monotone sizeR := by
  intro a b h
  have hl : levelR a ≤ levelR b := by unfold levelR; gcongr <;> norm_num
  have ha : 1 ≤ levelR a := by have := level_ge a; omega
  unfold sizeR exponentR
  gcongr <;> omega

lemma primeMass_above (S : ℕ → Prop) (n R : ℕ) :
    primeMass S R - (∑ q ∈ Nat.primesLE (sizeR n), 1 / (q:ℝ)) ≤
      primeMass (fun q => n < scale q ∧ S q) R := by
  classical
  rw [sub_le_iff_le_add]
  let s := (Nat.primesLE (sizeR R)).filter (fun q => S q ∧ scale q ≤ n)
  have hsub : s ⊆ Nat.primesLE (sizeR n) := by
    intro q hq
    obtain ⟨hm,_,hn⟩ := mem_filter.mp hq
    have h := (scale_le q).trans (size_mono hn)
    exact Nat.mem_primesLE.mpr ⟨by omega,(Nat.mem_primesLE.mp hm).2⟩
  refine le_trans ?_ (add_le_add_right
    (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) _)
  unfold primeMass s
  rw [sum_filter,sum_filter,sum_filter,← sum_add_distrib]
  apply sum_le_sum
  intro q _
  rcases lt_or_ge n (scale q) with h | h
  · simp [h,h.not_ge]
  · simp [h,h.not_gt]

def child (l R : ℕ) (P : ℕ → ℕ → Prop) (q : ℕ) :=
  R / (40*l) < scale q ∧ q % l = 1 ∧ P (scale q) q

set_option maxHeartbeats 600000 in
lemma child_mass {P : ℕ → ℕ → Prop} (hP : Summable (badWeight P)) {l : ℕ} (hl : l.Prime) :
    ∀ᶠ R : ℕ in atTop, R/(l:ℝ) + 10*Real.log R + 1 ≤ primeMass (child l R P) R / 2 := by
  obtain ⟨C,hC⟩ := mertens_nat hl
  let D := ∑' q, badWeight P q
  have hl0 : (0:ℝ) < l := by exact_mod_cast hl.pos
  have htop : Tendsto (fun R : ℕ => R / (40*l)) atTop atTop := by
    apply tendsto_atTop.2
    intro x
    filter_upwards [eventually_ge_atTop (x*(40*l))] with R h
    exact (Nat.le_div_iff_mul_le (by have := hl.pos; positivity)).mpr h
  filter_upwards [size_tendsto.eventually (eventually_ge_atTop 3),
    htop.eventually prime_mass_scale,
    log_error (c := 1/(8*l)) (by positivity) (C/2+D/2+5)] with R hx hu hd
  let n := R/(40*l)
  have h1 := (div_le_div_of_nonneg_right (loglog_range R) hl0.le)
  have h2 : Real.log (Real.log (sizeR R)) / l - C ≤ primeMass (fun q => q % l = 1) R := by
    refine (hC (sizeR R) hx).trans ?_
    unfold primeMass
    rw [sum_filter,sum_filter]
    apply sum_le_sum
    intro q _
    by_cases h : q % l = 1 <;> simp [h]
  have h3 := primeMass_without hP (fun q => q % l = 1) R
  have h4 := primeMass_above (fun q => q % l = 1 ∧ P (scale q) q) n R
  have h5 : 5*(n:ℝ) ≤ (R:ℝ)/(8*l) := by
    rw [le_div_iff₀ (by positivity),show 5*(n:ℝ)*(8*l) = n*(40*l:ℝ) by ring]
    exact_mod_cast Nat.div_mul_le_self R (40*l)
  change (∑ q ∈ Nat.primesLE (sizeR n), 1 / (q:ℝ)) ≤ 5*(n:ℝ)+7 at hu
  change _ ≤ primeMass (fun q => n < scale q ∧ q%l = 1 ∧ P (scale q) q) R / 2
  unfold D at hd
  have hn : 0 ≤ (R:ℝ)/l := by positivity
  have hh : (5:ℝ)/2 * (R+1) / l ≥ 5/2 * ((R:ℝ) / l) := by field_simp; linarith
  rw [one_div,inv_mul_eq_div] at hd
  rw [show (R:ℝ)/(8*l) = (R:ℝ)/l/8 by ring] at hd h5
  linarith only [h1,h2,h3,h4,h5,hu,hd,hn,hh]

end OMA.A277312
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma children_regular {P : ℕ → ℕ → Prop} (hP : Summable (badWeight P)) {l : ℕ}
    (hl : l.Prime) :
    Regular fun R p => ∀ k < p^2, k - carmichael k = p →
      R ≤ l * occ (child l R P) k := by
  apply (occ_lower (fun R => child l R P)).imp
  filter_upwards [child_mass hP hl] with R hm p _ _ h k hk he
  have hc : (R:ℝ)/l ≤ occ (child l R P) k := by linarith only [hm,h k hk he]
  rw [div_le_iff₀ (by exact_mod_cast hl.pos : (0:ℝ) < l), mul_comm] at hc
  exact_mod_cast hc

def Seed (a B j N p : ℕ) : Prop :=
  p > N ∧ p.Prime ∧ ∀ k < p^2, k - carmichael k = p → Band a B j p k

def Branch (a B j N l : ℕ) : ℕ → ℕ → ℕ → Prop
  | 0, _, p => Seed a B j N p
  | d+1, R, p => Seed a B j N p ∧
    (∃ k < p^2, k - carmichael k = p) ∧
    ∀ k < p^2, k - carmichael k = p →
      R ≤ l * occ (child l R (Branch a B j N l d)) k

lemma branch_of_finite {M : ℕ} (hb : ∀ p > M, Nat.Prime p → ∃ k < p^2, k - carmichael k = p)
    {l : ℕ} (hl : l.Prime) (a B j N d : ℕ) :
    Regular (Branch a B j N l d) := by
  induction d with
  | zero => exact band_regular a B j N
  | succ d ih =>
    apply ((band_regular a B j (M+N)).and (children_regular ih.summable hl)).imp_all
    intro R p hp _ h
    obtain ⟨⟨hp',_,hw⟩,hc⟩ := h
    exact ⟨⟨by omega,hp,hw⟩,hb p (by omega) hp,hc⟩

lemma witness_if_finite
    (hf : {n : ℕ | 1 ≤ n ∧ a n = prime n ^ 2}.Finite) :
    ∃ M, ∀ p > M, Nat.Prime p → ∃ k < p^2, k - carmichael k = p := by
  obtain ⟨N,hN⟩ := (hf.image prime).bddAbove
  refine ⟨N+2,fun p hp hpr => ?_⟩
  by_contra! h
  have hu : p ≤ N := hN (index_of_clean hpr (by omega) h)
  omega

theorem main_of_branch {l : ℕ} (hl : l.Prime) (a B j N d : ℕ)
    (h : ¬ Summable (badWeight (Branch a B j N l d))) :
    {n : ℕ | 1 ≤ n ∧ OMA.S_oeis_a277312.a n = prime n ^ 2}.Infinite := by
  by_contra hf
  rw [Set.not_infinite] at hf
  obtain ⟨M,hM⟩ := witness_if_finite hf
  exact h (branch_of_finite hM hl a B j N d).summable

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

lemma branch_step {l a B j N d R p k : ℕ} (hN : 2 ≤ N) (hr : 0 < R)
    (h : Branch a B j N l (d+1) R p) (hk : k < p^2) (he : k - carmichael k = p) :
    ∃ q ∈ k.primeFactors, q < p ∧ R / (40*l) < scale q ∧ q%l = 1 ∧
      Branch a B j N l d (scale q) q := by
  classical
  obtain ⟨⟨hp,hpr,_⟩,_,hw⟩ := h
  have ho : 0 < occ (child l R (Branch a B j N l d)) k :=
    Nat.pos_of_mul_pos_left (hr.trans_le (hw k hk he))
  obtain ⟨q,hq⟩ := card_pos.mp ho
  obtain ⟨hm,hc⟩ := mem_filter.mp hq
  exact ⟨q,hm,witness_factor_lt hpr (by omega) hk he hm,hc⟩

end OMA.A277312
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

def Avoids (S : Finset ℕ) (p : ℕ) :=
  ∃ k < p^2, k - carmichael k = p ∧ Disjoint k.primeFactors S

def Independent (S : Finset ℕ) :=
  ∀ p ∈ S, Nat.Prime p ∧ ((∃ k < p^2, k - carmichael k = p) → Avoids S p)

lemma mass_mono {s t : Finset ℕ} (hs : s ⊆ t) : mass s ≤ mass t :=
  sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => by positivity

lemma mass_nonneg (s : Finset ℕ) : 0 ≤ mass s :=
  sum_nonneg fun _ _ => by positivity

lemma primeMass_le (S : ℕ → Prop) (R : ℕ) :
    primeMass S R ≤ ∑ p ∈ Nat.primesLE (sizeR R), (1:ℝ)/p := by
  classical
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)

lemma mem_omitted (P : ℕ → ℕ → Prop) {p R : ℕ} (hp : p.Prime) (he : scale p = R)
    (h : ¬ P R p) : p ∈ omitted P R := by
  classical
  have hl := scale_le p
  rw [he] at hl
  exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by omega,hp⟩,he,h⟩

lemma small_correction : ∀ᶠ R : ℕ in atTop, ∀ S : Finset ℕ,
    Real.exp (-(R:ℝ)) * primeMass (· ∈ S) R ≤ 1 := by
  have h := (isLittleO_pow_exp_atTop (n := 1)).bound (by norm_num : (0:ℝ) < 1/12)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,prime_mass_scale,
    eventually_ge_atTop 1] with R hr hu hR S
  rw [pow_one,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
    abs_of_nonneg (Nat.cast_nonneg R : (0:ℝ) ≤ R)] at hr
  rw [Real.exp_neg,inv_mul_eq_div,div_le_one (Real.exp_pos _)]
  refine le_trans (primeMass_le _ _)
    (hu.trans ?_)
  linarith [show (1:ℝ) ≤ R by exact_mod_cast hR]

def Rich (S : Finset ℕ) (R : ℕ) : Prop :=
  10 * Real.log R + 2 < primeMass (· ∈ S) R

lemma avoidance_regular (S : ℕ → Finset ℕ) :
    Regular fun R p => Rich (S R) R → ¬ Avoids (S R) p := by
  let f (R q : ℕ) := if q ∈ S R then -(R:ℝ) else 0
  apply (additive_regular f (by intro R q; unfold f; split <;> linarith [Nat.cast_nonneg (α:=ℝ) R])).imp
  filter_upwards [small_correction] with R hr p _ _ h hrich hrep
  obtain ⟨k,hk,he,hdis⟩ := hrep
  have h0 : ∑ q ∈ k.primeFactors, f R q = 0 := by
    apply sum_eq_zero
    intro q hq
    exact if_neg (disjoint_left.mp hdis hq)
  have hd : drift R (f R) =
      (Real.exp (-(R:ℝ)) - 1) * primeMass (· ∈ S R) R := by
    unfold drift primeMass
    rw [sum_filter,mul_sum]
    apply sum_congr rfl
    intro q hq
    unfold f
    by_cases h : q ∈ S R <;> simp [h,div_eq_mul_inv]
    ring
  unfold Rich at hrich
  have hh := h k hk he
  rw [h0,hd] at hh
  linarith only [hh,hrich,hr (S R)]

lemma uniform_eventually {α : Type*} [Nonempty α] (P : ℕ → α → Prop)
    (h : ∀ f : ℕ → α, ∀ᶠ R : ℕ in atTop, P R (f R)) :
    ∀ᶠ R : ℕ in atTop, ∀ a, P R a := by
  classical
  have hp (R : ℕ) : ∃ a, P R a → ∀ b, P R b := by
    by_cases h : ∀ b, P R b
    · exact ⟨Classical.arbitrary _,fun _ => h⟩
    push Not at h
    obtain ⟨b,hb⟩ := h
    exact ⟨b,fun h' => (hb h').elim⟩
  choose f hf using hp
  filter_upwards [h f] with R hr
  exact hf R hr

lemma independent_block {M : ℕ}
    (hb : ∀ p > M, Nat.Prime p → ∃ k < p^2, k - carmichael k = p) :
    ∀ᶠ R : ℕ in atTop, ∀ S : Finset ℕ, Independent S → Rich S R →
      mass (S.filter (fun p => scale p = R)) ≤ 4 * (1/(R:ℝ)^2) := by
  classical
  apply uniform_eventually
  intro S
  filter_upwards [(avoidance_regular S).mass_bound,eventually_ge_atTop 1,
    level_tendsto.eventually (eventually_ge_atTop M)] with R hh hr hm hi hrich
  refine le_trans (mass_mono ?_) hh
  intro p hp
  obtain ⟨hmem,he⟩ := mem_filter.mp hp
  obtain ⟨hpr,hav⟩ := hi p hmem
  have hpos := scale_prime he hr
  have hle := scale_le p
  rw [he] at hle
  apply mem_omitted _ hpr he
  exact fun hh => hh hrich (hav (hb p (by omega) hpr))

end OMA.A277312
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma Independent.subset {S T : Finset ℕ} (h : Independent S) (ht : T ⊆ S) :
    Independent T := by
  intro p hp
  obtain ⟨hpr,hp'⟩ := h p (ht hp)
  refine ⟨hpr,fun hw => ?_⟩
  obtain ⟨k,hk,he,hd⟩ := hp' hw
  exact ⟨k,hk,he,hd.mono_right ht⟩

lemma Independent.bounded {S : Finset ℕ} (hi : Independent S) {R : ℕ}
    (h : ∀ p ∈ S, scale p ≤ R) : S ⊆ Nat.primesLE (sizeR R) := by
  intro p hp
  have hx := (scale_le p).trans (size_mono (h p hp))
  exact Nat.mem_primesLE.mpr ⟨by omega,(hi p hp).1⟩

lemma mass_le_primeMass {S : Finset ℕ} {P : ℕ → Prop} {R : ℕ}
    (h : S ⊆ Nat.primesLE (sizeR R)) (hp : ∀ p ∈ S, P p) : mass S ≤ primeMass P R := by
  classical
  exact mass_mono (fun p h' => mem_filter.mpr ⟨h h',hp p h'⟩)

lemma log_nat_nonneg (n : ℕ) : 0 ≤ Real.log n := by
  by_cases hn : n = 0
  · simp [hn]
  exact Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hn)

lemma log_nat_step (n : ℕ) : Real.log n ≤ Real.log (n+1 : ℕ) := by
  by_cases hn : n = 0
  · simp [hn]
  exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ n)

noncomputable def errRate (n : ℕ) := 4 * (1 / (n:ℝ)^2)

lemma mass_inductive {R₀ : ℕ}
    (hh : ∀ R ≥ R₀, ∀ S : Finset ℕ, Independent S → Rich S R →
      mass (S.filter (fun p => scale p = R)) ≤ errRate R)
    (T : ℕ) {S : Finset ℕ} (hi : Independent S) (ht : ∀ p ∈ S, scale p ≤ T) :
    mass S ≤ 10 * Real.log T + 2 + mass (Nat.primesLE (sizeR R₀)) +
      ∑ n ∈ range (T+1), errRate n := by
  have hbasic (t : ℕ) {A : Finset ℕ} (hi : Independent A)
      (hA : ∀ p ∈ A, scale p ≤ t) (he : t ≤ R₀) :
      mass A ≤ 10 * Real.log t + 2 + mass (Nat.primesLE (sizeR R₀)) +
        ∑ n ∈ range (t+1), errRate n := by
    have hm := mass_mono (hi.bounded (R := R₀) fun p hp => (hA p hp).trans he)
    have hn : 0 ≤ ∑ n ∈ range (t+1), errRate n := sum_nonneg fun _ _ => by
      unfold errRate; positivity
    linarith [log_nat_nonneg t]
  induction T generalizing S with
  | zero => exact hbasic 0 hi ht (Nat.zero_le _)
  | succ t ih =>
    by_cases hb : t+1 ≤ R₀
    · exact hbasic _ hi ht hb
    by_cases hr : Rich S (t+1)
    · have hf := hh (t+1) (by omega) S hi hr
      have hg := ih (hi.subset (filter_subset (fun p => ¬ scale p = t+1) S)) (by
        intro p hp
        obtain ⟨hm,hn⟩ := mem_filter.mp hp
        have := ht p hm
        omega)
      have hs := sum_filter_add_sum_filter_not S (fun p => scale p = t+1) (fun p => 1 / (p:ℝ))
      rw [sum_range_succ]
      unfold mass at *
      linarith only [hg,hf,hs,log_nat_step t]
    · have hm := (mass_le_primeMass (P := (· ∈ S)) (hi.bounded ht) (fun _ h => h)).trans
        (le_of_not_gt hr)
      have hn : 0 ≤ ∑ n ∈ range (t+1+1), errRate n := sum_nonneg fun _ _ => by
        unfold errRate; positivity
      linarith only [hm,hn,mass_nonneg (Nat.primesLE (sizeR R₀))]

theorem independent_bound
    (hf : {n : ℕ | 1 ≤ n ∧ a n = prime n ^ 2}.Finite) :
    ∃ C : ℝ, ∀ T : ℕ, ∀ S : Finset ℕ, Independent S → (∀ p ∈ S, scale p ≤ T) →
      mass S ≤ 10 * Real.log T + C := by
  obtain ⟨_,hb⟩ := witness_if_finite hf
  obtain ⟨R₀,hR⟩ := eventually_atTop.mp (independent_block hb)
  refine ⟨2 + mass (Nat.primesLE (sizeR R₀)) + ∑' n, errRate n,fun T S hi ht => ?_⟩
  have hsum : Summable errRate :=
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left 4
  have hs := hsum.sum_le_tsum (range (T+1)) fun n _ => by unfold errRate; positivity
  linarith only [hs,mass_inductive hR T hi ht]

theorem main_of_independent
    (h : ∀ C : ℝ, ∃ T : ℕ, ∃ S : Finset ℕ, Independent S ∧ (∀ p ∈ S, scale p ≤ T) ∧
      10 * Real.log T + C < mass S) :
    {n : ℕ | 1 ≤ n ∧ a n = prime n ^ 2}.Infinite := by
  by_contra hf
  rw [Set.not_infinite] at hf
  obtain ⟨C,hC⟩ := independent_bound hf
  obtain ⟨T,S,hi,ht,hm⟩ := h C
  exact hm.not_ge (hC T S hi ht)

end OMA.A277312
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

def Sep (C : Finset ℕ) (F : ℕ → Finset ℕ) : Prop :=
  ∀ i ∈ C, ∀ j ∈ C, i ≠ j → Disjoint (F i) (F j)

def Hits (C : Finset ℕ) (F : ℕ → Finset ℕ) (s : Finset ℕ) : Prop :=
  ∀ i ∈ C, ∃ q ∈ s, q ∈ F i

noncomputable def prodWt (s : Finset ℕ) := ∏ q ∈ s, (q:ℝ)⁻¹
noncomputable def subsetSum (s : Finset ℕ) := ∏ q ∈ s, (1+(q:ℝ)⁻¹)

lemma prodWt_nonneg (s : Finset ℕ) : 0 ≤ prodWt s :=
  prod_nonneg fun _ _ => by positivity

lemma subsetSum_nonneg (s : Finset ℕ) : 0 ≤ subsetSum s :=
  prod_nonneg fun _ _ => by positivity

lemma subsetSum_bound {s : Finset ℕ} {L : ℝ} (hs : mass s ≤ L) :
    subsetSum s ≤ Real.exp L := by
  refine le_trans ?_ (Real.exp_le_exp.mpr hs)
  unfold subsetSum mass
  rw [Real.exp_sum]
  apply prod_le_prod (fun _ _ => by positivity)
  intro q _
  rw [one_div,add_comm]
  exact Real.add_one_le_exp _

lemma coupon_one {s : Finset ℕ} {L : ℝ} (hs : mass s ≤ L) :
    (∑ t ∈ s.powerset.erase ∅, prodWt t) ≤
      Real.exp (-Real.exp (-L)) * subsetSum s := by
  have ho := sum_erase_add s.powerset prodWt (a := ∅) (by simp)
  have he : (∑ t ∈ s.powerset, prodWt t) = subsetSum s := (prod_one_add s).symm
  have h0 : prodWt ∅ = 1 := prod_empty
  rw [he,h0] at ho
  have h1 := mul_le_mul_of_nonneg_left (subsetSum_bound hs) (Real.exp_pos (-L)).le
  rw [Real.exp_neg,inv_mul_cancel₀ (Real.exp_pos _).ne'] at h1
  have h2 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-Real.exp (-L)))
    (subsetSum_nonneg s)
  rw [Real.exp_neg L] at h2 ⊢
  linarith

lemma coupon_split (A : Finset (Finset ℕ)) (P B : Finset ℕ)
    (h : ∀ s ∈ A, s ⊆ P ∧ ∃ p ∈ s, p ∈ B) :
    (∑ s ∈ A, prodWt s) ≤ (∑ t ∈ (P ∩ B).powerset.erase ∅, prodWt t) *
      ∑ u ∈ A.image (fun s => s \ B), prodWt u := by
  let i := fun s : Finset ℕ => (s ∩ B,s \ B)
  have hu (s : Finset ℕ) : (i s).1 ∪ (i s).2 = s := by
    dsimp [i]
    ext p
    simp only [mem_union,mem_inter,Finset.mem_sdiff]
    tauto
  have hi : Set.InjOn i ↑A := fun s _ t _ he =>
    (hu s).symm.trans ((congrArg (fun a : Finset ℕ × Finset ℕ => a.1 ∪ a.2) he).trans (hu t))
  have hs : A.image i ⊆ ((P ∩ B).powerset.erase ∅) ×ˢ (A.image (fun s => s \ B)) := by
    intro x hx
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
    obtain ⟨hp,p,hp1,hp2⟩ := h s hs
    exact mem_product.mpr ⟨mem_erase.mpr ⟨nonempty_iff_ne_empty.mp
      ⟨p,mem_inter.mpr ⟨hp1,hp2⟩⟩,mem_powerset.mpr (inter_subset_inter_right hp)⟩,
      mem_image_of_mem _ hs⟩
  let f := fun a : Finset ℕ × Finset ℕ => prodWt a.1 * prodWt a.2
  calc
    _ = ∑ x ∈ A.image i, f x := by
      rw [sum_image hi]
      apply sum_congr rfl
      intro s _
      exact (prod_inter_mul_prod_sdiff s B (fun q => (q:ℝ)⁻¹)).symm
    _ ≤ _ := by
      refine le_trans (sum_le_sum_of_subset_of_nonneg hs (f := f)
        (fun x _ _ => mul_nonneg (prodWt_nonneg _) (prodWt_nonneg _))) ?_
      rw [sum_product,sum_mul]
      apply le_of_eq
      apply sum_congr rfl
      intro t _
      rw [mul_sum]


lemma coupon_all {C : Finset ℕ} {F : ℕ → Finset ℕ} {L : ℝ} (hF : Sep C F)
    (hm : ∀ i ∈ C, mass (F i) ≤ L) (A : Finset (Finset ℕ)) (P : Finset ℕ)
    (hA : ∀ s ∈ A, s ⊆ P ∧ Hits C F s) :
    (∑ s ∈ A, prodWt s) ≤ Real.exp (-Real.exp (-L)) ^ C.card * subsetSum P := by
  induction C using Finset.induction_on generalizing A P with
  | empty =>
    simp only [card_empty,pow_zero,one_mul]
    unfold subsetSum
    rw [prod_one_add]
    exact sum_le_sum_of_subset_of_nonneg (fun s hs => mem_powerset.mpr (hA s hs).1)
      fun s _ _ => prodWt_nonneg s
  | @insert i C hi ih =>
    have h1 := coupon_split A P (F i) (fun s hs =>
      ⟨(hA s hs).1,(hA s hs).2 i (mem_insert_self ..)⟩)
    have h2 := coupon_one ((mass_mono (inter_subset_right (s₁ := P))).trans
      (hm i (mem_insert_self ..)))
    have h3 : Sep C F := fun j hj k hk => hF j (mem_insert_of_mem hj) k (mem_insert_of_mem hk)
    have h4 := ih h3 (fun j hj => hm j (mem_insert_of_mem hj))
      (A.image (fun s => s \ F i)) (P \ F i) (by
        intro x hx
        obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
        refine ⟨sdiff_subset_sdiff (hA s hs).1 (Subset.refl _),?_⟩
        intro j hj
        obtain ⟨q,hq,hqj⟩ := (hA s hs).2 j (mem_insert_of_mem hj)
        have hd := hF i (mem_insert_self ..) j (mem_insert_of_mem hj)
          (by rintro rfl; contradiction)
        exact ⟨q,Finset.mem_sdiff.mpr ⟨hq,fun hqi => disjoint_left.mp hd hqi hqj⟩,hqj⟩)
    refine h1.trans ((mul_le_mul h2 h4 (sum_nonneg (fun s _ => prodWt_nonneg s))
      (mul_nonneg (Real.exp_pos _).le (subsetSum_nonneg _))).trans ?_)
    rw [card_insert_of_notMem hi,pow_succ']
    have he : subsetSum (P ∩ F i) * subsetSum (P \ F i) = subsetSum P :=
      prod_inter_mul_prod_sdiff ..
    exact le_of_eq (by rw [← he]; ring)


lemma coupon_numbers {C : Finset ℕ} {F : ℕ → Finset ℕ} {L : ℝ} (hF : Sep C F)
    (hm : ∀ i ∈ C, mass (F i) ≤ L) {A : Finset ℕ} {X : ℕ}
    (hA : ∀ m ∈ A, Squarefree m ∧ m ≤ X ∧ Hits C F m.primeFactors) :
    (∑ m ∈ A, (m:ℝ)⁻¹) ≤ Real.exp (-Real.exp (-L)) ^ C.card *
      subsetSum (Nat.primesLE X) := by
  have hi : Set.InjOn Nat.primeFactors ↑A := by
    intro m hm n hn he
    rw [← Nat.prod_primeFactors_of_squarefree (hA m hm).1,
        ← Nat.prod_primeFactors_of_squarefree (hA n hn).1,he]
  have hb := coupon_all hF hm (A.image Nat.primeFactors) (Nat.primesLE X) (by
    intro s hs
    obtain ⟨m,hmem,rfl⟩ := mem_image.mp hs
    obtain ⟨_,hx,hh⟩ := hA m hmem
    exact ⟨fun p hp => Nat.mem_primesLE.mpr
      ⟨(Nat.le_of_mem_primeFactors hp).trans hx,Nat.prime_of_mem_primeFactors hp⟩,hh⟩)
  rw [sum_image hi] at hb
  refine le_trans (le_of_eq ?_) hb
  apply sum_congr rfl
  intro m hm
  rw [prodWt,prod_inv_distrib,← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree (hA m hm).1]

lemma subsetSum_size {X : ℕ} (hx : 2 ≤ X) (hl : 1 ≤ Real.log X) :
    subsetSum (Nat.primesLE X) ≤ Real.exp 5 * Real.log X := by
  have h := weight_prod hx (fun p => (p:ℝ)⁻¹) (fun _ => by positivity)
  simp only [sub_self,sum_const_zero,Real.exp_zero,one_mul] at h
  refine h.trans ?_
  rw [show (5:ℝ) = 4+1 by norm_num,Real.exp_add,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by nlinarith [Real.exp_one_gt_d9]) (Real.exp_pos _).le

end OMA.A277312
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

def palette (n : ℕ) := range (2^n)
def cutoff (n : ℕ) := n * 2^n
noncomputable def reward (n : ℕ) := (n:ℝ)*Real.log 2 - Real.log (64*n)
def SmallClasses (n : ℕ) (F : ℕ → Finset ℕ) :=
  Sep (palette n) F ∧ ∀ i ∈ palette n, mass (F i) ≤ reward n

lemma palette_card (n : ℕ) : (palette n).card = 2^n := card_range _

lemma cutoff_bar (n : ℕ) : cutoff n ≤ 2^(2*n) := by
  rw [two_mul,pow_add]
  exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le

lemma cutoff_mono : Monotone cutoff := by
  intro n m h
  unfold cutoff
  gcongr
  norm_num

lemma reward_exp {n : ℕ} (hn : 1 ≤ n) :
    Real.exp (-reward n) = 64*n / (2:ℝ)^n := by
  unfold reward
  rw [neg_sub,Real.exp_sub,Real.exp_log (by positivity),Real.exp_nat_mul,Real.exp_log (by norm_num)]

lemma coupon_decay {n R : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ R) (hR : R ≤ cutoff n) :
    (2:ℝ)^n * Real.exp (-Real.exp (-reward n))^(2^n-1:ℕ) ≤ 1 / (R:ℝ)^10 := by
  have hl : Real.log R ≤ (2:ℝ)*n := by
    have hh := Real.log_le_log (by positivity : 0 < (R:ℝ))
      (by exact_mod_cast hR.trans (cutoff_bar n) : (R:ℝ) ≤ (2:ℝ)^(2*n))
    rw [Real.log_pow] at hh
    push_cast at hh
    nlinarith [Real.log_two_lt_d9,Nat.cast_nonneg (α:=ℝ) n]
  have hp : (2:ℝ) ≤ 2^n := by exact_mod_cast Nat.le_self_pow (by omega) 2
  have hu : 32*(n:ℝ) ≤ ((2^n-1:ℕ):ℝ)*Real.exp (-reward n) := by
    rw [Nat.cast_sub (by exact Nat.one_le_pow _ _ (by decide)),Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,
      reward_exp hn,← mul_div_assoc,le_div_iff₀ (by positivity)]
    nlinarith [Nat.cast_nonneg (α:=ℝ) n]
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_exp,
    Real.log_div (by norm_num) (by positivity),Real.log_one,Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  nlinarith only [hu,hl,Real.log_two_lt_d9,Nat.cast_nonneg (α:=ℝ) n]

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

open scoped Classical in
noncomputable def allBut (n R Y : ℕ) (F : ℕ → Finset ℕ) (i : ℕ) :=
  (Icc 3 (Y / levelR R ^ 1000)).filter fun m =>
    Squarefree m ∧ Hits ((palette n).erase i) F m.primeFactors

noncomputable def saturated (n R Y : ℕ) (F : ℕ → Finset ℕ) :=
  (palette n).biUnion (allBut n R Y F)

lemma saturated_sub (n R Y : ℕ) (F : ℕ → Finset ℕ) :
    saturated n R Y F ⊆ Icc 3 (Y / levelR R ^ 1000) := by
  classical
  intro m hm
  obtain ⟨_,_,h⟩ := mem_biUnion.mp hm
  exact (mem_filter.mp h).1

lemma saturated_mass {n R Y : ℕ} {F : ℕ → Finset ℕ}
    (hn : 1 ≤ n) (hr : 1 ≤ R) (hR : R ≤ cutoff n) (hy : Y ≤ sizeR R)
    (hX : 2 ≤ sizeR R) (hl : 1 ≤ Real.log (sizeR R)) (hf : SmallClasses n F) :
    (∑ m ∈ saturated n R Y F, (m:ℝ)⁻¹) ≤ Real.exp 5 / (R:ℝ)^10 * Real.log (sizeR R) := by
  classical
  let X := sizeR R
  have h (i : ℕ) (hi : i ∈ palette n) : mass (allBut n R Y F i) ≤
      Real.exp (-Real.exp (-reward n))^(2^n-1:ℕ) * subsetSum (Nat.primesLE X) := by
    have hc : ((palette n).erase i).card = 2^n-1 := by rw [card_erase_of_mem hi,palette_card]
    rw [← hc,mass]
    simp only [one_div]
    apply coupon_numbers (F := F)
    · intro j hj k hk
      exact hf.1 j (mem_of_mem_erase hj) k (mem_of_mem_erase hk)
    · exact fun j hj => hf.2 j (mem_of_mem_erase hj)
    · intro m hm
      obtain ⟨hmem,hs,hh⟩ := mem_filter.mp hm
      exact ⟨hs,((mem_Icc.mp hmem).2.trans (Nat.div_le_self ..)).trans hy,hh⟩
  have hu := (mass_biUnion_le (palette n) (allBut n R Y F)).trans (sum_le_sum h)
  rw [sum_const,nsmul_eq_mul,palette_card,Nat.cast_pow,Nat.cast_ofNat,← mul_assoc] at hu
  have hu' := hu.trans (mul_le_mul (coupon_decay hn hr hR) (subsetSum_size hX hl)
    (subsetSum_nonneg _) (by positivity))
  unfold mass at hu'
  simp only [one_div] at hu'
  exact hu'.trans (le_of_eq (by ring))

end OMA.A277312
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

def Rainbow (C : Finset ℕ) (F : ℕ → Finset ℕ) (p : ℕ) :=
  ∃ k < p^2, k - carmichael k = p ∧ Hits C F k.primeFactors

lemma after_removal {n m q : ℕ} {F : ℕ → Finset ℕ}
    (hF : Sep (palette n) F) (hm : 2 < m) (hq : q.Prime)
    (hh : Hits (palette n) F (m*q).primeFactors) :
    ∃ i ∈ palette n, Hits ((palette n).erase i) F m.primeFactors := by
  rw [Nat.primeFactors_mul (by omega) hq.ne_zero,hq.primeFactors] at hh
  by_cases h : ∃ i ∈ palette n, q ∈ F i
  · obtain ⟨i,hi,hqi⟩ := h
    refine ⟨i,hi,?_⟩
    intro j hj
    obtain ⟨hne,hj⟩ := mem_erase.mp hj
    obtain ⟨r,hr,hr'⟩ := hh j hj
    rcases mem_union.mp hr with hr | hr
    · exact ⟨r,hr,hr'⟩
    · obtain rfl := mem_singleton.mp hr
      exact (disjoint_left.mp (hF j hj i hi hne) hr' hqi).elim
  · have h0 : 0 ∈ palette n := mem_range.mpr (by positivity)
    refine ⟨0,h0,?_⟩
    intro j hj
    have hj' := mem_of_mem_erase hj
    obtain ⟨r,hr,hr'⟩ := hh j hj'
    rcases mem_union.mp hr with hr | hr
    · exact ⟨r,hr,hr'⟩
    · obtain rfl := mem_singleton.mp hr
      exact (h ⟨j,hj',hr'⟩).elim

def Fits (n R : ℕ) (F : ℕ → Finset ℕ) :=
  1 ≤ n ∧ R ≤ cutoff n ∧ SmallClasses n F

open scoped Classical in
noncomputable def rainCo (n R Y : ℕ) (F : ℕ → Finset ℕ) :=
  if Fits n R F then saturated n R Y F else ∅

lemma rain_regular (n : ℕ → ℕ) (F : ℕ → ℕ → Finset ℕ) :
    Regular fun R p => Fits (n R) R (F R) → ¬ Rainbow (palette (n R)) (F R) p := by
  classical
  let A := fun R Y => rainCo (n R) R Y (F R)
  have ha : ∀ R Y, A R Y ⊆ Icc 3 (Y / levelR R ^ 1000) := by
    intro R Y
    unfold A rainCo
    split
    · exact saturated_sub ..
    · exact empty_subset _
  have hb : Light fun R Y => anyCover Y (levelR R) (A R Y) := by
    apply cover_light ha saving_ten
    filter_upwards [log_size_top.eventually (eventually_ge_atTop 1),eventually_ge_atTop 1,
      size_tendsto.eventually (eventually_ge_atTop 2)] with R hl hr hx Y hy
    unfold A rainCo
    split
    · rename_i h
      exact saturated_mass h.1 hr h.2.1 hy hx hl h.2.2
    · rw [sum_empty]
      positivity
  refine ⟨_,(smooth_light.image (fun k => k - carmichael k)).union hb,?_⟩
  filter_upwards [eventually_ge_atTop 1] with R hr p hpr he Y h2p hy hout hfit h
  obtain ⟨k,hk,hkp,hh⟩ := h
  rw [mem_union,not_or] at hout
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
  apply hout.2
  refine anyCover_mem_prime hV hpr hvp hpk hx hsq hkp hn hq ?_
  intro m hm hs' hd hmul q hprq heq
  rw [heq] at hh
  obtain ⟨i,hi,hm'⟩ := after_removal hfit.2.2.1 hm hprq hh
  unfold A rainCo
  rw [if_pos hfit]
  exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_Icc.mpr ⟨hm,
    (Nat.le_div_iff_mul_le (pow_pos (show 0 < V by unfold V; omega) 1000)).mpr hmul⟩,hs',hm'⟩⟩

lemma rain_uniform : ∀ᶠ R : ℕ in atTop, ∀ n F, Fits n R F →
    ∀ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p ∧ scale p = R ∧ Rainbow (palette n) F p) →
      mass s ≤ errRate R := by
  let P := fun (R : ℕ) (w : ℕ × (ℕ → Finset ℕ)) => Fits w.1 R w.2 →
    ∀ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p ∧ scale p = R ∧ Rainbow (palette w.1) w.2 p) →
      mass s ≤ errRate R
  have h : ∀ᶠ R : ℕ in atTop, ∀ w, P R w := by
    apply uniform_eventually
    intro g
    filter_upwards [(rain_regular (fun R => (g R).1) (fun R => (g R).2)).mass_bound] with
      R hR hf s hs
    refine le_trans (mass_mono ?_) hR
    intro p hp
    obtain ⟨hpr,he,hr⟩ := hs p hp
    exact mem_omitted _ hpr he fun hn => hn hf hr
  filter_upwards [h] with R hr n F
  exact hr (n,F)

end OMA.A277312
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

def Allowed (s : Finset ℕ) (p : ℕ) :=
  (∃ k < p^2, k - carmichael k = p) → Avoids s p

lemma independent_insert {s : Finset ℕ} {p : ℕ} (hs : Independent s)
    (h2 : ∀ q ∈ s, 2 < q ∧ q < p) (hp : p.Prime) (hp2 : 2 < p) (ha : Allowed s p) :
    Independent (insert p s) := by
  intro q hq
  have hh : q.Prime ∧ 2 < q ∧ q ≤ p ∧ Allowed s q := by
    rcases mem_insert.mp hq with h | h
    · subst q; exact ⟨hp,hp2,le_rfl,ha⟩
    · exact ⟨(hs q h).1,(h2 q h).1,(h2 q h).2.le,(hs q h).2⟩
  obtain ⟨hpr,hq2,hqp,hallow⟩ := hh
  refine ⟨hpr,fun hw => ?_⟩
  obtain ⟨k,hk,he,hd⟩ := hallow hw
  refine ⟨k,hk,he,disjoint_left.mpr ?_⟩
  intro r hr hr'
  rcases mem_insert.mp hr' with h | h
  · have := witness_factor_lt hpr hq2 hk he hr
    omega
  · exact disjoint_left.mp hd hr h

lemma blocked_rainbow {p : ℕ} {C : Finset ℕ} {F : ℕ → Finset ℕ}
    (hc : C.Nonempty) (h : ¬ ∃ i ∈ C, Allowed (F i) p) : Rainbow C F p := by
  classical
  obtain ⟨i,hi⟩ := hc
  have hw : ∃ k < p^2, k - carmichael k = p := by
    by_contra hn
    exact h ⟨i,hi,fun he => (hn he).elim⟩
  obtain ⟨k,hk,he⟩ := hw
  refine ⟨k,hk,he,fun j hj => ?_⟩
  by_contra! hq
  exact h ⟨j,hj,fun _ => ⟨k,hk,he,disjoint_left.mpr hq⟩⟩

lemma greedy (C : Finset ℕ) (hc : C.Nonempty) (s : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ 2 < p) :
    ∃ F : ℕ → Finset ℕ, Sep C F ∧ (∀ i ∈ C, F i ⊆ s ∧ Independent (F i)) ∧
      ∀ p ∈ s, p ∉ C.biUnion F → Rainbow C F p := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hne : s.Nonempty
    · let p := s.max' hne
      have hp : p ∈ s := max'_mem s hne
      have ha : ∀ q ∈ s.erase p, q < p := by
        intro q hq
        obtain ⟨hn,hm⟩ := mem_erase.mp hq
        exact lt_of_le_of_ne (le_max' s _ hm) hn
      obtain ⟨F,hF,hsub,hcov⟩ := ih (s.erase p) (erase_ssubset hp)
        (fun q hq => hs q (mem_of_mem_erase hq))
      have hmiss : ∀ i ∈ C, p ∉ F i := fun i hi hh =>
        notMem_erase _ _ ((hsub i hi).1 hh)
      by_cases h : ∃ i ∈ C, Allowed (F i) p
      · obtain ⟨i,hi,hallow⟩ := h
        let G := fun j => if j = i then insert p (F j) else F j
        have mono (j : ℕ) : F j ⊆ G j := by unfold G; split <;> simp
        refine ⟨G,?_,?_,?_⟩
        · intro j hj k hk hjk
          have hd := hF j hj k hk hjk
          unfold G
          split <;> split
          · exfalso; exact hjk (by simp_all)
          · exact disjoint_insert_left.mpr ⟨hmiss k hk,hd⟩
          · exact disjoint_insert_right.mpr ⟨hmiss j hj,hd⟩
          · exact hd
        · intro j hj
          have h1 := (hsub j hj).1.trans (erase_subset ..)
          unfold G
          split
          · rename_i he
            subst j
            refine ⟨insert_subset hp h1,independent_insert (hsub i hi).2 ?_
              (hs p hp).1 (hs p hp).2 hallow⟩
            exact fun q hq => ⟨(hs q (h1 hq)).2,ha q ((hsub i hi).1 hq)⟩
          · exact ⟨h1,(hsub j hj).2⟩
        · intro q hq hnot
          have hqp : q ≠ p := by
            rintro rfl
            exact hnot (mem_biUnion.mpr ⟨i,hi,by simp [G]⟩)
          have hnot' : q ∉ C.biUnion F := by
            intro hq'
            obtain ⟨j,hj,h⟩ := mem_biUnion.mp hq'
            exact hnot (mem_biUnion.mpr ⟨j,hj,mono j h⟩)
          obtain ⟨k,hk,he,hh⟩ := hcov q (mem_erase.mpr ⟨hqp,hq⟩) hnot'
          refine ⟨k,hk,he,fun j hj => ?_⟩
          obtain ⟨r,hr,hr'⟩ := hh j hj
          exact ⟨r,hr,mono j hr'⟩
      · refine ⟨F,hF,fun i hi => ⟨(hsub i hi).1.trans (erase_subset ..),(hsub i hi).2⟩,?_⟩
        intro q hq hnot
        by_cases hqp : q = p
        · exact hqp.symm ▸ blocked_rainbow hc h
        · exact hcov q (mem_erase.mpr ⟨hqp,hq⟩) hnot
    · rw [not_nonempty_iff_eq_empty.mp hne]
      refine ⟨fun _ => ∅,?_,?_,?_⟩ <;> simp [Sep,Independent]

end OMA.A277312
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

lemma bounded_blocks {s : Finset ℕ} {R₀ : ℕ} (hs : ∀ p ∈ s, Nat.Prime p)
    (h : ∀ R ≥ R₀, mass (s.filter (fun p => scale p = R)) ≤ errRate R) :
    mass s ≤ mass (Nat.primesLE (sizeR R₀)) + ∑' n, errRate n := by
  let A := s.filter fun p => scale p < R₀
  let B := s.filter fun p => ¬ scale p < R₀
  have h1 : mass A ≤ mass (Nat.primesLE (sizeR R₀)) := by
    apply mass_mono
    intro p hp
    obtain ⟨hm,hp⟩ := mem_filter.mp hp
    have := (scale_le p).trans (size_mono hp.le)
    exact Nat.mem_primesLE.mpr ⟨by omega,hs p hm⟩
  have h2 : mass B ≤ ∑' n, errRate n := by
    have hsum : Summable errRate :=
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left 4
    unfold mass
    rw [← sum_fiberwise_of_maps_to (g := scale) (s := B)
      (t := B.image scale) (fun _ h => mem_image_of_mem _ h)]
    refine le_trans ?_ (hsum.sum_le_tsum (B.image scale) (fun _ _ => by unfold errRate; positivity))
    apply sum_le_sum
    intro R hr
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hr
    exact (mass_mono (filter_subset_filter _ (filter_subset _ s))).trans
      (h _ (le_of_not_gt (mem_filter.mp hp).2))
  have he : mass A + mass B = mass s := sum_filter_add_sum_filter_not ..
  exact he.symm.le.trans (add_le_add h1 h2)

lemma bounded_rain :
    ∃ D : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ F, SmallClasses n F → ∀ s : Finset ℕ,
      (∀ p ∈ s, Nat.Prime p ∧ scale p ≤ cutoff n ∧ Rainbow (palette n) F p) → mass s ≤ D := by
  obtain ⟨R₀,hR⟩ := eventually_atTop.mp rain_uniform
  refine ⟨mass (Nat.primesLE (sizeR R₀)) + ∑' n, errRate n,?_⟩
  intro n hn F hF s hs
  apply bounded_blocks (fun p hp => (hs p hp).1)
  intro R hr
  by_cases hx : R ≤ cutoff n
  · refine hR R hr n F ⟨hn,hx,hF⟩ _ ?_
    intro p hp
    obtain ⟨hm,he⟩ := mem_filter.mp hp
    exact ⟨(hs p hm).1,he,(hs p hm).2.2⟩
  · have he : s.filter (fun p => scale p = R) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hm,he⟩ := mem_filter.mp hp
      exact hx (he ▸ (hs p hm).2.1)
    rw [he,mass,sum_empty]
    unfold errRate
    positivity

lemma cutoff_top : Tendsto cutoff atTop atTop :=
  tendsto_atTop_mono (f := id) (fun n => Nat.le_mul_of_pos_right n (by positivity)) tendsto_id

lemma size_doubles (R : ℕ) : 2 * sizeR R ≤ sizeR (R+1) := by
  have h : levelR R ≤ levelR (R+1) := by unfold levelR; gcongr <;> norm_num
  unfold sizeR
  calc
    2*levelR R^exponentR R ≤ levelR R*levelR R^exponentR R :=
      Nat.mul_le_mul_right _ (level_ge R)
    _ = levelR R^(exponentR R+1) := (pow_succ' ..).symm
    _ ≤ _ := by
      have : 1 ≤ levelR (R+1) := by have := level_ge (R+1); omega
      have hh : exponentR R + 1 ≤ exponentR (R+1) := by unfold exponentR; omega
      gcongr

def oddBlock (T : ℕ) := (Nat.primesLE (sizeR (T-1))).filter (fun p => p%2=1)

lemma oddBlock_mem {p T : ℕ} (ht : 1 ≤ T) (hp : p ∈ oddBlock T) :
    p.Prime ∧ 2 < p ∧ scale p ≤ T := by
  obtain ⟨hm,ho⟩ := mem_filter.mp hp
  obtain ⟨hx,hpr⟩ := Nat.mem_primesLE.mp hm
  have h2 := (Nat.mul_le_mul_left 2 hx).trans (size_doubles (T-1))
  rw [Nat.sub_add_cancel ht] at h2
  exact ⟨hpr,by have := hpr.two_le; omega,Nat.find_min' (find_scale p) h2⟩

lemma oddBlock_large (D : ℝ) :
    ∀ᶠ T : ℕ in atTop, (T:ℝ)+D < mass (oddBlock T) := by
  obtain ⟨C,hC⟩ := mertens_nat Nat.prime_two
  have ht : Tendsto (fun T : ℕ => T-1) atTop atTop := by
    apply tendsto_atTop.2
    intro x
    filter_upwards [eventually_ge_atTop (x+1)] with T h
    omega
  filter_upwards [ht.eventually (size_tendsto.eventually (eventually_ge_atTop 3)),
    eventually_ge_atTop 1,(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_gt_atTop (4*(C+D)))] with T hx hT hh
  refine lt_of_lt_of_le ?_ (hC (sizeR (T-1)) hx)
  have h := loglog_range (T-1)
  rw [Nat.cast_sub hT,Nat.cast_one] at h
  push_cast
  linarith


lemma reward_card {n : ℕ} (hn : 1 ≤ n) :
    ((palette n).card:ℝ)*reward n ≤ cutoff n := by
  have h1 : (1:ℝ) ≤ 64*n := by linarith [show (1:ℝ) ≤ n by exact_mod_cast hn]
  have h2 : reward n ≤ n := by
    unfold reward
    nlinarith [Real.log_nonneg h1,Real.log_two_lt_d9,Nat.cast_nonneg (α:=ℝ) n]
  rw [palette_card,cutoff,Nat.cast_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right h2 (by positivity)

theorem independent_lower :
    ∀ᶠ n : ℕ in atTop, ∃ S : Finset ℕ, Independent S ∧ (∀ p ∈ S, scale p ≤ cutoff n) ∧
      reward n < mass S := by
  classical
  obtain ⟨D,hD⟩ := bounded_rain
  filter_upwards [cutoff_top.eventually (oddBlock_large D),eventually_ge_atTop 1]
    with n hh hn
  let s := oddBlock (cutoff n)
  let C := palette n
  have ht : 1 ≤ cutoff n := Nat.mul_pos hn (by positivity)
  have hs := fun p (hp : p ∈ s) => oddBlock_mem ht hp
  obtain ⟨F,hF,hsub,hcov⟩ := greedy C ⟨0,mem_range.mpr (by positivity)⟩ s
    (fun p hp => ⟨(hs p hp).1,(hs p hp).2.1⟩)
  by_contra! hc
  have hm (i : ℕ) (hi : i ∈ C) : mass (F i) ≤ reward n :=
    hc _ (hsub i hi).2 (fun p hp => (hs p ((hsub i hi).1 hp)).2.2)
  have h1 : mass (C.biUnion F) ≤ cutoff n := by
    refine (mass_biUnion_le C F).trans ((sum_le_sum hm).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    exact reward_card hn
  have h2 : mass (s \ C.biUnion F) ≤ D := by
    apply hD n hn F ⟨hF,hm⟩
    intro p hp
    obtain ⟨hp,hout⟩ := Finset.mem_sdiff.mp hp
    exact ⟨(hs p hp).1,(hs p hp).2.2,hcov p hp hout⟩
  have h3 : s ⊆ C.biUnion F ∪ (s \ C.biUnion F) := by
    intro p hp
    by_cases h : p ∈ C.biUnion F
    · exact mem_union_left _ h
    · exact mem_union_right _ (Finset.mem_sdiff.mpr ⟨hp,h⟩)
  exact hh.not_ge ((mass_mono h3).trans ((mass_union_le ..).trans (add_le_add h1 h2)))

lemma reward_top : Tendsto reward atTop atTop := by
  apply tendsto_atTop.2
  intro D
  filter_upwards [log_error (c := 1/2) (by norm_num) (D + Real.log 64),
    eventually_ge_atTop 1] with n hd hn
  unfold reward
  rw [Real.log_mul (by norm_num) (by positivity)]
  nlinarith [Real.log_two_gt_d9,log_nat_nonneg n,Nat.cast_nonneg (α:=ℝ) n]

theorem independent_unbounded (D : ℝ) : ∃ S : Finset ℕ, Independent S ∧ D < mass S := by
  obtain ⟨n,⟨S,hS,_,hm⟩,hD⟩ := (independent_lower.and
    (reward_top.eventually (eventually_ge_atTop D))).exists
  exact ⟨S,hS,hD.trans_lt hm⟩

end OMA.A277312
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

def goodD (A B C r d : ℕ) : Prop :=
  d ≤ r ∧ Nat.Coprime d A ∧ (A*r+B) ≡ C [MOD d]

instance (A B C r d : ℕ) : Decidable (goodD A B C r d) := by
  unfold goodD; infer_instance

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

lemma rare_light (A B C : ℕ → ℕ → ℕ → ℕ) : Light fun R Y => rareCase R Y A B C := by
  apply light_simple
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

def badSimple (R Y : ℕ) := rareCase R Y (fun _ _ _ => 1) (fun _ _ _ => 0) (fun _ _ _ => 1)
def badSlope (R Y : ℕ) := rareCase R Y (fun u g h => g*u-carmichael u/h)
  (fun u _ h => carmichael u/h) (fun _ _ _ => 0)

lemma both_light : Light fun R Y => badSimple R Y ∪ badSlope R Y :=
  (rare_light _ _ _).union (rare_light _ _ _)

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

lemma sharpW_pos (R : ℕ) : 0 < sharpW R :=
  mul_pos (Real.exp_pos _) (by linarith [log_nat_nonneg (upperCap R+2)])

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

lemma sharp_row_count {R k X V m g : ℕ} (hX : 2 ≤ X) (hV : 2 ≤ V) (hm : 2 < m)
    (hd : g ∈ divs X m) (hgcap : g ≤ capG R) (ho : Ordinary R X k) (hdm : m ∣ k)
    (hsize : X ≤ sizeR R) (hlog : Real.log (sizeR R) ≤ (2:ℝ)^(5*R)) :
    ((row X V m g).card:ℝ) ≤
      (4 * X * sharpW R ^ 2 / (Real.log V)^2) * (m:ℝ)⁻¹ * (g:ℝ)⁻¹ + (V:ℝ)^640 := by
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
  have hsg := ho.total_support hdm hm (mem_Icc.mpr ⟨hg,hgcap⟩) (Nat.dvd_of_mem_divisors hgd)
  have hr := sharp_ratio (show 0 < 2*g*b*carmichael m by positivity)
    (hE.trans (Nat.pow_le_pow_left hsize _)) hsg hlog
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
    _ ≤ 2 * ((X/(m*g)+1:ℕ):ℝ) * sharpW R ^ 2 / (Real.log V)^2 := by gcongr
    _ ≤ _ := by
      have ht := mul_le_mul_of_nonneg_right hN (sq_nonneg (sharpW R))
      field_simp
      nlinarith only [ht]

def capped (X R m : ℕ) := (divs X m).filter (· ≤ capG R)

def sharpCover (R X V : ℕ) (A : Finset ℕ) :=
  A.biUnion fun m => (capped X R m).biUnion (row X V m)

lemma sharp_divs_count {R k X m : ℕ} (hm : 2 < m) (h : m ≤ X)
    (ho : Ordinary R X k) (hdm : m ∣ k)
    (hsize : X ≤ sizeR R) (hlog : Real.log (sizeR R) ≤ (2:ℝ)^(5*R)) :
    ∑ g ∈ capped X R m, (g:ℝ)⁻¹ ≤ sharpW R := by
  have hl := lam_pos (show 0 < m by omega)
  have hs := (ho.lam_support hdm).trans (show baseCap R ≤ upperCap R by unfold upperCap; omega)
  have hu := ((lam_le_self (show 0 < m by omega)).trans (h.trans hsize)).trans
    (Nat.le_self_pow (by decide : 5 ≠ 0) _)
  refine le_trans ?_ ((divsum hl).trans (sharp_ratio hl hu hs hlog))
  exact sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans (filter_subset _ _))
    fun _ _ _ => by positivity

lemma sharp_fibers_count {R k X V m : ℕ} (hX : 2 ≤ X) (hV : 2 ≤ V) (hm : 2 < m) (h : m ≤ X)
    (hτ : (divs X m).card ≤ V^350) (ho : Ordinary R X k) (hdm : m ∣ k)
    (hsize : X ≤ sizeR R) (hlog : Real.log (sizeR R) ≤ (2:ℝ)^(5*R)) :
    (((capped X R m).biUnion (row X V m)).card : ℝ) ≤
    (4 * X * sharpW R ^ 3 / (Real.log V)^2) * (m:ℝ)⁻¹ + (V:ℝ)^990 := by
  refine le_trans (Nat.cast_le.mpr card_biUnion_le) ?_
  rw [Nat.cast_sum]
  refine (sum_le_sum (fun _ hd => sharp_row_count hX hV hm (mem_filter.mp hd).1 (mem_filter.mp hd).2 ho hdm hsize hlog)).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  apply _root_.add_le_add
  · refine (mul_le_mul_of_nonneg_left (sharp_divs_count hm h ho hdm hsize hlog) (by positivity :
      0 ≤ (4 * (X:ℝ) * sharpW R ^ 2 / (Real.log V)^2) * (m:ℝ)⁻¹)).trans ?_
    exact le_of_eq (by ring)
  · have hc : ((capped X R m).card:ℝ) ≤ (V:ℝ)^350 := by
      exact_mod_cast ((card_filter_le _ _).trans hτ : (capped X R m).card ≤ V^350)
    exact (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (V:ℝ)^640)).trans
      (le_of_eq (by rw [← pow_add]))

lemma sharpCover_count {R X V : ℕ} (hX : 2 ≤ X) (hV : 2 ≤ V)
    (hτ : ∀ m ≤ X, (divs X m).card ≤ V^350) {A : Finset ℕ} (ha : A ⊆ Icc 3 (X / V^1000))
    (ho : ∀ m ∈ A, ∃ k, Ordinary R X k ∧ m ∣ k)
    (hsize : X ≤ sizeR R) (hlog : Real.log (sizeR R) ≤ (2:ℝ)^(5*R)) :
    ((sharpCover R X V A).card : ℝ) ≤
    4 * X * sharpW R ^ 3 * (∑ m ∈ A, (m:ℝ)⁻¹) / (Real.log V)^2 + (X:ℝ)/(V:ℝ)^10 := by
  have hV0 : 0 < V := by omega
  unfold sharpCover
  refine le_trans (Nat.cast_le.mpr card_biUnion_le) ?_
  rw [Nat.cast_sum]
  have hstep (m : ℕ) (hm : m ∈ A) :
      (((capped X R m).biUnion (row X V m)).card : ℝ) ≤
        (4 * X * sharpW R ^ 3 / (Real.log V)^2) * (m:ℝ)⁻¹ + (V:ℝ)^990 := by
    obtain ⟨hl,hu⟩ := mem_Icc.mp (ha hm)
    have h := hu.trans (Nat.div_le_self ..)
    obtain ⟨k,hk,hd⟩ := ho m hm
    exact sharp_fibers_count hX hV hl h (hτ m h) hk hd hsize hlog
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
open Finset Filter Real ArithmeticFunction

noncomputable def raiseBy (R : ℕ) := ⌊(R:ℝ)/(1000 * Real.log R)⌋₊
noncomputable def boost (R : ℕ) := levelR R ^ raiseBy R
noncomputable def roughCut (R : ℕ) := boost R ^ 1000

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

lemma High.hV {R : ℕ} (h : High R) : levelR R ≤ boost R :=
  Nat.le_self_pow (by have := h.h1; omega) _

lemma High.hZ {R : ℕ} (h : High R) : 2 ≤ roughCut R :=
  (level_ge R).trans (h.hV.trans (Nat.le_self_pow (by decide) _))

lemma High.logZ {R : ℕ} (h : High R) : 0 < Real.log (roughCut R) :=
  Real.log_pos (by exact_mod_cast h.hZ : (1:ℝ) < roughCut R)

lemma High.z_le {R : ℕ} (h : High R) : raiseBy R ≤ R := by
  have hh : (raiseBy R:ℝ) ≤ R := by
    nlinarith [h.hl,h.h2,Nat.cast_nonneg (α:=ℝ) (raiseBy R)]
  exact_mod_cast hh

lemma High.log_ratio {R : ℕ} (h : High R) :
    Real.log (sizeR R) ≤ (4000000 * Real.log R) * Real.log (boost R) := by
  have hV := Real.log_pos (by exact_mod_cast level_ge R : (1:ℝ) < levelR R)
  rw [(log_sizes R).2,boost,Nat.cast_pow,Real.log_pow,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hV.le
  unfold exponentR; push_cast
  linarith [h.h3,show (4:ℝ) ≤ R by exact_mod_cast h.hr]

lemma High.p_gt {R p : ℕ} (h : High R) (he : scale p = R) : boost R < p := by
  have hr := h.hr
  have hx : 2 * boost R ≤ sizeR (R-1) := by
    refine (Nat.mul_le_mul_right _ (level_ge R)).trans ?_
    rw [boost,← pow_succ',level_prev (show 1 ≤ R by omega),← pow_mul,sizeR]
    exact Nat.pow_le_pow_right (by have := level_ge (R-1); omega) (by
      have := h.z_le; unfold exponentR; omega)
  have := scale_lt he (by omega)
  omega

lemma High.large_m {R p m q : ℕ} (h : High R) (he : scale p = R)
    (hp : 0 < p) (hm : 0 < m) (hpk : p < m*q) (hq : q ≤ roughCut R) :
    20 * Real.log R * Real.log (roughCut R) ≤ Real.log m := by
  have hr := h.hr
  have h1 := block_log (show 1 ≤ R by omega) (scale_lt he (by omega)).le
  have h2 : Real.log ((2*p:ℕ):ℝ) ≤ Real.log m + 2*Real.log (roughCut R) := by
    have hZ := h.hZ
    have hu : 2*p ≤ m*(roughCut R)^2 :=
      (Nat.mul_le_mul_left 2 (hpk.le.trans (Nat.mul_le_mul_left _ hq))).trans
        ((Nat.mul_le_mul_right _ hZ).trans (le_of_eq (by ring)))
    refine le_trans (Real.log_le_log (by positivity : 0 < ((2*p:ℕ):ℝ))
      (by exact_mod_cast hu : ((2*p:ℕ):ℝ) ≤ (m:ℝ)*(roughCut R:ℝ)^2)) ?_
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow]
    norm_num
  have h3 : Real.log (roughCut R) =
      (raiseBy R:ℝ) * Real.log ((levelR R ^ 1000:ℕ):ℝ) := by
    unfold roughCut boost; rw [← pow_mul,mul_comm,pow_mul,Nat.cast_pow,Real.log_pow]
  have h4 : 0 ≤ Real.log ((levelR R ^ 1000:ℕ):ℝ) := log_nat_nonneg _
  have h5 := mul_le_mul_of_nonneg_right h.h2 h4
  have h6 := mul_le_mul_of_nonneg_right h.hl h.logZ.le
  rw [h3] at h2 h6 ⊢
  linarith only [h1,h2,h5,h6,h4,h.logZ,h3,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) R) h4]

end OMA.A277312
namespace OMA.A277312
open OMA.TotientPrimePairs Finset Filter Real ArithmeticFunction

lemma rankin_prod {c : ℝ} (hc : 0 < c) {Z : ℕ} (hZ : 2 ≤ Z) {t : ℝ}
    (htZ : t * Real.log Z = c) :
    ∏ p ∈ Nat.primesLE Z, (1 + Real.exp (t*Real.log p) / p) ≤
      Real.exp (2*c*Real.exp c) * (Real.exp 4 * (1+Real.log Z)) := by
  have hl := Real.log_pos (by exact_mod_cast hZ : (1:ℝ) < Z)
  have ht0 : 0 < t := pos_of_mul_pos_left (by linarith : 0 < t * Real.log Z) hl.le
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


noncomputable def middle (R Y : ℕ) := (Icc 3 (Y / levelR R ^ 1000)).filter fun m : ℕ =>
  Squarefree m ∧ m.primeFactors ⊆ Nat.primesLE (roughCut R) ∧
    20 * Real.log R * Real.log (roughCut R) ≤ Real.log m

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
lemma middle_mass {R Y : ℕ} (h : High R) (hl : 1 ≤ Real.log (sizeR R)) :
    (∑ m ∈ middle R Y, (m:ℝ)⁻¹) ≤ Real.exp 5 / (R:ℝ)^10 * Real.log (sizeR R) := by
  let Z := roughCut R
  let t := (Real.log Z)⁻¹
  have hz : 0 < Real.log Z := h.logZ
  have ht : t*Real.log Z = 1 := inv_mul_cancel₀ hz.ne'
  have hr := h.hr
  have hm : ∀ m ∈ middle R Y, Squarefree m ∧ m.primeFactors ⊆ Nat.primesLE Z :=
    fun m hm => ⟨(mem_filter.mp hm).2.1,(mem_filter.mp hm).2.2.1⟩
  have hb := (subset_weight hm (fun p => Real.exp (t*Real.log p)/p)
    (fun _ => by positivity)).trans (rankin_prod zero_lt_one h.hZ ht)
  have hb' : (R:ℝ)^20 * (∑ m ∈ middle R Y, (m:ℝ)⁻¹) ≤
      Real.exp (2*1*Real.exp 1) * (Real.exp 4 * (1+Real.log Z)) := by
    refine le_trans ?_ hb
    rw [mul_sum]
    apply sum_le_sum
    intro m hmem
    have hs := (hm m hmem).1
    have he : ∑ p ∈ m.primeFactors, Real.log p = Real.log m := by
      rw [← Real.log_prod (s := m.primeFactors) (f := fun p => (p:ℝ)) (fun p hp =>
        (show (p:ℝ) ≠ 0 by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)),
        ← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hs]
    have hl' := mul_le_mul_of_nonneg_left (mem_filter.mp hmem).2.2.2
      (inv_pos.mpr hz).le
    change t * (20*Real.log R * Real.log Z) ≤ _ at hl'
    rw [← mul_assoc,mul_comm t _,mul_assoc,ht,mul_one] at hl'
    rw [shifted_prod hs (fun p => t * Real.log p),← mul_sum,he,← div_eq_mul_inv]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hx : Real.exp (20 * Real.log R) = (R:ℝ)^20 := by
      simpa using (Real.exp_nat_mul (Real.log R) 20).trans
        (congrArg (fun x : ℝ => x^20) (Real.exp_log (by positivity : 0 < (R:ℝ))))
    exact hx.symm.le.trans (Real.exp_le_exp.mpr hl')
  have hzX : Real.log Z ≤ Real.log (sizeR R) := by
    apply Real.log_le_log (by have : 2 ≤ Z := h.hZ; positivity)
    apply Nat.cast_le.mpr
    unfold Z roughCut boost sizeR
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by have := level_ge R; omega) (by
      have := h.z_le; unfold exponentR; omega)
  have h1 : Real.exp (2*1*Real.exp 1) ≤ (R:ℝ)^10 := by
    apply (Real.le_log_iff_exp_le (by positivity)).mp
    rw [Real.log_pow]; push_cast
    linarith [Real.exp_one_lt_d9,h.hl]
  have h2 : Real.exp 4 * (1+Real.log Z) ≤ Real.exp 5 * Real.log (sizeR R) := by
    rw [show (5:ℝ) = 4+1 by norm_num, Real.exp_add,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith [Real.exp_one_gt_d9]) (Real.exp_pos _).le
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (R:ℝ)^20)
  refine hb'.trans ((mul_le_mul h1 h2 (mul_nonneg (Real.exp_pos _).le (by linarith only [hz])) (by positivity)).trans ?_)
  exact le_of_eq (by field_simp)

lemma middle_light : Light fun R Y => anyCover Y (levelR R) (middle R Y) := by
  apply cover_light (A := middle) (fun _ _ => filter_subset _ _) saving_ten
  filter_upwards [high_top,log_size_top.eventually (eventually_ge_atTop 1)] with R h hl Y _
  exact middle_mass h hl

end OMA.A277312
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

open scoped Classical in
noncomputable def freeCo (S : Finset ℕ) (R Y : ℕ) : Finset ℕ :=
  (Icc 3 (Y / boost R ^ 1000)).filter fun m =>
    Squarefree m ∧ Disjoint m.primeFactors S ∧ ∃ k, Ordinary R Y k ∧ m ∣ k

lemma free_mass {R Y : ℕ} (S : Finset ℕ) (hy : Y ≤ sizeR R)
    (hx : 2 ≤ sizeR R) (hl : 1 ≤ Real.log (sizeR R)) :
    (∑ m ∈ freeCo S R Y, (m:ℝ)⁻¹) ≤
      Real.exp (5-primeMass (· ∈ S) R) * Real.log (sizeR R) := by
  classical
  let X := sizeR R
  let f := fun p : ℕ => if p ∈ S then (0:ℝ) else (p:ℝ)⁻¹
  have hf : ∀ p, 0 ≤ f p := by intro p; unfold f; split <;> positivity
  have hm : ∀ m ∈ freeCo S R Y, Squarefree m ∧ m.primeFactors ⊆ Nat.primesLE X := by
    intro m hm
    have hu := ((mem_Icc.mp (mem_filter.mp hm).1).2.trans (Nat.div_le_self ..)).trans hy
    exact ⟨(mem_filter.mp hm).2.1,fun p hp =>
      Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primeFactors hp).trans hu,Nat.prime_of_mem_primeFactors hp⟩⟩
  have h := (subset_weight hm f hf).trans (weight_prod hx f hf)
  have hs : (∑ p ∈ Nat.primesLE X, (f p - (p:ℝ)⁻¹)) = -primeMass (· ∈ S) R := by
    unfold primeMass
    rw [sum_filter,← sum_neg_distrib]
    apply sum_congr rfl
    intro p _
    by_cases hh : p ∈ S <;> simp [f,hh]
  rw [hs] at h
  refine le_trans ?_ (h.trans ?_)
  · apply sum_le_sum
    intro m hmem
    have hdis := (mem_filter.mp hmem).2.2.1
    have he : (∏ p ∈ m.primeFactors, f p) = ∏ p ∈ m.primeFactors, (p:ℝ)⁻¹ :=
      prod_congr rfl (fun _ hp => if_neg (disjoint_left.mp hdis hp))
    rw [he,prod_inv_distrib,← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree (hm m hmem).1]
  · rw [sub_eq_neg_add,Real.exp_add,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    rw [show (5:ℝ) = 4+1 by norm_num,Real.exp_add,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith [Real.exp_one_gt_d9]) (Real.exp_pos _).le

noncomputable def rejects (R Y : ℕ) : Finset ℕ :=
  ((crowded Y R ∪ overlap Y (threshold R) ∪ (badSimple R Y ∪ badSlope R Y) ∪
    smoothSet Y (levelR R ^ 1000)).image fun k => k - carmichael k) ∪
      anyCover Y (levelR R) (middle R Y)

lemma rejects_light : Light rejects :=
  ((((crowded_light.union overlap_light).union both_light).union smooth_light).image
    (fun k => k - carmichael k)).union middle_light

noncomputable def freeCover (S : Finset ℕ) (R Y : ℕ) :=
  sharpCover R Y (boost R) (freeCo S R Y)

end OMA.A277312
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

lemma ordinary_cover {R Y p k : ℕ} {S : Finset ℕ} (hr : High R) (hs : scale p = R)
    (hpr : p.Prime) (hpk : p < k) (hk : Ordinary R Y k)
    (he : k - carmichael k = p) (hn : ¬k.Prime) (hdis : Disjoint k.primeFactors S)
    (hq : ∃ q ∈ k.primeFactors, levelR R ^ 1000 < q) :
    p ∈ anyCover Y (levelR R) (middle R Y) ∪ freeCover S R Y := by
  classical
  let U := boost R
  have hu : 2 ≤ U := (level_ge R).trans hr.hV
  have hpU := hr.p_gt hs
  by_cases hq' : ∃ q ∈ k.primeFactors, U^1000 < q
  · refine mem_union_right _ ?_
    obtain ⟨m,hm,hms,q,hprq,heq,g,hg,hge,hrow⟩ :=
      row_mem_prime hu hpr hpU hpk hk.hy hk.hs he hn hq'
    have hd : m ∣ k := heq.symm ▸ dvd_mul_right ..
    have hsub := Nat.primeFactors_mono hd hk.hs.ne_zero
    have hgcap : g ≤ capG R := hge.symm ▸ hk.gcd_cap (dvd_of_eq heq.symm) hprq
    have hmc : m ∈ freeCo S R Y :=
      mem_filter.mpr ⟨hm,hms,hdis.mono_left hsub,k,hk,hd⟩
    exact mem_biUnion.mpr ⟨m,hmc,mem_biUnion.mpr ⟨g,mem_filter.mpr ⟨hg,hgcap⟩,hrow⟩⟩
  · refine mem_union_left _ ?_
    push Not at hq'
    apply anyCover_mem_prime (level_ge R) hpr (hr.hV.trans_lt hpU) hpk hk.hy hk.hs he hn hq
    intro m hm hms hd hmul q hprq heq
    have hdq : q ∣ k := heq.symm ▸ dvd_mul_left ..
    have hqcut := hq' q (Nat.mem_primeFactors.mpr ⟨hprq,hdq,hk.hs.ne_zero⟩)
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hm,(Nat.le_div_iff_mul_le
      (pow_pos (show 0 < levelR R by have := level_ge R; omega) 1000)).mpr hmul⟩,hms,?_,?_⟩
    · exact fun r h => Nat.mem_primesLE.mpr
        ⟨hq' r (Nat.primeFactors_mono hd hk.hs.ne_zero h),Nat.prime_of_mem_primeFactors h⟩
    · exact hr.large_m hs hpr.pos (by omega) (hpk.trans_eq heq) hqcut

lemma freeCover_mem {R Y p : ℕ} {S : Finset ℕ} (hr : High R) (hs : scale p = R)
    (hpr : p.Prime) (hp : 2*p ≤ Y) (hw : Avoids S p) :
    p ∈ rejects R Y ∪ freeCover S R Y := by
  obtain ⟨k,hk,he,hdis⟩ := hw
  have h2 := (level_ge R).trans_lt (hr.hV.trans_lt (hr.p_gt hs))
  obtain ⟨hpk,ho,hsq,hn⟩ := witness_shape hpr (by omega) hk he
  have hkl := two_lam_lt (by omega) ho hsq hn
  have hx : k ≤ Y := by omega
  by_contra h
  unfold rejects at h
  simp only [mem_union,not_or] at h
  have hb : k ∉ crowded Y R ∪ overlap Y (threshold R) ∪ (badSimple R Y ∪ badSlope R Y) ∪
      smoothSet Y (levelR R ^ 1000) := fun hm => h.1.1 (mem_image.mpr ⟨k,hm,he⟩)
  simp only [mem_union,not_or] at hb
  have hcard : k.primeFactors.card ≤ 40*R := le_of_not_gt fun ht =>
    hb.1.1.1 (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hx⟩,hsq,ht⟩)
  have hord : Ordinary R Y k :=
    ⟨by have := hr.hr; omega,hsq,ho,hx,hcard,hb.1.1.2,hb.1.2.1,hb.1.2.2⟩
  have hq : ∃ q ∈ k.primeFactors, levelR R^1000 < q := by
    by_contra! hq
    exact hb.2 (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hx⟩,hsq,
      fun q hq' => Nat.mem_primesLE.mpr ⟨hq q hq',Nat.prime_of_mem_primeFactors hq'⟩⟩)
  exact (mem_union.mp (ordinary_cover hr hs hpr hpk hord he hn hdis hq)).elim h.1.2 h.2

lemma freeCover_bound {R Y : ℕ} (hr : High R) (hl : 1 ≤ Real.log (sizeR R))
    (hY : sizeR (R-1) ≤ Y) (hy : Y ≤ sizeR R) (S : Finset ℕ) :
    ((freeCover S R Y).card:ℝ) ≤
      4 * Y * sharpW R ^ 3 *
        (Real.exp (5-primeMass (· ∈ S) R) * Real.log (sizeR R)) / (Real.log (boost R))^2 +
          (Y:ℝ)/(boost R:ℝ)^10 := by
  classical
  have hu := (level_ge R).trans hr.hV
  have hr' := hr.hr
  have hY2 : 2 ≤ Y := by have := block_lower (show 1 ≤ R by omega); have := level_ge R; omega
  have hτ : ∀ m ≤ Y, (divs Y m).card ≤ boost R^350 := fun m h =>
    (card_le_card (divs_mono hy)).trans ((divs_uniform hr.hr (h.trans hy)).trans
      (Nat.pow_le_pow_left hr.hV _))
  have ho (m : ℕ) (hm : m ∈ freeCo S R Y) := (mem_filter.mp hm).2.2.2
  refine (sharpCover_count hY2 hu hτ (filter_subset _ _) ho hy hr.hu).trans ?_
  have hw := sharpW_pos R
  exact add_le_add_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (free_mass S hy (hY2.trans hy) hl) (by positivity))
      (sq_nonneg _)) _

end OMA.A277312
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

noncomputable def coeff := (64:ℝ) * (2020*Real.exp 24)^3 * 4000000^2
noncomputable def barrier (R : ℕ) := Real.log R + 5 * Real.log (Real.log R)
def HeavySet (S : Finset ℕ) (R : ℕ) :=
  barrier R + Real.log coeff + 5 < primeMass (· ∈ S) R

lemma HeavySet.saves {S : Finset ℕ} {R : ℕ} (hs : HeavySet S R) (hr : High R) :
    coeff * R * Real.log R ^ 5 * Real.exp (5-primeMass (· ∈ S) R) ≤ 1 := by
  have hl := hr.hl
  have hc : 0 < coeff := by unfold coeff; positivity
  have hlog : 0 < Real.log R := by linarith
  have hR := hr.hr
  apply (Real.log_le_log_iff (by positivity) (by norm_num)).mp
  rw [Real.log_mul (by positivity) (by positivity),Real.log_exp,
    Real.log_mul (by positivity) (by positivity),Real.log_pow,
    Real.log_mul (by positivity) (by positivity),Real.log_one]
  norm_num only [Nat.cast_ofNat]
  unfold HeavySet barrier at hs
  linarith

lemma sharp_numerical {D K W L V x r t e : ℝ}
    (hD : 0 < D) (hK : 0 < K) (hw : 0 ≤ W) (hl : 0 ≤ L) (hv : 0 < V)
    (hx : 0 ≤ x) (hr : 0 ≤ r) (ht : 0 ≤ t) (he : 0 ≤ e)
    (h1 : W ≤ D*t) (h2 : L ≤ K*t*V)
    (h3 : (64*D^3*K^2)*r*t^5*e ≤ 1) :
    4*r*L*(4*x*W^3*(e*L)/V^2) ≤ x/4 := by
  calc
    _ ≤ 4*r*(K*t*V)*(4*x*(D*t)^3*(e*(K*t*V))/V^2) := by gcongr
    _ = x/4*((64*D^3*K^2)*r*t^5*e) := by field_simp; ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) h3

lemma sharp_count :
    ∀ᶠ R : ℕ in atTop, ∀ S : Finset ℕ, HeavySet S R → ∀ Y,
      sizeR (R-1) ≤ Y → Y ≤ sizeR R →
      4*(R:ℝ)*Real.log (sizeR R)*((rejects R Y ∪ freeCover S R Y).card:ℝ) ≤ Y := by
  filter_upwards [high_top,rejects_light 16 (by norm_num),
    level_error (C := 16) (by norm_num),log_size_top.eventually (eventually_ge_atTop 1)]
    with R hr hrej he hl S hs Y hY hy
  have hR := hr.hr
  have hR' : (1:ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R by omega)
  have hlog : 0 ≤ Real.log (sizeR R) := by linarith
  have hv : (1:ℝ) < boost R := by exact_mod_cast ((level_ge R).trans hr.hV)
  have hV := Real.log_pos hv
  have hm := sharp_numerical (by positivity : 0 < 2020*Real.exp 24)
    (by norm_num : (0:ℝ) < 4000000) (sharpW_pos R).le hlog hV
    (Nat.cast_nonneg Y) (Nat.cast_nonneg R) (log_nat_nonneg R) (Real.exp_pos _).le
    (sharpW_upper (by omega) hr.hl) hr.log_ratio (hs.saves hr)
  have herr : 4*(R:ℝ)*Real.log (sizeR R)*((Y:ℝ)/(boost R:ℝ)^10) ≤ Y/4 := by
    have hrv : (R:ℝ) ≤ boost R := by
      have h0 := Nat.lt_two_pow_self (n := 4*(R+1))
      have h1 := Nat.lt_two_pow_self (n := 2^(4*(R+1)))
      exact_mod_cast (show R ≤ levelR R by unfold levelR; omega).trans hr.hV
    have hh : (R:ℝ)*(16*Real.log (sizeR R)) ≤ (boost R:ℝ)^10 := by
      refine le_trans ?_ (pow_le_pow_right₀ hv.le (by decide : 3 ≤ 10))
      rw [pow_succ']
      exact mul_le_mul hrv (he.trans (pow_le_pow_left₀ (by positivity)
        (Nat.cast_le.mpr hr.hV) _)) (by positivity) (by positivity)
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) Y)]
  have hmain := freeCover_bound hr hl hY hy S
  have hs' : 16*(R:ℝ)*Real.log (sizeR R)*((rejects R Y).card:ℝ) ≤ Y := by
    refine le_trans ?_ (hrej Y hY hy)
    have hh : (R:ℝ) ≤ (R:ℝ)^2 := by nlinarith
    gcongr
  have hu := Nat.cast_le (α:=ℝ) |>.mpr (card_union_le (rejects R Y) (freeCover S R Y))
  rw [Nat.cast_add] at hu
  have h0 : 0 ≤ 4*(R:ℝ)*Real.log (sizeR R) := by positivity
  linarith only [hm,herr,hs',mul_le_mul_of_nonneg_left hu h0,
    mul_le_mul_of_nonneg_left hmain h0,Nat.cast_nonneg (α:=ℝ) Y]

end OMA.A277312
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma sharp_block {M : ℕ}
    (hb : ∀ p > M, Nat.Prime p → ∃ k < p^2, k - carmichael k = p) :
    ∀ᶠ R : ℕ in atTop, ∀ S : Finset ℕ, Independent S → HeavySet S R →
      mass (S.filter (fun p => scale p = R)) ≤ 1/(R:ℝ) := by
  filter_upwards [sharp_count,high_top,level_tendsto.eventually (eventually_ge_atTop M),
    log_size_top.eventually (eventually_ge_atTop 1)] with R hc hr hM hl S hi hh
  have hlog : 0 < Real.log (sizeR R) := by linarith
  have hR := hr.hr
  let s := S.filter fun p => scale p = R
  have h1 (p : ℕ) (hp : p ∈ s) : 0 < p ∧ p ≤ sizeR R ∧
      4*(R:ℝ)*Real.log (sizeR R)*((s.filter (· ≤ p)).card:ℝ) ≤ 2*p := by
    obtain ⟨hm,he⟩ := mem_filter.mp hp
    have hpr := (hi p hm).1
    have h2 := scale_le p
    rw [he] at h2
    refine ⟨hpr.pos,by omega,?_⟩
    have hcnt := hc S hh (2*p) (scale_lt he (by omega)).le h2
    rw [Nat.cast_mul,Nat.cast_ofNat] at hcnt
    refine le_trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (card_le_card ?_)) (by positivity)) hcnt
    intro q hq
    obtain ⟨hmem,hqp⟩ := mem_filter.mp hq
    obtain ⟨hmq,heq⟩ := mem_filter.mp hmem
    obtain ⟨hprq,hav⟩ := hi q hmq
    have hvq := scale_prime heq (by omega)
    exact freeCover_mem hr heq hprq (by omega) (hav (hb q (by omega) hprq))
  have hbound := rank_mass (by positivity) h1
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 4*Real.log (sizeR R))
  unfold s at hbound
  linarith only [hbound,hl]

lemma barrier_step {T : ℕ} (h : 2 ≤ T) : barrier T + 1/((T+1:ℕ):ℝ) ≤ barrier (T+1) := by
  have hpos : (1:ℝ) < T := by exact_mod_cast h
  have hl := Real.log_pos hpos
  have h1 := Real.log_le_log hl (log_nat_step T)
  have h2 := Real.log_le_sub_one_of_pos (show 0 < (T:ℝ)/((T+1:ℕ):ℝ) by positivity)
  rw [Real.log_div (by positivity) (by positivity)] at h2
  have h3 : (T:ℝ)/((T+1:ℕ):ℝ) - 1 = -(1/((T+1:ℕ):ℝ)) := by
    push_cast; field_simp; ring
  rw [h3] at h2
  unfold barrier
  linarith

theorem sharp_independent_bound
    (hf : {n : ℕ | 1 ≤ n ∧ a n = prime n ^ 2}.Finite) :
    ∃ C : ℝ, ∀ T : ℕ, 3 ≤ T → ∀ S : Finset ℕ, Independent S → (∀ p ∈ S, scale p ≤ T) →
      mass S ≤ barrier T + C := by
  obtain ⟨_,hb⟩ := witness_if_finite hf
  obtain ⟨R₀,hR⟩ := eventually_atTop.mp (sharp_block hb)
  let C := max (mass (Nat.primesLE (sizeR (R₀+3)))) (Real.log coeff + 5)
  refine ⟨C,?_⟩
  have hsmall (T : ℕ) (ht : 3 ≤ T) (S : Finset ℕ) (hi : Independent S)
      (h : ∀ p ∈ S, scale p ≤ T) (hle : T ≤ R₀+3) : mass S ≤ barrier T + C := by
    have hl : 1 ≤ Real.log T := by
      apply (Real.le_log_iff_exp_le (by positivity)).mpr
      linarith [Real.exp_one_lt_d9,show (3:ℝ) ≤ T by exact_mod_cast ht]
    have h0 : 0 ≤ barrier T := by unfold barrier; linarith [Real.log_nonneg hl]
    exact (mass_mono (hi.bounded (fun _ hp => (h _ hp).trans hle))).trans
      ((le_max_left ..).trans (le_add_of_nonneg_left h0))
  intro T ht
  induction T, ht using Nat.le_induction with
  | base => exact fun S hi h => hsmall _ (by decide) S hi h (by omega)
  | succ t ht ih =>
    intro S hi h
    by_cases hle : t+1 ≤ R₀+3
    · exact hsmall _ (by omega) S hi h hle
    by_cases hr : HeavySet S (t+1)
    · have h1 := hR (t+1) (by omega) S hi hr
      have h2 := ih _ (hi.subset (filter_subset (fun p => ¬ scale p = t+1) S)) (by
        intro p hp
        obtain ⟨hm,hn⟩ := mem_filter.mp hp
        have := h p hm
        omega)
      have h3 := sum_filter_add_sum_filter_not S (fun p => scale p = t+1) (fun p => 1 / (p:ℝ))
      have h4 := barrier_step (show 2 ≤ t by omega)
      unfold mass at *
      linarith only [h1,h2,h3,h4]
    · have hm := (mass_le_primeMass (P := (· ∈ S)) (hi.bounded h) (fun _ h => h)).trans
        (le_of_not_gt hr)
      have hC : Real.log coeff + 5 ≤ C := le_max_right ..
      linarith

theorem main_of_sharp
    (h : ∀ C : ℝ, ∃ T : ℕ, 3 ≤ T ∧ ∃ S : Finset ℕ, Independent S ∧
      (∀ p ∈ S, scale p ≤ T) ∧ barrier T + C < mass S) :
    {n : ℕ | 1 ≤ n ∧ a n = prime n ^ 2}.Infinite := by
  by_contra hf
  rw [Set.not_infinite] at hf
  obtain ⟨C,hC⟩ := sharp_independent_bound hf
  obtain ⟨T,ht,S,hi,hp,hm⟩ := h C
  exact hm.not_ge (hC T ht S hi hp)

end OMA.A277312
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

def lev (R i : ℕ) := levelR R ^ (R/i)
def capAt (R i : ℕ) := if i = 1 then sizeR R else lev R (i-1) ^ 1000

lemma lev_bounds {R i : ℕ} (hi : i ∈ Icc 1 R) :
    levelR R ≤ lev R i ∧ lev R i ≤ levelR R ^ R := by
  obtain ⟨hi,hir⟩ := mem_Icc.mp hi
  have h : 1 ≤ R/i := (Nat.le_div_iff_mul_le hi).mpr (by simpa)
  exact ⟨Nat.le_self_pow (by omega) _,
    Nat.pow_le_pow_right (by have := level_ge R; omega) (Nat.div_le_self ..)⟩

lemma lev_lt {R i p : ℕ} (hi : i ∈ Icc 1 R) (hs : scale p = R) : lev R i < p := by
  obtain ⟨hi',hir⟩ := mem_Icc.mp hi
  have hr : 1 ≤ R := hi'.trans hir
  have hx : 2 * lev R i ≤ sizeR (R-1) := by
    refine (Nat.mul_le_mul (level_ge R) (lev_bounds hi).2).trans ?_
    rw [← pow_succ',level_prev hr,← pow_mul,sizeR]
    exact Nat.pow_le_pow_right (by have := level_ge (R-1); omega) (by unfold exponentR; omega)
  have := scale_lt hs hr
  omega

lemma log_lev {R i : ℕ} (hi : i ∈ Icc 1 R) :
    Real.log (sizeR R) ≤ (4000*i:ℝ) * Real.log (lev R i) := by
  have hV := Real.log_pos (by exact_mod_cast level_ge R : (1:ℝ) < levelR R)
  obtain ⟨hi,hir⟩ := mem_Icc.mp hi
  have h : 1 ≤ R/i := (Nat.le_div_iff_mul_le hi).mpr (by simpa)
  have hn : exponentR R ≤ 4000*i*(R/i) := by
    have h0 := Nat.mod_lt R hi
    have h1 := Nat.mod_add_div R i
    unfold exponentR
    nlinarith [Nat.le_mul_of_pos_right i h]
  rw [(log_sizes R).2,lev,Nat.cast_pow,Real.log_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hV.le

lemma capAt_ge {R i : ℕ} (hi : i ∈ Icc 1 R) : 2 ≤ capAt R i := by
  unfold capAt
  split
  · exact (level_ge R).trans (Nat.le_self_pow (by unfold exponentR; omega) _)
  · obtain ⟨hi,hir⟩ := mem_Icc.mp hi
    exact (level_ge R).trans ((lev_bounds (mem_Icc.mpr (show 1 ≤ i-1 ∧ i-1 ≤ R by omega))).1.trans
      (Nat.le_self_pow (by decide) _))

lemma log_capAt {R i : ℕ} (hi : i ∈ Icc 1 R) (hi1 : i ≠ 1) :
    ((i:ℝ)-1) * Real.log (capAt R i) ≤
      (R:ℝ)*Real.log ((levelR R ^ 1000:ℕ):ℝ) := by
  obtain ⟨hi,hir⟩ := mem_Icc.mp hi
  rw [capAt,if_neg hi1,lev,← pow_mul,mul_comm (R/(i-1)),pow_mul,Nat.cast_pow,Real.log_pow,
    ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (log_nat_nonneg _)
  rw [← Nat.cast_one (R := ℝ),← Nat.cast_sub hi]
  exact_mod_cast Nat.mul_div_le R (i-1)

lemma coSize {R p m q i : ℕ} (hi : i ∈ Icc 1 R) (hs : scale p = R) (hp : 0 < p)
    (hm : 0 < m) (hpk : p < m*q) (hq : q ≤ capAt R i) :
    4*(i:ℝ)-260 ≤ (128 / Real.log (capAt R i)) * Real.log m := by
  have hZ := capAt_ge hi
  have hl := Real.log_pos (by exact_mod_cast hZ : (1:ℝ) < capAt R i)
  rw [div_mul_eq_mul_div,le_div_iff₀ hl]
  by_cases hi1 : i = 1
  · subst i
    push_cast
    linarith [log_nat_nonneg m]
  have h1 := log_capAt hi hi1
  obtain ⟨hi,hR⟩ := mem_Icc.mp hi
  have h2 := block_log (hi.trans hR) (scale_lt hs (hi.trans hR)).le
  have hu : 2*p ≤ m*(capAt R i)^2 :=
    (Nat.mul_le_mul_left 2 (hpk.le.trans (Nat.mul_le_mul_left _ hq))).trans
      ((Nat.mul_le_mul_right _ hZ).trans (le_of_eq (by ring)))
  have hh := Real.log_le_log (by positivity : 0 < ((2*p:ℕ):ℝ))
    (by exact_mod_cast hu : ((2*p:ℕ):ℝ) ≤ (m:ℝ)*(capAt R i:ℝ)^2)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow] at hh
  norm_num only [Nat.cast_ofNat] at hh
  linarith only [h1,h2,hh,hl,log_nat_nonneg m]

lemma choose_lev {R k : ℕ} (hr : 1 ≤ R) (hk : k ≤ sizeR R)
    (hq : ∃ q ∈ k.primeFactors, levelR R ^ 1000 < q) :
    ∃ i ∈ Icc 1 R, (∃ q ∈ k.primeFactors, lev R i ^ 1000 < q) ∧
      k.primeFactors ⊆ Nat.primesLE (capAt R i) := by
  let s := (Icc 1 R).filter fun i => ∃ q ∈ k.primeFactors, lev R i ^ 1000 < q
  have hne : s.Nonempty := ⟨R,mem_filter.mpr ⟨mem_Icc.mpr ⟨hr,le_rfl⟩,by
    simpa only [lev,Nat.div_self hr,pow_one] using hq⟩⟩
  let i := s.min' hne
  obtain ⟨hi,h⟩ := mem_filter.mp (min'_mem s hne)
  refine ⟨i,hi,h,?_⟩
  intro r hmem
  refine Nat.mem_primesLE.mpr ⟨?_,Nat.prime_of_mem_primeFactors hmem⟩
  unfold capAt
  split
  · exact (Nat.le_of_mem_primeFactors hmem).trans hk
  · have hii : 1 ≤ i ∧ i ≤ R := mem_Icc.mp hi
    by_contra! he
    have : i ≤ i-1 := min'_le s _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,r,hmem,he⟩)
    omega

end OMA.A277312
namespace OMA.A277312
open OMA.TotientPrimePairs Finset Filter Real ArithmeticFunction

lemma rankin_drift {c : ℝ} (hc : 0 < c) {Z : ℕ} (hZ : 2 ≤ Z) {t : ℝ}
    (htZ : t * Real.log Z = c) :
    ∑ p ∈ Nat.primesLE Z, (Real.exp (t*Real.log p)/p - (p:ℝ)⁻¹) ≤ 2*c*Real.exp c := by
  have hl := Real.log_pos (by exact_mod_cast hZ : (1:ℝ) < Z)
  have ht0 : 0 < t := pos_of_mul_pos_left (by linarith : 0 < t * Real.log Z) hl.le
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



noncomputable def sloped (S : Finset ℕ) (Z : ℕ) (t : ℝ) (q : ℕ) :=
  if q ∉ S ∧ q ≤ Z then Real.exp (t*Real.log q) / q else 0

lemma sloped_bound {R Z : ℕ} (S : Finset ℕ) (hZ : 2 ≤ Z) {t : ℝ}
    (ht : t * Real.log Z = 128) :
    ∑ p ∈ Nat.primesLE (sizeR R), (sloped S Z t p - (p:ℝ)⁻¹) ≤
      256 * Real.exp 128 - primeMass (· ∈ S) R := by
  classical
  let s := Nat.primesLE (sizeR R)
  let g := fun p : ℕ => Real.exp (t*Real.log p) / p - (p:ℝ)⁻¹
  have ht' : 0 < t := pos_of_mul_pos_left (by linarith : 0 < t*Real.log Z) (log_nat_nonneg Z)
  have hg (p : ℕ) : 0 ≤ g p := by
    unfold g
    rw [sub_nonneg,← one_div]
    exact div_le_div_of_nonneg_right (Real.one_le_exp_iff.mpr
      (mul_nonneg ht'.le (log_nat_nonneg p))) (by positivity)
  have h1 : ∑ p ∈ s.filter (· ≤ Z), g p ≤ 256 * Real.exp 128 := by
    have hsub : s.filter (· ≤ Z) ⊆ Nat.primesLE Z := by
      intro p hp
      exact Nat.mem_primesLE.mpr ⟨(mem_filter.mp hp).2,(Nat.mem_primesLE.mp (mem_filter.mp hp).1).2⟩
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hg p)).trans ?_
    rw [show (256:ℝ) = 2 * 128 by norm_num]
    exact rankin_drift (by norm_num) hZ ht
  refine le_trans ?_ (sub_le_sub_right h1 (primeMass (· ∈ S) R))
  unfold primeMass
  rw [sum_filter,sum_filter,← sum_sub_distrib]
  apply sum_le_sum
  intro p hp
  unfold sloped
  have hgp := hg p
  unfold g at hgp
  by_cases hh : p ∈ S <;> by_cases hz : p ≤ Z <;> simp [hh,hz,one_div,g] <;>
    linarith [show (0:ℝ) ≤ (p:ℝ)⁻¹ by positivity]

noncomputable def factorSave (R i : ℕ) (S : Finset ℕ) :=
  Real.exp (265 + 256*Real.exp 128 - primeMass (· ∈ S) R) * Real.exp (-(4*(i:ℝ)))

lemma rank_mass_co {R i Z : ℕ} {S A : Finset ℕ} (hZ : 2 ≤ Z)
    (hx : 2 ≤ sizeR R) (hl : 1 ≤ Real.log (sizeR R))
    (ha : ∀ m ∈ A, Squarefree m ∧ m ≤ sizeR R ∧ Disjoint m.primeFactors S ∧
      m.primeFactors ⊆ Nat.primesLE Z ∧
      4*(i:ℝ)-260 ≤ (128/Real.log Z) * Real.log m) :
    (∑ m ∈ A, (m:ℝ)⁻¹) ≤ factorSave R i S * Real.log (sizeR R) := by
  let t := 128/Real.log Z
  have ht : t*Real.log Z = 128 := div_mul_cancel₀ _ (Real.log_pos
    (by exact_mod_cast hZ : (1:ℝ) < Z)).ne'
  have h1 : ∀ m ∈ A, Squarefree m ∧ m.primeFactors ⊆ Nat.primesLE (sizeR R) :=
    fun m h => ⟨(ha m h).1,fun q hq => Nat.mem_primesLE.mpr
      ⟨(Nat.le_of_mem_primeFactors hq).trans (ha m h).2.1,Nat.prime_of_mem_primeFactors hq⟩⟩
  have hf (p : ℕ) : 0 ≤ sloped S Z t p := by unfold sloped; split <;> positivity
  have hb := (subset_weight h1 (sloped S Z t) hf).trans (weight_prod hx _ hf)
  have h2 : Real.exp 4 * (1+Real.log (sizeR R)) ≤ Real.exp 5 * Real.log (sizeR R) := by
    rw [show (5:ℝ) = 4+1 by norm_num,Real.exp_add,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith [Real.exp_one_gt_d9]) (Real.exp_pos _).le
  have h3 := hb.trans (mul_le_mul
    (Real.exp_le_exp.mpr (sloped_bound S hZ ht)) h2 (by positivity) (Real.exp_pos _).le)
  apply le_of_mul_le_mul_left _ (Real.exp_pos (4*(i:ℝ)-260))
  refine le_trans ?_ (h3.trans ?_)
  · rw [mul_sum]
    apply sum_le_sum
    intro m hm
    obtain ⟨hs,_,hd,hz,hu⟩ := ha m hm
    have he : (∏ p ∈ m.primeFactors, sloped S Z t p) =
        ∏ p ∈ m.primeFactors, Real.exp (t*Real.log p)/p := by
      apply prod_congr rfl
      exact fun p hp => if_pos ⟨disjoint_left.mp hd hp,(Nat.mem_primesLE.mp (hz hp)).1⟩
    have he' : ∑ p ∈ m.primeFactors, Real.log p = Real.log m := by
      rw [← Real.log_prod (s := m.primeFactors) (f := fun p => (p:ℝ)) (fun p hp =>
        (show (p:ℝ) ≠ 0 by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)),
        ← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hs]
    rw [he,shifted_prod hs (fun p => t*Real.log p),← mul_sum,he',← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hu) (by positivity)
  · unfold factorSave
    simp only [← mul_assoc,← Real.exp_add]
    exact le_of_eq (by congr 2; ring)

end OMA.A277312
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

open scoped Classical in
noncomputable def multiCo (S : Finset ℕ) (R Y i : ℕ) :=
  (Icc 3 (Y / lev R i ^ 1000)).filter fun m : ℕ =>
    Squarefree m ∧ Disjoint m.primeFactors S ∧
    m.primeFactors ⊆ Nat.primesLE (capAt R i) ∧
    4*(i:ℝ)-260 ≤ (128/Real.log (capAt R i)) * Real.log m ∧
    ∃ k, Ordinary R Y k ∧ m ∣ k

noncomputable def multiCell (S : Finset ℕ) (R Y i : ℕ) :=
  sharpCover R Y (lev R i) (multiCo S R Y i)
noncomputable def multiCover (S : Finset ℕ) (R Y : ℕ) :=
  (Icc 1 R).biUnion (multiCell S R Y)

lemma multi_mem {R Y p : ℕ} {S : Finset ℕ} (hr : High R) (hs : scale p = R)
    (hpr : p.Prime) (hp : 2*p ≤ Y) (hy : Y ≤ sizeR R) (hw : Avoids S p) :
    p ∈ rejects R Y ∪ multiCover S R Y := by
  classical
  obtain ⟨k,hk,he,hdis⟩ := hw
  have h2 := (level_ge R).trans_lt (hr.hV.trans_lt (hr.p_gt hs))
  obtain ⟨hpk,ho,hsq,hn⟩ := witness_shape hpr (by omega) hk he
  have hkl := two_lam_lt (by omega) ho hsq hn
  have hx : k ≤ Y := by omega
  by_contra h
  unfold rejects at h
  simp only [mem_union,not_or] at h
  have hb : k ∉ crowded Y R ∪ overlap Y (threshold R) ∪ (badSimple R Y ∪ badSlope R Y) ∪
      smoothSet Y (levelR R ^ 1000) := fun hm => h.1.1 (mem_image.mpr ⟨k,hm,he⟩)
  simp only [mem_union,not_or] at hb
  have hcard : k.primeFactors.card ≤ 40*R := le_of_not_gt fun ht =>
    hb.1.1.1 (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hx⟩,hsq,ht⟩)
  have hord : Ordinary R Y k :=
    ⟨by have := hr.hr; omega,hsq,ho,hx,hcard,hb.1.1.2,hb.1.2.1,hb.1.2.2⟩
  have hq : ∃ q ∈ k.primeFactors, levelR R^1000 < q := by
    by_contra! hq
    exact hb.2 (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hx⟩,hsq,
      fun q hq' => Nat.mem_primesLE.mpr ⟨hq q hq',Nat.prime_of_mem_primeFactors hq'⟩⟩)
  obtain ⟨i,hi,hq',hz⟩ := choose_lev hord.hr (hx.trans hy) hq
  have hu := (level_ge R).trans (lev_bounds hi).1
  obtain ⟨m,hm,hms,q,hprq,heq,g,hg,hge,hrow⟩ :=
    row_mem_prime hu hpr (lev_lt hi hs) hpk hx hsq he hn hq'
  have hd : m ∣ k := heq.symm ▸ dvd_mul_right ..
  have hdq : q ∣ k := heq.symm ▸ dvd_mul_left ..
  have hsub := Nat.primeFactors_mono hd hsq.ne_zero
  have hgcap : g ≤ capG R := hge.symm ▸ hord.gcd_cap (dvd_of_eq heq.symm) hprq
  have hqc := (Nat.mem_primesLE.mp (hz (Nat.mem_primeFactors.mpr
    ⟨hprq,hdq,hsq.ne_zero⟩))).1
  have hmc : m ∈ multiCo S R Y i :=
    mem_filter.mpr ⟨hm,hms,hdis.mono_left hsub,hsub.trans hz,
      coSize hi hs hpr.pos (Nat.pos_of_ne_zero hms.ne_zero) (hpk.trans_eq heq) hqc,
      k,hord,hd⟩
  exact h.2 (mem_biUnion.mpr ⟨i,hi,mem_biUnion.mpr
    ⟨m,hmc,mem_biUnion.mpr ⟨g,mem_filter.mpr ⟨hg,hgcap⟩,hrow⟩⟩⟩)

lemma multiCell_bound {R Y i : ℕ} (hr : High R) (hl : 1 ≤ Real.log (sizeR R))
    (hY : sizeR (R-1) ≤ Y) (hy : Y ≤ sizeR R) (S : Finset ℕ) (hi : i ∈ Icc 1 R) :
    ((multiCell S R Y i).card:ℝ) ≤
      4 * Y * sharpW R ^ 3 * (factorSave R i S * Real.log (sizeR R)) /
        (Real.log (lev R i))^2 + (Y:ℝ)/(levelR R:ℝ)^10 := by
  classical
  have hu := (level_ge R).trans (lev_bounds hi).1
  have hr' := hr.hr
  have hY2 : 2 ≤ Y := by have := block_lower (show 1 ≤ R by omega); have := level_ge R; omega
  have hτ : ∀ m ≤ Y, (divs Y m).card ≤ lev R i ^ 350 := fun m h =>
    (card_le_card (divs_mono hy)).trans ((divs_uniform hr.hr (h.trans hy)).trans
      (Nat.pow_le_pow_left (lev_bounds hi).1 _))
  have ho (m : ℕ) (hm : m ∈ multiCo S R Y i) := (mem_filter.mp hm).2.2.2.2.2
  refine (sharpCover_count hY2 hu hτ (filter_subset _ _) ho hy hr.hu).trans ?_
  have hw := sharpW_pos R
  apply _root_.add_le_add
  · apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply rank_mass_co (capAt_ge hi) (hY2.trans hy) hl
    intro m hm
    obtain ⟨h,hs,hd,hz,he,_⟩ := mem_filter.mp hm
    exact ⟨hs,((mem_Icc.mp h).2.trans (Nat.div_le_self ..)).trans hy,hd,hz,he⟩
  · have := level_ge R
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (lev_bounds hi).1) _)

end OMA.A277312
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

noncomputable def front (R : ℕ) := Real.log R + 3 * Real.log (Real.log R)
noncomputable def cost := (64:ℝ) * (2020*Real.exp 24)^3 * 4000^2
noncomputable def expCost := 265 + 256*Real.exp 128
def Costly (S : Finset ℕ) (R : ℕ) :=
  front R + Real.log cost + expCost < primeMass (· ∈ S) R

lemma Costly.saves {S : Finset ℕ} {R : ℕ} (hs : Costly S R) (hr : High R) :
    cost * R * Real.log R ^ 3 * Real.exp (expCost-primeMass (· ∈ S) R) ≤ 1 := by
  have hl := hr.hl
  have hc : 0 < cost := by unfold cost; positivity
  have hlog : 0 < Real.log R := by linarith
  have hR := hr.hr
  apply (Real.log_le_log_iff (by positivity) (by norm_num)).mp
  rw [Real.log_mul (by positivity) (by positivity),Real.log_exp,
    Real.log_mul (by positivity) (by positivity),Real.log_pow,
    Real.log_mul (by positivity) (by positivity),Real.log_one]
  norm_num only [Nat.cast_ofNat]
  unfold Costly front at hs
  linarith

lemma exp_four (i : ℕ) : (i:ℝ)^2 * Real.exp (-(4*(i:ℝ))) ≤ (1/2:ℝ)^i := by
  have h1 : (i:ℝ) ≤ 2^i := by exact_mod_cast (Nat.lt_two_pow_self (n := i)).le
  have h2 : Real.exp 4 ≥ 8 := by
    apply (Real.log_le_iff_le_exp (by norm_num : (0:ℝ) < 8)).mp
    rw [show (8:ℝ) = 2^3 by norm_num,Real.log_pow]; push_cast
    linarith [Real.log_two_lt_d9]
  rw [Real.exp_neg,mul_comm 4,Real.exp_nat_mul,← div_eq_mul_inv]
  calc
    _ ≤ ((2:ℝ)^i)^2/8^i := by gcongr
    _ = _ := by rw [← pow_mul,mul_comm i,pow_mul,← div_pow]; norm_num

lemma half_series (R : ℕ) : (∑ i ∈ Icc 1 R, (1/2:ℝ)^i) ≤ 2 := by
  have hh := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  refine (hh.summable.sum_le_tsum (Icc 1 R) (fun _ _ => by positivity)).trans ?_
  rw [hh.tsum_eq]; norm_num

lemma multi_numeric {D K W L V x r t e i a : ℝ} (hD : 0 < D) (hK : 0 < K)
    (hw : 0 ≤ W) (hl : 0 ≤ L) (hv : 0 < V) (hx : 0 ≤ x) (hr : 0 ≤ r)
    (ht : 0 ≤ t) (he : 0 ≤ e) (hi : 0 ≤ i) (ha : 0 ≤ a)
    (h1 : W ≤ D*t) (h2 : L ≤ K*i*V)
    (h3 : (64*D^3*K^2)*r*t^3*e ≤ 1) :
    4*r*L*(4*x*W^3*(e*a*L)/V^2) ≤ x/4*(i^2*a) := by
  calc
    _ ≤ 4*r*(K*i*V)*(4*x*(D*t)^3*(e*a*(K*i*V))/V^2) := by gcongr
    _ = x/4*(i^2*a)*((64*D^3*K^2)*r*t^3*e) := by field_simp; ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) h3

lemma multi_piece {R Y : ℕ} (hr : High R) (hl : 1 ≤ Real.log (sizeR R))
    {S : Finset ℕ} (hs : Costly S R) (hY : sizeR (R-1) ≤ Y) (hy : Y ≤ sizeR R) :
    4*(R:ℝ)*Real.log (sizeR R)*((multiCover S R Y).card:ℝ) ≤
      Y/2 + R*(4*(R:ℝ)*Real.log (sizeR R)*((Y:ℝ)/(levelR R:ℝ)^10)) := by
  have h0 : 0 ≤ Real.log (sizeR R) := by linarith
  let c := 4*(R:ℝ)*Real.log (sizeR R)
  have hc : 0 ≤ c := by unfold c; positivity
  have hpiece (i : ℕ) (hi : i ∈ Icc 1 R) :
      c*((multiCell S R Y i).card:ℝ) ≤ Y/4 * (1/2:ℝ)^i + c*((Y:ℝ)/(levelR R:ℝ)^10) := by
    refine (mul_le_mul_of_nonneg_left (multiCell_bound hr hl hY hy S hi) hc).trans ?_
    rw [mul_add]
    apply add_le_add_left
    have hv := Real.log_pos (by exact_mod_cast ((level_ge R).trans (lev_bounds hi).1) :
      (1:ℝ) < lev R i)
    have hm := multi_numeric (by positivity : 0 < 2020*Real.exp 24)
      (by norm_num : (0:ℝ) < 4000) (sharpW_pos R).le h0 hv (Nat.cast_nonneg Y)
      (Nat.cast_nonneg R) (log_nat_nonneg R) (Real.exp_pos _).le (Nat.cast_nonneg i)
      (Real.exp_pos (-(4*(i:ℝ)))).le (sharpW_upper (by have := hr.hr; omega) hr.hl)
      (log_lev hi) (hs.saves hr)
    exact hm.trans (mul_le_mul_of_nonneg_left (exp_four i) (by positivity))
  refine (mul_le_mul_of_nonneg_left (card_biUnion_real _ _) hc).trans ?_
  rw [mul_sum]
  refine (sum_le_sum hpiece).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  apply add_le_add_left
  linarith only [mul_le_mul_of_nonneg_left (half_series R) (Nat.cast_nonneg (α:=ℝ) Y)]

end OMA.A277312
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma multi_count {e : ℕ → ℕ → Finset ℕ} (hexc : Light e) :
    ∀ᶠ R : ℕ in atTop, ∀ S : Finset ℕ, Costly S R → ∀ Y,
      sizeR (R-1) ≤ Y → Y ≤ sizeR R →
      4*(R:ℝ)*Real.log (sizeR R)*(((rejects R Y ∪ e R Y) ∪ multiCover S R Y).card:ℝ) ≤ Y := by
  filter_upwards [high_top,(rejects_light.union hexc) 16 (by norm_num),
    level_error (C := 16) (by norm_num),log_size_top.eventually (eventually_ge_atTop 1)]
    with R hr hrej he hl S hs Y hY hy
  have hR := hr.hr
  have hR' : (1:ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R by omega)
  have hlog : 0 ≤ Real.log (sizeR R) := by linarith
  have hv : (1:ℝ) < levelR R := by exact_mod_cast level_ge R
  have hm := multi_piece hr hl hs hY hy
  have herr : (R:ℝ)*(4*(R:ℝ)*Real.log (sizeR R)*((Y:ℝ)/(levelR R:ℝ)^10)) ≤ Y/4 := by
    have hrv : (R:ℝ) ≤ levelR R := by
      have h0 := Nat.lt_two_pow_self (n := 4*(R+1))
      have h1 := Nat.lt_two_pow_self (n := 2^(4*(R+1)))
      exact_mod_cast (show R ≤ levelR R by unfold levelR; omega)
    have hh : (R:ℝ)^2*(16*Real.log (sizeR R)) ≤ (levelR R:ℝ)^10 := by
      refine le_trans ?_ (pow_le_pow_right₀ hv.le (by decide : 4 ≤ 10))
      rw [show 4 = 2+2 from rfl, pow_add]
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) hrv _) he (by positivity) (by positivity)
    rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) Y)]
  have hs' : 16*(R:ℝ)*Real.log (sizeR R)*(((rejects R Y ∪ e R Y)).card:ℝ) ≤ Y := by
    refine le_trans ?_ (hrej Y hY hy)
    have hh : (R:ℝ) ≤ (R:ℝ)^2 := by nlinarith
    gcongr
  have hu := Nat.cast_le (α:=ℝ) |>.mpr (card_union_le ((rejects R Y ∪ e R Y)) (multiCover S R Y))
  rw [Nat.cast_add] at hu
  have h0 : 0 ≤ 4*(R:ℝ)*Real.log (sizeR R) := by positivity
  linarith only [hm,herr,hs',mul_le_mul_of_nonneg_left hu h0]

lemma multi_block_prefix {M : ℕ} (A : Finset ℕ)
    (hb : ∀ p > M, Nat.Prime p → ∃ k < p^2, k - carmichael k = p) :
    ∀ᶠ R : ℕ in atTop, ∀ S : Finset ℕ, Independent S → Costly (S ∪ A) R →
      mass (S.filter (fun p => scale p = R)) ≤ 1/(R:ℝ) := by
  obtain ⟨e,he,he'⟩ := band_regular 0 (A.sup id) 0 2
  filter_upwards [multi_count he,he',high_top,level_tendsto.eventually (eventually_ge_atTop M),
    log_size_top.eventually (eventually_ge_atTop 1)] with R hc hg hr hM hl S hi hh
  have hlog : 0 < Real.log (sizeR R) := by linarith
  have hR := hr.hr
  let s := S.filter fun p => scale p = R
  have h1 (p : ℕ) (hp : p ∈ s) : 0 < p ∧ p ≤ sizeR R ∧
      4*(R:ℝ)*Real.log (sizeR R)*((s.filter (· ≤ p)).card:ℝ) ≤ 2*p := by
    obtain ⟨hm,he⟩ := mem_filter.mp hp
    have hpr := (hi p hm).1
    have h2 := scale_le p
    rw [he] at h2
    refine ⟨hpr.pos,by omega,?_⟩
    have hcnt := hc (S ∪ A) hh (2*p) (scale_lt he (by omega)).le h2
    rw [Nat.cast_mul,Nat.cast_ofNat] at hcnt
    refine le_trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (card_le_card ?_)) (by positivity)) hcnt
    intro q hq
    obtain ⟨hmem,hqp⟩ := mem_filter.mp hq
    obtain ⟨hmq,heq⟩ := mem_filter.mp hmem
    obtain ⟨hprq,hav⟩ := hi q hmq
    have hvq := scale_prime heq (by omega)
    by_cases hexc : q ∈ e R (2*p)
    · exact mem_union.mpr (.inl (mem_union.mpr (.inr hexc)))
    obtain ⟨k,hk,he,hdis⟩ := hav (hb q (by omega) hprq)
    have hgood := (hg q hprq heq _ (by omega) h2 hexc).2.2 k hk he
    have hw : Avoids (S ∪ A) q := by
      refine ⟨k,hk,he,disjoint_left.mpr ?_⟩
      intro r hrk hrA
      rcases mem_union.mp hrA with h | h
      · exact disjoint_left.mp hdis hrk h
      · exact (hgood.2.2.2.2.2 r (le_sup (f := id) h)
          (Nat.prime_of_mem_primeFactors hrk)).2 (Nat.dvd_of_mem_primeFactors hrk)
    rcases mem_union.mp (multi_mem hr heq hprq (by omega) h2 hw) with h | h
    · exact mem_union.mpr (.inl (mem_union.mpr (.inl h)))
    · exact mem_union.mpr (.inr h)
  have hbound := rank_mass (by positivity) h1
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 4*Real.log (sizeR R))
  unfold s at hbound
  linarith only [hbound,hl]

lemma multi_block {M : ℕ}
    (hb : ∀ p > M, Nat.Prime p → ∃ k < p^2, k - carmichael k = p) :
    ∀ᶠ R : ℕ in atTop, ∀ S : Finset ℕ, Independent S → Costly S R →
      mass (S.filter (fun p => scale p = R)) ≤ 1/(R:ℝ) := by
  simpa only [union_empty] using multi_block_prefix ∅ hb

lemma front_step {T : ℕ} (h : 2 ≤ T) : front T + 1/((T+1:ℕ):ℝ) ≤ front (T+1) := by
  have hpos : (1:ℝ) < T := by exact_mod_cast h
  have hl := Real.log_pos hpos
  have h1 := Real.log_le_log hl (log_nat_step T)
  have h2 := Real.log_le_sub_one_of_pos (show 0 < (T:ℝ)/((T+1:ℕ):ℝ) by positivity)
  rw [Real.log_div (by positivity) (by positivity)] at h2
  have h3 : (T:ℝ)/((T+1:ℕ):ℝ) - 1 = -(1/((T+1:ℕ):ℝ)) := by
    push_cast; field_simp; ring
  rw [h3] at h2
  unfold front
  linarith

theorem multi_independent_bound
    (hf : {n : ℕ | 1 ≤ n ∧ a n = prime n ^ 2}.Finite) :
    ∃ C : ℝ, ∀ T : ℕ, 3 ≤ T → ∀ S : Finset ℕ, Independent S → (∀ p ∈ S, scale p ≤ T) →
      mass S ≤ front T + C := by
  obtain ⟨_,hb⟩ := witness_if_finite hf
  obtain ⟨R₀,hR⟩ := eventually_atTop.mp (multi_block hb)
  let C := max (mass (Nat.primesLE (sizeR (R₀+3)))) (Real.log cost + expCost)
  refine ⟨C,?_⟩
  have hsmall (T : ℕ) (ht : 3 ≤ T) (S : Finset ℕ) (hi : Independent S)
      (h : ∀ p ∈ S, scale p ≤ T) (hle : T ≤ R₀+3) : mass S ≤ front T + C := by
    have hl : 1 ≤ Real.log T := by
      apply (Real.le_log_iff_exp_le (by positivity)).mpr
      linarith [Real.exp_one_lt_d9,show (3:ℝ) ≤ T by exact_mod_cast ht]
    have h0 : 0 ≤ front T := by unfold front; linarith [Real.log_nonneg hl]
    exact (mass_mono (hi.bounded (fun _ hp => (h _ hp).trans hle))).trans
      ((le_max_left ..).trans (le_add_of_nonneg_left h0))
  intro T ht
  induction T, ht using Nat.le_induction with
  | base => exact fun S hi h => hsmall _ (by decide) S hi h (by omega)
  | succ t ht ih =>
    intro S hi h
    by_cases hle : t+1 ≤ R₀+3
    · exact hsmall _ (by omega) S hi h hle
    by_cases hr : Costly S (t+1)
    · have h1 := hR (t+1) (by omega) S hi hr
      have h2 := ih _ (hi.subset (filter_subset (fun p => ¬ scale p = t+1) S)) (by
        intro p hp
        obtain ⟨hm,hn⟩ := mem_filter.mp hp
        have := h p hm
        omega)
      have h3 := sum_filter_add_sum_filter_not S (fun p => scale p = t+1) (fun p => 1 / (p:ℝ))
      have h4 := front_step (show 2 ≤ t by omega)
      unfold mass at *
      linarith only [h1,h2,h3,h4]
    · have hm := (mass_le_primeMass (P := (· ∈ S)) (hi.bounded h) (fun _ h => h)).trans
        (le_of_not_gt hr)
      have hC : Real.log cost + expCost ≤ C := le_max_right ..
      linarith

theorem main_of_front
    (h : ∀ C : ℝ, ∃ T : ℕ, 3 ≤ T ∧ ∃ S : Finset ℕ, Independent S ∧
      (∀ p ∈ S, scale p ≤ T) ∧ front T + C < mass S) :
    {n : ℕ | 1 ≤ n ∧ a n = prime n ^ 2}.Infinite := by
  by_contra hf
  rw [Set.not_infinite] at hf
  obtain ⟨C,hC⟩ := multi_independent_bound hf
  obtain ⟨T,ht,S,hi,hp,hm⟩ := h C
  exact hm.not_ge (hC T ht S hi hp)

end OMA.A277312
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

noncomputable def target (n : ℕ) := (n:ℝ)*Real.log 2 - Real.log (20*Real.log n)

def Limited (n : ℕ) (F : ℕ → Finset ℕ) :=
  Sep (palette n) F ∧ ∀ i ∈ palette n, mass (F i) ≤ target n

open scoped Classical in
noncomputable def colorCo (F : ℕ → Finset ℕ) (C : Finset ℕ) (R Y : ℕ) :=
  (Icc 3 (Y / boost R ^ 1000)).filter fun m : ℕ =>
    Squarefree m ∧ Hits C F m.primeFactors ∧ ∃ k, Ordinary R Y k ∧ m ∣ k

open scoped Classical in
noncomputable def splitCo (n : ℕ) (F : ℕ → Finset ℕ) (R Y : ℕ) :=
  (Icc 3 (Y / boost R ^ 1000)).filter fun m : ℕ =>
    Squarefree m ∧ (∃ i ∈ palette n, Hits ((palette n).erase i) F m.primeFactors) ∧
      ∃ k, Ordinary R Y k ∧ m ∣ k

noncomputable def splitCover (n : ℕ) (F : ℕ → Finset ℕ) (R Y : ℕ) :=
  sharpCover R Y (boost R) (splitCo n F R Y)

lemma half_decay {n : ℕ} (hn : 2 ≤ n) :
    Real.exp (-Real.exp (-target n))^(2^(n-1):ℕ) = 1 / (n:ℝ)^10 := by
  have h1 : Real.exp (-target n) = 20*Real.log n / (2:ℝ)^n := by
    have hl := Real.log_pos (by exact_mod_cast hn : (1:ℝ) < n)
    unfold target
    rw [neg_sub,Real.exp_sub,Real.exp_log (by positivity),Real.exp_nat_mul,
      Real.exp_log (by norm_num)]
  have h2 : (2:ℝ)^(n-1) * (20*Real.log n / 2^n) = 10*Real.log n := by
    rw [show (2:ℝ)^n = 2^(n-1)*2 by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ n)]]
    field_simp
    <;> ring
  rw [h1,← Real.exp_nat_mul,Nat.cast_pow,Nat.cast_ofNat,mul_neg,h2,Real.exp_neg,one_div]
  congr 1
  simpa using (Real.exp_nat_mul (Real.log n) 10).trans
    (congrArg (fun x : ℝ => x^10) (Real.exp_log (by positivity : 0 < (n:ℝ))))

lemma colorCo_mass {n R Y : ℕ} {F : ℕ → Finset ℕ} {C : Finset ℕ}
    (hn : 2 ≤ n) (hf : Limited n F) (hc : C ⊆ palette n) (hc' : C.card = 2^(n-1))
    (hx : 2 ≤ sizeR R) (hl : 1 ≤ Real.log (sizeR R)) (hy : Y ≤ sizeR R) :
    mass (colorCo F C R Y) ≤ 1/(n:ℝ)^10 * (Real.exp 5 * Real.log (sizeR R)) := by
  classical
  have hs : Sep C F := fun i hi j hj => hf.1 i (hc hi) j (hc hj)
  have hb := coupon_numbers (A := colorCo F C R Y) (X := sizeR R)
    hs (fun i hi => hf.2 i (hc hi)) (by
      intro m hm
      obtain ⟨hm,hs,ht,_⟩ := mem_filter.mp hm
      exact ⟨hs,((mem_Icc.mp hm).2.trans (Nat.div_le_self ..)).trans hy,ht⟩)
  rw [hc',half_decay hn] at hb
  unfold mass
  simp only [one_div] at *
  exact hb.trans (mul_le_mul_of_nonneg_left (subsetSum_size hx hl) (by positivity))

lemma splitCo_mass {n R Y : ℕ} {F : ℕ → Finset ℕ} (hn : 2 ≤ n) (hf : Limited n F)
    (hx : 2 ≤ sizeR R) (hl : 1 ≤ Real.log (sizeR R)) (hy : Y ≤ sizeR R) :
    (∑ m ∈ splitCo n F R Y, (m:ℝ)⁻¹) ≤
      (2*Real.exp 5/(n:ℝ)^10) * Real.log (sizeR R) := by
  classical
  have hcard : (palette n).card = 2^(n-1)+2^(n-1) := by
    rw [palette_card,← mul_two,← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ n)]
  obtain ⟨C,hc,hc'⟩ := exists_subset_card_eq
    (show 2^(n-1) ≤ (palette n).card by omega)
  let D := palette n \ C
  have hd : D ⊆ palette n := sdiff_subset
  have hd' : D.card = 2^(n-1) := by unfold D; rw [card_sdiff_of_subset hc]; omega
  have hsub : splitCo n F R Y ⊆ colorCo F C R Y ∪ colorCo F D R Y := by
    intro m hm
    obtain ⟨hm,hs,⟨i,hi,h⟩,ho⟩ := mem_filter.mp hm
    by_cases hh : i ∈ C
    · refine mem_union_right _ (mem_filter.mpr ⟨hm,hs,?_,ho⟩)
      intro j hj
      obtain ⟨hj,hn⟩ := Finset.mem_sdiff.mp hj
      exact h j (mem_erase.mpr ⟨by rintro rfl; contradiction,hj⟩)
    · refine mem_union_left _ (mem_filter.mpr ⟨hm,hs,?_,ho⟩)
      intro j hj
      exact h j (mem_erase.mpr ⟨by rintro rfl; contradiction,hc hj⟩)
  have h1 := colorCo_mass hn hf hc hc' hx hl hy
  have h2 := colorCo_mass hn hf hd hd' hx hl hy
  have h3 := (mass_mono hsub).trans ((mass_union_le ..).trans (add_le_add h1 h2))
  unfold mass at h3
  simp only [one_div] at h3
  exact h3.trans (le_of_eq (by ring))

end OMA.A277312
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

lemma ordinary_split {R Y p k : ℕ} {n : ℕ} {F : ℕ → Finset ℕ} (hF : Limited n F) (hr : High R) (hs : scale p = R)
    (hpr : p.Prime) (hpk : p < k) (hk : Ordinary R Y k)
    (he : k - carmichael k = p) (hn : ¬k.Prime) (hdis : Hits (palette n) F k.primeFactors)
    (hq : ∃ q ∈ k.primeFactors, levelR R ^ 1000 < q) :
    p ∈ anyCover Y (levelR R) (middle R Y) ∪ splitCover n F R Y := by
  classical
  let U := boost R
  have hu : 2 ≤ U := (level_ge R).trans hr.hV
  have hpU := hr.p_gt hs
  by_cases hq' : ∃ q ∈ k.primeFactors, U^1000 < q
  · refine mem_union_right _ ?_
    obtain ⟨m,hm,hms,q,hprq,heq,g,hg,hge,hrow⟩ :=
      row_mem_prime hu hpr hpU hpk hk.hy hk.hs he hn hq'
    have hd : m ∣ k := heq.symm ▸ dvd_mul_right ..
    have hsub := Nat.primeFactors_mono hd hk.hs.ne_zero
    have hgcap : g ≤ capG R := hge.symm ▸ hk.gcd_cap (dvd_of_eq heq.symm) hprq
    have hmc : m ∈ splitCo n F R Y :=
      mem_filter.mpr ⟨hm,hms,after_removal hF.1 (mem_Icc.mp hm).1 hprq
        (by rw [← heq]; exact hdis),k,hk,hd⟩
    exact mem_biUnion.mpr ⟨m,hmc,mem_biUnion.mpr ⟨g,mem_filter.mpr ⟨hg,hgcap⟩,hrow⟩⟩
  · refine mem_union_left _ ?_
    push Not at hq'
    apply anyCover_mem_prime (level_ge R) hpr (hr.hV.trans_lt hpU) hpk hk.hy hk.hs he hn hq
    intro m hm hms hd hmul q hprq heq
    have hdq : q ∣ k := heq.symm ▸ dvd_mul_left ..
    have hqcut := hq' q (Nat.mem_primeFactors.mpr ⟨hprq,hdq,hk.hs.ne_zero⟩)
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hm,(Nat.le_div_iff_mul_le
      (pow_pos (show 0 < levelR R by have := level_ge R; omega) 1000)).mpr hmul⟩,hms,?_,?_⟩
    · exact fun r h => Nat.mem_primesLE.mpr
        ⟨hq' r (Nat.primeFactors_mono hd hk.hs.ne_zero h),Nat.prime_of_mem_primeFactors h⟩
    · exact hr.large_m hs hpr.pos (by omega) (hpk.trans_eq heq) hqcut

lemma splitCover_mem {R Y p : ℕ} {n : ℕ} {F : ℕ → Finset ℕ} (hF : Limited n F) (hr : High R) (hs : scale p = R)
    (hpr : p.Prime) (hp : 2*p ≤ Y) (hw : Rainbow (palette n) F p) :
    p ∈ rejects R Y ∪ splitCover n F R Y := by
  obtain ⟨k,hk,he,hdis⟩ := hw
  have h2 := (level_ge R).trans_lt (hr.hV.trans_lt (hr.p_gt hs))
  obtain ⟨hpk,ho,hsq,hn⟩ := witness_shape hpr (by omega) hk he
  have hkl := two_lam_lt (by omega) ho hsq hn
  have hx : k ≤ Y := by omega
  by_contra h
  unfold rejects at h
  simp only [mem_union,not_or] at h
  have hb : k ∉ crowded Y R ∪ overlap Y (threshold R) ∪ (badSimple R Y ∪ badSlope R Y) ∪
      smoothSet Y (levelR R ^ 1000) := fun hm => h.1.1 (mem_image.mpr ⟨k,hm,he⟩)
  simp only [mem_union,not_or] at hb
  have hcard : k.primeFactors.card ≤ 40*R := le_of_not_gt fun ht =>
    hb.1.1.1 (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hx⟩,hsq,ht⟩)
  have hord : Ordinary R Y k :=
    ⟨by have := hr.hr; omega,hsq,ho,hx,hcard,hb.1.1.2,hb.1.2.1,hb.1.2.2⟩
  have hq : ∃ q ∈ k.primeFactors, levelR R^1000 < q := by
    by_contra! hq
    exact hb.2 (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hx⟩,hsq,
      fun q hq' => Nat.mem_primesLE.mpr ⟨hq q hq',Nat.prime_of_mem_primeFactors hq'⟩⟩)
  exact (mem_union.mp (ordinary_split hF hr hs hpr hpk hord he hn hdis hq)).elim h.1.2 h.2

lemma splitCover_bound {R Y : ℕ} (hr : High R) (hl : 1 ≤ Real.log (sizeR R))
    (hY : sizeR (R-1) ≤ Y) (hy : Y ≤ sizeR R) {n : ℕ} {F : ℕ → Finset ℕ} (hn : 2 ≤ n) (hf : Limited n F) :
    ((splitCover n F R Y).card:ℝ) ≤
      4 * Y * sharpW R ^ 3 *
        ((2*Real.exp 5/(n:ℝ)^10) * Real.log (sizeR R)) / (Real.log (boost R))^2 +
          (Y:ℝ)/(boost R:ℝ)^10 := by
  classical
  have hu := (level_ge R).trans hr.hV
  have hr' := hr.hr
  have hY2 : 2 ≤ Y := by have := block_lower (show 1 ≤ R by omega); have := level_ge R; omega
  have hτ : ∀ m ≤ Y, (divs Y m).card ≤ boost R^350 := fun m h =>
    (card_le_card (divs_mono hy)).trans ((divs_uniform hr.hr (h.trans hy)).trans
      (Nat.pow_le_pow_left hr.hV _))
  have ho (m : ℕ) (hm : m ∈ splitCo n F R Y) := (mem_filter.mp hm).2.2.2
  refine (sharpCover_count hY2 hu hτ (filter_subset _ _) ho hy hr.hu).trans ?_
  have hw := sharpW_pos R
  exact add_le_add_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (splitCo_mass hn hf (hY2.trans hy) hl hy) (by positivity))
      (sq_nonneg _)) _


end OMA.A277312
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

def BigIndex (n : ℕ) :=
  2 ≤ n ∧ coeff * 8 * 2^5 * (2*Real.exp 5) ≤ (n:ℝ)

lemma big_top : ∀ᶠ n : ℕ in atTop, BigIndex n :=
  (eventually_ge_atTop 2).and (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _))

lemma BigIndex.saves {n : ℕ} (hn : BigIndex n) {R : ℕ}
    (hR : 8 ≤ R) (hcut : R ≤ cutoff n) :
    coeff * 8 * Real.log R ^ 5 * (2*Real.exp 5 / (n:ℝ)^10) ≤ 1 := by
  have h1 := hn.1
  have hc : 0 < coeff := by unfold coeff; positivity
  have hl : Real.log R ≤ (2:ℝ)*n := by
    have hh := Real.log_le_log (by positivity : 0 < (R:ℝ))
      (by exact_mod_cast hcut.trans (cutoff_bar n) : (R:ℝ) ≤ (2:ℝ)^(2*n))
    rw [Real.log_pow] at hh
    push_cast at hh
    nlinarith [Real.log_two_lt_d9,Nat.cast_nonneg (α:=ℝ) n]
  have ht := log_nat_nonneg R
  rw [← mul_div_assoc,div_le_one (by positivity)]
  calc
    _ ≤ coeff*8*(2*(n:ℝ))^5*(2*Real.exp 5) := by gcongr
    _ = coeff * 8 * 2^5 * (2*Real.exp 5) * (n:ℝ)^5 := by ring
    _ ≤ (n:ℝ)*(n:ℝ)^5 := mul_le_mul_of_nonneg_right hn.2 (by positivity)
    _ ≤ _ := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ n by omega)) (by decide)

lemma half_count :
    ∀ᶠ R : ℕ in atTop, ∀ n, BigIndex n → R ≤ cutoff n → ∀ F, Limited n F → ∀ Y,
      sizeR (R-1) ≤ Y → Y ≤ sizeR R →
      4*8*Real.log (sizeR R)*((rejects R Y ∪ splitCover n F R Y).card:ℝ) ≤ Y := by
  filter_upwards [high_top,rejects_light 16 (by norm_num),
    level_error (C := 16) (by norm_num),log_size_top.eventually (eventually_ge_atTop 1),eventually_ge_atTop 8]
    with R hr hrej he hl hR8 n hn hcut F hf Y hY hy
  have hR := hr.hr
  have hR' : (1:ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R by omega)
  have hlog : 0 ≤ Real.log (sizeR R) := by linarith
  have hv : (1:ℝ) < boost R := by exact_mod_cast ((level_ge R).trans hr.hV)
  have hV := Real.log_pos hv
  have hm := sharp_numerical (by positivity : 0 < 2020*Real.exp 24)
    (by norm_num : (0:ℝ) < 4000000) (sharpW_pos R).le hlog hV
    (Nat.cast_nonneg Y) (by norm_num : (0:ℝ) ≤ 8) (log_nat_nonneg R) (by have := hn.1; positivity : 0 ≤ 2*Real.exp 5 / (n:ℝ)^10)
    (sharpW_upper (by omega) hr.hl) hr.log_ratio (hn.saves hR8 hcut)
  have herr : 4*8*Real.log (sizeR R)*((Y:ℝ)/(boost R:ℝ)^10) ≤ Y/4 := by
    have hrv : (R:ℝ) ≤ boost R := by
      have h0 := Nat.lt_two_pow_self (n := 4*(R+1))
      have h1 := Nat.lt_two_pow_self (n := 2^(4*(R+1)))
      exact_mod_cast (show R ≤ levelR R by unfold levelR; omega).trans hr.hV
    have hh : (8:ℝ)*(16*Real.log (sizeR R)) ≤ (boost R:ℝ)^10 := by
      refine le_trans ?_ (pow_le_pow_right₀ hv.le (by decide : 3 ≤ 10))
      rw [pow_succ']
      exact mul_le_mul (le_trans (by exact_mod_cast hR8 : (8:ℝ) ≤ R) hrv) (he.trans (pow_le_pow_left₀ (by positivity)
        (Nat.cast_le.mpr hr.hV) _)) (by positivity) (by positivity)
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) Y)]
  have hmain := splitCover_bound hr hl hY hy hn.1 hf
  have hs' : 16*8*Real.log (sizeR R)*((rejects R Y).card:ℝ) ≤ Y := by
    refine le_trans ?_ (hrej Y hY hy)
    have hh : (8:ℝ) ≤ (R:ℝ)^2 := by nlinarith [show (8:ℝ) ≤ R by exact_mod_cast hR8]
    gcongr
  have hu := Nat.cast_le (α:=ℝ) |>.mpr (card_union_le (rejects R Y) (splitCover n F R Y))
  rw [Nat.cast_add] at hu
  have h0 : 0 ≤ 4*8*Real.log (sizeR R) := by positivity
  linarith only [hm,herr,hs',mul_le_mul_of_nonneg_left hu h0,
    mul_le_mul_of_nonneg_left hmain h0,Nat.cast_nonneg (α:=ℝ) Y]


end OMA.A277312
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

lemma half_block :
    ∀ᶠ R : ℕ in atTop, ∀ n, BigIndex n → R ≤ cutoff n → ∀ F, Limited n F →
      ∀ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p ∧ scale p = R ∧ Rainbow (palette n) F p) →
        mass s ≤ 1/8 := by
  filter_upwards [half_count,high_top,log_size_top.eventually (eventually_ge_atTop 1)]
    with R hc hr hl n hn hcut F hf s hs
  have hlog : 0 < Real.log (sizeR R) := by linarith
  have hR := hr.hr
  have h1 (p : ℕ) (hp : p ∈ s) : 0 < p ∧ p ≤ sizeR R ∧
      4*8*Real.log (sizeR R)*((s.filter (· ≤ p)).card:ℝ) ≤ 2*p := by
    obtain ⟨hpr,he,_⟩ := hs p hp
    have h2 := scale_le p
    rw [he] at h2
    refine ⟨hpr.pos,by omega,?_⟩
    have hcnt := hc n hn hcut F hf (2*p) (scale_lt he (by omega)).le h2
    rw [Nat.cast_mul,Nat.cast_ofNat] at hcnt
    refine le_trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (card_le_card ?_)) (by positivity)) hcnt
    intro q hq
    obtain ⟨hm,hqp⟩ := mem_filter.mp hq
    obtain ⟨hprq,heq,hav⟩ := hs q hm
    exact splitCover_mem hf hr heq hprq (by omega) hav
  have hbound := rank_mass (by positivity) h1
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 4*8*Real.log (sizeR R))
  linarith only [hbound,hl]

lemma small_rain :
    ∃ D : ℝ, ∀ n, BigIndex n → ∀ F, Limited n F → ∀ s : Finset ℕ,
      (∀ p ∈ s, Nat.Prime p ∧ scale p ≤ cutoff n ∧ Rainbow (palette n) F p) →
      mass s ≤ D + (cutoff n:ℝ)/8 := by
  obtain ⟨R₀,hR⟩ := eventually_atTop.mp half_block
  refine ⟨mass (Nat.primesLE (sizeR R₀)) + 1,?_⟩
  intro n hn F hf s hs
  let A := s.filter fun p => scale p < R₀
  let B := s.filter fun p => ¬ scale p < R₀
  have h1 : mass A ≤ mass (Nat.primesLE (sizeR R₀)) := by
    apply mass_mono
    intro p hp
    obtain ⟨hm,hp⟩ := mem_filter.mp hp
    have := (scale_le p).trans (size_mono hp.le)
    exact Nat.mem_primesLE.mpr ⟨by omega,(hs p hm).1⟩
  have h2 : mass B ≤ (((cutoff n:ℝ)+1)/8) := by
    unfold mass
    rw [← sum_fiberwise_of_maps_to (g := scale) (s := B)
      (t := range (cutoff n+1)) (fun p h => mem_range.mpr
        (Nat.lt_succ_of_le (hs p (mem_filter.mp h).1).2.1))]
    have ht (R : ℕ) (h : R ∈ range (cutoff n+1)) :
        mass (B.filter (fun p => scale p = R)) ≤ 1/8 := by
      by_cases h0 : R₀ ≤ R
      · apply hR R h0 n hn (Nat.le_of_lt_succ (mem_range.mp h)) F hf
        intro p hp
        obtain ⟨hm,he⟩ := mem_filter.mp hp
        obtain ⟨hpr,_,hw⟩ := hs p (mem_filter.mp hm).1
        exact ⟨hpr,he,hw⟩
      · have he : B.filter (fun p => scale p = R) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro p hp
          obtain ⟨hm,he⟩ := mem_filter.mp hp
          have := (mem_filter.mp hm).2
          omega
        rw [he,mass,sum_empty]
        norm_num
    refine (sum_le_sum ht).trans ?_
    rw [sum_const,nsmul_eq_mul,card_range]
    push_cast
    exact le_of_eq (by ring)
  have he : mass A + mass B = mass s := sum_filter_add_sum_filter_not ..
  linarith only [he,h1,h2]

end OMA.A277312
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

lemma mass_regular {P : ℕ → ℕ → Prop} (h : Regular P) (s : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ ¬ P (scale p) p) :
    mass s ≤ ∑' p, badWeight P p := by
  classical
  refine le_trans ?_ (h.summable.sum_le_tsum s fun p _ => by
    unfold badWeight; split <;> positivity)
  apply sum_le_sum
  intro p hp
  rw [badWeight,if_pos (hs p hp)]

def Beyond (B p : ℕ) :=
  (B+2)^2 < p ∧ p.Prime ∧ ∀ k < p^2, k - carmichael k = p → Band 0 B 0 p k

open scoped Classical in
noncomputable def cleanBlock (B T : ℕ) := (oddBlock T).filter (Beyond B)

lemma cleanBlock_large (B : ℕ) (D : ℝ) :
    ∀ᶠ T : ℕ in atTop, (T:ℝ)+D < mass (cleanBlock B T) := by
  classical
  have h : Regular (fun _ p => Beyond B p) := band_regular 0 B 0 ((B+2)^2)
  let E := ∑' p, badWeight (fun _ p => Beyond B p) p
  filter_upwards [oddBlock_large (D+E),eventually_ge_atTop 1] with T ht h1
  have he : mass (cleanBlock B T) + mass ((oddBlock T).filter fun p => ¬Beyond B p) =
      mass (oddBlock T) := sum_filter_add_sum_filter_not ..
  have he' : mass ((oddBlock T).filter fun p => ¬Beyond B p) ≤ E := by
    apply mass_regular h
    intro p hp
    obtain ⟨hm,hn⟩ := mem_filter.mp hp
    exact ⟨(oddBlock_mem h1 hm).1,hn⟩
  linarith only [he,he',ht]

lemma target_card {n : ℕ} (hn : 2 ≤ n) :
    ((palette n).card:ℝ)*target n ≤ 3/4*(cutoff n:ℝ) := by
  have h2 : Real.log 2 ≤ Real.log n :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn : (2:ℝ) ≤ n)
  have h1 : (1:ℝ) ≤ 20*Real.log n := by linarith [Real.log_two_gt_d9]
  have h : target n ≤ 3/4*(n:ℝ) := by
    unfold target
    nlinarith [Real.log_nonneg h1,Real.log_two_lt_d9,Nat.cast_nonneg (α:=ℝ) n]
  rw [palette_card,cutoff,Nat.cast_mul,← mul_assoc,mul_comm _ (target n)]
  exact mul_le_mul_of_nonneg_right h (by positivity)

theorem more_independent (B : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ S : Finset ℕ, Independent S ∧
      (∀ p ∈ S, scale p ≤ cutoff n ∧ Beyond B p) ∧ target n < mass S := by
  classical
  obtain ⟨D,hD⟩ := small_rain
  filter_upwards [cutoff_top.eventually (cleanBlock_large B D),big_top]
    with n hh hn
  let s := cleanBlock B (cutoff n)
  let C := palette n
  have hn' := hn.1
  have ht : 1 ≤ cutoff n := Nat.mul_pos (by omega : 0 < n) (by positivity)
  have hs (p : ℕ) (hp : p ∈ s) := oddBlock_mem ht (mem_filter.mp hp).1
  obtain ⟨F,hF,hsub,hcov⟩ := greedy C ⟨0,mem_range.mpr (by positivity)⟩ s
    (fun p hp => ⟨(hs p hp).1,(hs p hp).2.1⟩)
  by_contra! hc
  have hm (i : ℕ) (hi : i ∈ C) : mass (F i) ≤ target n :=
    hc _ (hsub i hi).2 (fun p hp => ⟨(hs p ((hsub i hi).1 hp)).2.2,
      (mem_filter.mp ((hsub i hi).1 hp)).2⟩)
  have h1 : mass (C.biUnion F) ≤ 3/4*(cutoff n:ℝ) := by
    refine (mass_biUnion_le C F).trans ((sum_le_sum hm).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    exact target_card hn'
  have h2 : mass (s \ C.biUnion F) ≤ D+(cutoff n:ℝ)/8 := by
    apply hD n hn F ⟨hF,hm⟩
    intro p hp
    obtain ⟨hp,hout⟩ := Finset.mem_sdiff.mp hp
    exact ⟨(hs p hp).1,(hs p hp).2.2,hcov p hp hout⟩
  have h3 : s ⊆ C.biUnion F ∪ (s \ C.biUnion F) := by
    intro p hp
    by_cases h : p ∈ C.biUnion F
    · exact mem_union_left _ h
    · exact mem_union_right _ (Finset.mem_sdiff.mpr ⟨hp,h⟩)
  apply hh.not_ge
  refine (mass_mono h3).trans ((mass_union_le ..).trans ?_)
  linarith only [h1,h2,Nat.cast_nonneg (α:=ℝ) (cutoff n)]

end OMA.A277312
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma Independent.union_far {A S : Finset ℕ} {B : ℕ}
    (ha : Independent A) (hs : Independent S)
    (hu : ∀ p ∈ A, p ≤ B) (hf : ∀ p ∈ S, Beyond B p) :
    Independent (A ∪ S) ∧ mass (A ∪ S) = mass A + mass S := by
  have hb : B ≤ (B+2)^2 := by nlinarith
  have hd : Disjoint A S := disjoint_left.mpr fun p hp hq =>
    (hf p hq).1.not_ge ((hu p hp).trans hb)
  refine ⟨?_,sum_union hd⟩
  intro p hp
  rcases mem_union.mp hp with hp | hp
  · obtain ⟨hpr,h⟩ := ha p hp
    refine ⟨hpr,fun hw => ?_⟩
    obtain ⟨k,hk,he,hkA⟩ := h hw
    refine ⟨k,hk,he,disjoint_left.mpr ?_⟩
    intro q hq hmem
    rcases mem_union.mp hmem with hm | hm
    · exact disjoint_left.mp hkA hq hm
    · have h1 := (Nat.le_of_mem_primeFactors hq).trans (hk.le.trans
        (Nat.pow_le_pow_left ((hu p hp).trans (Nat.le_add_right B 2)) _))
      exact (hf q hm).1.not_ge h1
  · obtain ⟨hpr,h⟩ := hs p hp
    refine ⟨hpr,fun hw => ?_⟩
    obtain ⟨k,hk,he,hkS⟩ := h hw
    refine ⟨k,hk,he,disjoint_left.mpr ?_⟩
    intro q hq hmem
    rcases mem_union.mp hmem with hm | hm
    · have hr := (hf p hp).2.2 k hk he
      exact (hr.2.2.2.2.2 q (hu q hm) (Nat.prime_of_mem_primeFactors hq)).2
        (Nat.dvd_of_mem_primeFactors hq)
    · exact disjoint_left.mp hkS hq hm

theorem Independent.extend {A : Finset ℕ} (ha : Independent A) :
    ∀ᶠ n : ℕ in atTop, ∃ S : Finset ℕ, A ⊆ S ∧ Independent S ∧
      (∀ p ∈ S, scale p ≤ cutoff n) ∧ target n + mass A < mass S := by
  let B := A.sup id
  filter_upwards [more_independent B,cutoff_top.eventually (eventually_ge_atTop (A.sup scale))]
    with n h hT
  obtain ⟨s,hs,hp,hm⟩ := h
  obtain ⟨hi,hadd⟩ := ha.union_far hs (B := B)
    (fun p hp => le_sup (f := id) hp) (fun p h => (hp p h).2)
  refine ⟨A ∪ s,subset_union_left,hi,?_,by linarith only [hm,hadd]⟩
  intro p h
  rcases mem_union.mp h with h | h
  · exact (le_sup (f := scale) h).trans hT
  · exact (hp p h).1

theorem lower_shift (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∃ S : Finset ℕ, Independent S ∧
      (∀ p ∈ S, scale p ≤ cutoff n) ∧ target n + C < mass S := by
  obtain ⟨A,ha,hA⟩ := independent_unbounded C
  filter_upwards [ha.extend] with n hh
  obtain ⟨s,_,hi,hp,hm⟩ := hh
  exact ⟨s,hi,hp,by linarith only [hm,hA]⟩

end OMA.A277312
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma missing_prefix (hf : {n : ℕ | 1 ≤ n ∧ a n = prime n ^ 2}.Finite) (K : ℝ) :
    ∃ U : ℕ, 3 ≤ U ∧ ∀ S : Finset ℕ, Independent S →
      mass S + K < mass (S ∪ oddBlock U) := by
  obtain ⟨C,hC⟩ := multi_independent_bound hf
  obtain ⟨U,hU,he,hu⟩ := ((oddBlock_large (C+K)).and
    ((log_error (c:=1) (by norm_num) 0).and (eventually_ge_atTop 3))).exists
  refine ⟨U,hu,?_⟩
  have hl := Real.log_pos (show (1:ℝ) < U by exact_mod_cast (show 1 < U by omega))
  have hb : front U ≤ U := by
    unfold front
    linarith [Real.log_le_sub_one_of_pos hl]
  intro S hi
  have h := hC U hu (S ∩ oddBlock U) (hi.subset inter_subset_left) (by
    intro p hp
    exact (oddBlock_mem (by omega : 1 ≤ U) (mem_inter.mp hp).2).2.2)
  have hadd : mass (S ∪ oddBlock U) + mass (S ∩ oddBlock U) =
      mass S + mass (oddBlock U) := sum_union_inter ..
  linarith only [hU,hb,h,hadd]

lemma shifted_block (hf : {n : ℕ | 1 ≤ n ∧ a n = prime n ^ 2}.Finite) (D : ℝ) :
    ∀ᶠ R : ℕ in atTop, ∀ S : Finset ℕ, Independent S → (∀ p ∈ S, scale p ≤ R) →
      front R - D < mass S → mass (S.filter (fun p => scale p = R)) ≤ 1/(R:ℝ) := by
  obtain ⟨_,hb⟩ := witness_if_finite hf
  obtain ⟨U,hu,hU⟩ := missing_prefix hf (D + Real.log cost + expCost)
  filter_upwards [multi_block_prefix (oddBlock U) hb,eventually_ge_atTop U]
    with R hr hR S hi h hm
  apply hr S hi
  have hsub : S ∪ oddBlock U ⊆ Nat.primesLE (sizeR R) := by
    refine union_subset (hi.bounded h) ?_
    intro p hp
    obtain ⟨hle,hpr⟩ := Nat.mem_primesLE.mp (mem_filter.mp hp).1
    exact Nat.mem_primesLE.mpr ⟨hle.trans (size_mono (by omega)),hpr⟩
  apply lt_of_lt_of_le _ (mass_le_primeMass hsub (fun _ h => h))
  linarith only [hm,hU S hi]

end OMA.A277312
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma log_step_lb {T : ℕ} (h : 2 ≤ T) : Real.log T + 1/((T+1:ℕ):ℝ) ≤ Real.log (T+1:ℕ) := by
  have hpos : (1:ℝ) < T := by exact_mod_cast h
  have h2 := Real.log_le_sub_one_of_pos (show 0 < (T:ℝ)/((T+1:ℕ):ℝ) by positivity)
  rw [Real.log_div (by positivity) (by positivity)] at h2
  have h3 : (T:ℝ)/((T+1:ℕ):ℝ) - 1 = -(1/((T+1:ℕ):ℝ)) := by
    push_cast; field_simp; ring
  rw [h3] at h2
  linarith

theorem upper_shift (hf : {n : ℕ | 1 ≤ n ∧ a n = prime n ^ 2}.Finite) (D : ℝ) :
    ∀ᶠ T : ℕ in atTop, ∀ S : Finset ℕ, Independent S → (∀ p ∈ S, scale p ≤ T) →
      mass S ≤ front T - D := by
  obtain ⟨R₀,hR⟩ := eventually_atTop.mp (shifted_block hf D)
  let K := mass (Nat.primesLE (sizeR (R₀+3)))
  have hbound (T : ℕ) (ht : R₀ + 3 ≤ T) :
      ∀ S : Finset ℕ, Independent S → (∀ p ∈ S, scale p ≤ T) →
        mass S ≤ max (front T - D) (Real.log T + K) := by
    induction T, ht using Nat.le_induction with
    | base =>
      intro S hi h
      exact le_max_of_le_right ((mass_mono (hi.bounded h)).trans
        (le_add_of_nonneg_left (log_nat_nonneg _)))
    | succ t ht ih =>
      intro S hi h
      by_cases hm : front (t+1) - D < mass S
      · have h1 := hR (t+1) (by omega) S hi h hm
        have h2 := ih _ (hi.subset (filter_subset (fun p => ¬ scale p = t+1) S)) (by
          intro p hp
          obtain ⟨hm,hn⟩ := mem_filter.mp hp
          have := h p hm
          omega)
        have h3 := sum_filter_add_sum_filter_not S (fun p => scale p = t+1) (fun p => 1 / (p:ℝ))
        have h4 := front_step (show 2 ≤ t by omega)
        have h5 := log_step_lb (show 2 ≤ t by omega)
        unfold mass at *
        rcases le_max_iff.mp h2 with hh | hh
        · exact le_max_of_le_left (by linarith only [h1,hh,h3,h4])
        · exact le_max_of_le_right (by linarith only [h1,hh,h3,h5])
      · exact le_max_of_le_left (le_of_not_gt hm)
  have ht : Tendsto (fun T : ℕ => Real.log (Real.log T)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop (R₀+3),ht.eventually (eventually_ge_atTop ((K+D)/3))]
    with T hT hl S hi h
  refine (hbound T hT S hi h).trans (max_le le_rfl ?_)
  unfold front
  linarith

theorem main_of_shift
    (h : ∃ D : ℝ, ∃ᶠ T : ℕ in atTop, ∃ S : Finset ℕ, Independent S ∧
      (∀ p ∈ S, scale p ≤ T) ∧ front T - D < mass S) :
    {n : ℕ | 1 ≤ n ∧ a n = prime n ^ 2}.Infinite := by
  by_contra hf
  rw [Set.not_infinite] at hf
  obtain ⟨D,hD⟩ := h
  obtain ⟨T,⟨S,hi,hp,hm⟩,ht⟩ := (hD.and_eventually (upper_shift hf D)).exists
  exact hm.not_ge (ht S hi hp)

end OMA.A277312
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma cutoff_interval {N T : ℕ} (h : cutoff N ≤ T) :
    ∃ n, N ≤ n ∧ cutoff n ≤ T ∧ T < cutoff (n+1) := by
  have hx := (cutoff_top.eventually (eventually_gt_atTop T)).exists
  obtain ⟨k,hk⟩ := hx
  have ex : ∃ k, T < cutoff k := ⟨k,hk⟩
  have hl := Nat.find_spec ex
  have hN : N < Nat.find ex := lt_of_not_ge fun hb => hl.not_ge ((cutoff_mono hb).trans h)
  refine ⟨Nat.find ex-1,by omega,?_,by rwa [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find ex)]⟩
  exact le_of_not_gt (Nat.find_min ex (by omega))

noncomputable def back (T : ℕ) :=
  Real.log T - Real.log (Real.log T) - Real.log (Real.log (Real.log T))

lemma back_target {n T : ℕ} (hn : 3 ≤ n) (h : cutoff n ≤ T) (ht : T < cutoff (n+1)) :
    back T ≤ target n + 30 := by
  have hn3 : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (1:ℝ) < n := by linarith
  have hn0 := Real.log_pos hn1
  have hn2 : (1:ℝ) ≤ Real.log n := by
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    linarith [Real.exp_one_lt_d9]
  have hpos : 0 < cutoff n := Nat.mul_pos (by omega) (by positivity)
  have hlow := Real.log_le_log (by exact_mod_cast hpos : (0:ℝ) < cutoff n)
    (by exact_mod_cast h : (cutoff n:ℝ) ≤ T)
  have hu : T ≤ 4 * (n * 2^n) := by
    unfold cutoff at ht
    rw [pow_succ] at ht
    have hh := Nat.mul_le_mul_right (2^n) (show n+1 ≤ 2*n by omega)
    nlinarith
  have hu' := Real.log_le_log (show (0:ℝ) < T by exact_mod_cast hpos.trans_le h)
    (by exact_mod_cast hu : (T:ℝ) ≤ 4 * ((n:ℝ)*2^n))
  unfold cutoff at hlow
  push_cast at hlow
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow] at hlow
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow] at hu'
  have hb : (n:ℝ) ≤ 2 * Real.log T := by nlinarith [Real.log_two_gt_d9]
  have hl : 0 < Real.log T := by linarith
  have hc := Real.log_le_log (by positivity) hb
  rw [Real.log_mul (by positivity) hl.ne'] at hc
  have hd : Real.log n ≤ 2 * Real.log (Real.log T) := by
    have haux : 2 ≤ Real.log T := by nlinarith [Real.log_two_gt_d9]
    linarith [Real.log_le_log (by norm_num) haux]
  have he := Real.log_le_log hn0 hd
  have he' : 0 < Real.log (Real.log T) := by linarith
  rw [Real.log_mul (by positivity) he'.ne'] at he
  unfold back target
  rw [Real.log_mul (by positivity) hn0.ne']
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4),
    Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 20),Real.log_two_lt_d9]

theorem lower_uniform (C : ℝ) :
    ∀ᶠ T : ℕ in atTop, ∃ S : Finset ℕ, Independent S ∧
      (∀ p ∈ S, scale p ≤ T) ∧ back T + C < mass S := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (lower_shift (C+30))
  filter_upwards [eventually_ge_atTop (cutoff (N+3))] with T ht
  obtain ⟨n,hn,h,h'⟩ := cutoff_interval ht
  obtain ⟨S,hi,hp,hm⟩ := hN n (by omega)
  exact ⟨S,hi,fun p hq => (hp p hq).trans h,by
    linarith only [hm,back_target (by omega : 3 ≤ n) h h']⟩

end OMA.A277312
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

def EligibleSet (T : ℕ) (S : Finset ℕ) := Independent S ∧ ∀ p ∈ S, scale p ≤ T

lemma best_exists (T : ℕ) :
    ∃ S : Finset ℕ, EligibleSet T S ∧ ∀ s : Finset ℕ, EligibleSet T s → mass s ≤ mass S := by
  classical
  let F := (Nat.primesLE (sizeR T)).powerset.filter (EligibleSet T)
  have h : F.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
    fun _ h => by simp at h,fun _ h => by simp at h⟩⟩
  obtain ⟨S,hS,hm⟩ := exists_max_image F mass h
  exact ⟨S,(mem_filter.mp hS).2,fun s hs =>
    hm s (mem_filter.mpr ⟨mem_powerset.mpr (hs.1.bounded hs.2),hs⟩)⟩

noncomputable def best (T : ℕ) := mass (best_exists T).choose

lemma best_lower (C : ℝ) : ∀ᶠ T : ℕ in atTop, back T + C < best T := by
  filter_upwards [lower_uniform C] with T ht
  obtain ⟨S,hi,h,hm⟩ := ht
  exact hm.trans_le ((best_exists T).choose_spec.2 S ⟨hi,h⟩)

lemma best_upper (hf : {n : ℕ | 1 ≤ n ∧ a n = prime n ^ 2}.Finite) (C : ℝ) :
    ∀ᶠ T : ℕ in atTop, best T ≤ front T - C := by
  filter_upwards [upper_shift hf C] with T ht
  have h := (best_exists T).choose_spec.1
  exact ht _ h.1 h.2

theorem best_limit (hf : {n : ℕ | 1 ≤ n ∧ a n = prime n ^ 2}.Finite) :
    Tendsto (fun T : ℕ => best T / Real.log T) atTop (nhds 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ht : Tendsto (fun T : ℕ => Real.log T) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h := Real.isLittleO_log_id_atTop.bound (show 0 < ε/4 by positivity)
  filter_upwards [best_lower 0,best_upper hf 0,ht.eventually h,
    ht.eventually (eventually_gt_atTop 1)] with T hl hu hh hT
  have hp := Real.log_pos hT
  have hp' : 0 < Real.log T := by linarith
  rw [Real.norm_eq_abs,Real.norm_eq_abs,id_eq,abs_of_pos hp,abs_of_pos hp'] at hh
  unfold back at hl
  unfold front at hu
  rw [Real.dist_eq,abs_lt,lt_sub_iff_add_lt,sub_lt_iff_lt_add,lt_div_iff₀ hp',div_lt_iff₀ hp']
  constructor <;> nlinarith [Real.log_le_sub_one_of_pos hp]

theorem main_of_best
    (h : ∃ D : ℝ, ∃ᶠ T : ℕ in atTop, front T - D < best T) :
    {n : ℕ | 1 ≤ n ∧ a n = prime n ^ 2}.Infinite := by
  obtain ⟨D,hD⟩ := h
  apply main_of_shift
  refine ⟨D,hD.mono (fun T h => ?_)⟩
  have ha := (best_exists T).choose_spec.1
  exact ⟨_,ha.1,ha.2,h⟩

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


def exactInputs (N V g b m L : ℕ) := (range N).filter fun t =>
  Nat.gcd L (g*t) = g ∧ V < g*t+1 ∧ (g*t+1).Prime ∧ V < b*t+m ∧ (b*t+m).Prime

theorem corrected_bound {g b m L V N : ℕ} (hV : 2 ≤ V) (hg : 0 < g) (hb : 0 < b)
    (hL : 0 < L) (he : g*m = b+L) :
    ((exactInputs N V g b m L).card : ℝ) ≤
      2 * N * (ratio (2*g*b))^2 / (Real.log (V : ℝ))^2 + (V : ℝ)^640 := by
  obtain ⟨c,D,heq,hsep⟩ := fix_constant (V:=V) hL he
  have hh := sieve_pair (E:=2*g*b) (N:=N) hV (by positivity) (by simp [mul_assoc])
    heq (fun p hp => (hsep p hp).1)
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) hh
  intro t ht
  obtain ⟨ht,hgcd,hq,hpr,hp,hpr'⟩ := mem_filter.mp ht
  refine mem_filter.mpr ⟨ht,Nat.coprime_of_dvd ?_⟩
  intro r hr hd hdiv
  have hm : r ∈ goodPrimes (2*g*b) V := by
    rw [← good_factors]
    exact Nat.mem_primeFactors.mpr ⟨hr,hd,(modulus_sqfree _ _).ne_zero⟩
  have hle := (good_mem hm).2.1
  have hnq : ¬r ∣ g*t+1 := fun hd => (hle.trans_lt hq).ne ((Nat.prime_dvd_prime_iff_eq hr hpr).mp hd)
  have hnp : ¬r ∣ b*t+m := fun hd => (hle.trans_lt hp).ne ((Nat.prime_dvd_prime_iff_eq hr hpr').mp hd)
  have hdc := (hr.dvd_mul.mp hdiv).resolve_left hnq
  obtain ⟨⟨hng,hnb,_⟩,hdc',hcm⟩ := hsep r hm
  by_cases hdL : r ∣ L
  · have hbt := (Nat.dvd_add_iff_left (hdc' hdL)).mpr hdc
    apply hng
    rw [← hgcd]
    exact Nat.dvd_gcd hdL (dvd_mul_of_dvd_right ((hr.dvd_mul.mp hbt).resolve_left hnb) _)
  · exact hnp ((((hcm hdL).add_left (b*t)).dvd_iff (dvd_refl _)).mp hdc)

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

lemma coprime_line {p m b g t L : ℕ} (hp : p.Prime) (hm : 0 < m) (hlt : m < p)
    (he : g*m = b+L) (h : b*t+m = p) : m.Coprime L := by
  apply Nat.coprime_of_dvd
  intro r hr hrm hrl
  have hb : r ∣ b := (Nat.dvd_add_iff_left hrl).mpr (he ▸ dvd_mul_of_dvd_right hrm g)
  have hrp : r ∣ p := h ▸ Nat.dvd_add (dvd_mul_of_dvd_left hb t) hrm
  exact ((Nat.le_of_dvd hm hrm).trans_lt hlt).ne ((Nat.prime_dvd_prime_iff_eq hr hp).mp hrp)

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
