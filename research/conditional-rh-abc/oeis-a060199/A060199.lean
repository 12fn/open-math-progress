import Mathlib

/-!
# OEIS A060199 under the Riemann hypothesis

`RH ⟹ for every n ≥ 1 there are at least four primes strictly between n^3 and (n+1)^3.`

Hypotheses of `main_of_RH`:
* `hRH  : RiemannHypothesis` (Mathlib's definition);
* `hSch : SchoenfeldThetaBound`, the implication
  `RH → ∀ x ≥ 599, |θ(x) - x| < √x (log x)^2 / (8π)`
  (L. Schoenfeld, Math. Comp. 30 (1976), Theorem 10, (6.2)); it is a published theorem that is
  not in Mathlib.

Nothing else is assumed. The range `1 ≤ n ≤ 8` (where `n^3 < 599`) is checked in the kernel.
-/

open Real Chebyshev Finset

namespace Conditional.A060199

/-- Schoenfeld (1976), Theorem 10, (6.2): under RH, `|θ(x) - x| < √x (log x)^2 / (8π)` for
`x ≥ 599`. -/
def SchoenfeldThetaBound : Prop :=
  RiemannHypothesis → ∀ x : ℝ, 599 ≤ x → |θ x - x| < √x * (log x) ^ 2 / (8 * π)

/-- `log y ≤ y / e` for `y > 0`. -/
lemma log_le_div_e {y : ℝ} (hy : 0 < y) : log y ≤ y / exp 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hy (exp_pos 1))
  rw [Real.log_div hy.ne' (exp_pos 1).ne', Real.log_exp] at h
  linarith

/-- The Schoenfeld error term at a cube: `√(k^3) (log k^3)^2 / (8π) ≤ (39/50) k^2`. -/
lemma err_cube_le {k : ℝ} (hk : 1 ≤ k) :
    √(k ^ 3) * (log (k ^ 3)) ^ 2 / (8 * π) ≤ 39 / 50 * k ^ 2 := by
  have hk0 : (0 : ℝ) < k := by linarith
  set s := √k with hs
  set u := √s with hu
  have hs0 : 0 < s := Real.sqrt_pos.2 hk0
  have hu0 : 0 < u := Real.sqrt_pos.2 hs0
  have hss : s * s = k := Real.mul_self_sqrt hk0.le
  have huu : u * u = s := Real.mul_self_sqrt hs0.le
  have hsqrt : √(k ^ 3) = k * s := by
    have : k ^ 3 = (k * s) ^ 2 := by nlinarith
    rw [this, Real.sqrt_sq (by positivity)]
  have hlogk : log k = 4 * log u := by
    have : k = u ^ 4 := by nlinarith
    rw [this, Real.log_pow]; push_cast; ring
  have hlog3 : log (k ^ 3) = 12 * log u := by
    rw [Real.log_pow, hlogk]; push_cast; ring
  have hlogu : log u ≤ u / exp 1 := log_le_div_e hu0
  have hlogu0 : 0 ≤ log u := by
    apply Real.log_nonneg
    have h1 : (1 : ℝ) ≤ s := by rw [hs]; exact Real.one_le_sqrt.2 hk
    rw [hu]; exact Real.one_le_sqrt.2 h1
  have he : (2.7182818283 : ℝ) < exp 1 := Real.exp_one_gt_d9
  have hpi : (3.14 : ℝ) < π := Real.pi_gt_d2
  have hsq : (log u) ^ 2 ≤ s / (exp 1) ^ 2 := by
    have : (log u) ^ 2 ≤ (u / exp 1) ^ 2 := by
      apply pow_le_pow_left₀ hlogu0 hlogu
    rw [div_pow] at this
    have h2 : u ^ 2 = s := by rw [sq]; exact huu
    rwa [h2] at this
  rw [hsqrt, hlog3]
  have hE : (7.38 : ℝ) < (exp 1) ^ 2 := by nlinarith
  have hsq' : (log u) ^ 2 ≤ s / 7.38 := by
    refine hsq.trans ?_
    apply div_le_div_of_nonneg_left hs0.le (by norm_num) hE.le
  rw [div_le_iff₀ (by positivity)]
  have hks : 0 ≤ k * s := by positivity
  calc k * s * (12 * log u) ^ 2 = 144 * (k * s) * (log u) ^ 2 := by ring
    _ ≤ 144 * (k * s) * (s / 7.38) := by gcongr
    _ = 144 / 7.38 * k ^ 2 := by rw [← hss]; ring
    _ ≤ 39 / 50 * k ^ 2 * (8 * 3.14) := by nlinarith [sq_nonneg k]
    _ ≤ 39 / 50 * k ^ 2 * (8 * π) := by gcongr

/-- `θ(b) - θ(a)` is the sum of `log p` over the primes in `(a, b]`. -/
lemma theta_sub (a b : ℕ) (hab : a ≤ b) :
    θ (b : ℝ) - θ (a : ℝ) = ∑ p ∈ (Ioc a b).filter Nat.Prime, log (p : ℝ) := by
  simp only [theta, Nat.floor_natCast]
  have hunion : Ioc 0 b = Ioc 0 a ∪ Ioc a b := by
    ext x; simp only [mem_union, mem_Ioc]; omega
  have hdisj : Disjoint ((Ioc 0 a).filter Nat.Prime) ((Ioc a b).filter Nat.Prime) := by
    apply Finset.disjoint_filter_filter
    rw [Finset.disjoint_left]; intro x hx hx'
    simp only [mem_Ioc] at hx hx'; omega
  rw [hunion, Finset.filter_union, Finset.sum_union hdisj]; ring

/-- The analytic range `n ≥ 9`. -/
theorem large (hRH : RiemannHypothesis) (hSch : SchoenfeldThetaBound) (n : ℕ) (hn : 9 ≤ n) :
    4 ≤ ((Finset.Ioo (n ^ 3) ((n + 1) ^ 3)).filter Nat.Prime).card := by
  have hS := hSch hRH
  have hnR : (9 : ℝ) ≤ n := by exact_mod_cast hn
  -- Schoenfeld at both cubes
  have ha599 : (599 : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith [sq_nonneg ((n : ℝ) - 9)]
  have hb599 : (599 : ℝ) ≤ ((n : ℝ) + 1) ^ 3 := by nlinarith [sq_nonneg ((n : ℝ) - 9)]
  have hA := (hS _ ha599).trans_le (err_cube_le (k := (n : ℝ)) (by linarith))
  have hB := (hS _ hb599).trans_le (err_cube_le (k := (n : ℝ) + 1) (by linarith))
  rw [abs_lt] at hA hB
  have hdiff : 9 * ((n : ℝ) + 1) < θ (((n : ℝ) + 1) ^ 3) - θ ((n : ℝ) ^ 3) := by
    nlinarith [sq_nonneg ((n : ℝ) - 9)]
  -- the sum over primes
  have hcast1 : ((n ^ 3 : ℕ) : ℝ) = (n : ℝ) ^ 3 := by push_cast; ring
  have hcast2 : (((n + 1) ^ 3 : ℕ) : ℝ) = ((n : ℝ) + 1) ^ 3 := by push_cast; ring
  have hle : n ^ 3 ≤ (n + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have hsum := theta_sub (n ^ 3) ((n + 1) ^ 3) hle
  rw [hcast1, hcast2] at hsum
  -- the right end point is not prime
  have hnp : ¬ Nat.Prime ((n + 1) ^ 3) := Nat.Prime.not_prime_pow (by norm_num)
  have hfilter : (Ioc (n ^ 3) ((n + 1) ^ 3)).filter Nat.Prime
      = (Ioo (n ^ 3) ((n + 1) ^ 3)).filter Nat.Prime := by
    ext p
    simp only [mem_filter, mem_Ioc, mem_Ioo]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩
      refine ⟨⟨h1, lt_of_le_of_ne h2 ?_⟩, hp⟩
      rintro rfl; exact hnp hp
    · rintro ⟨⟨h1, h2⟩, hp⟩; exact ⟨⟨h1, h2.le⟩, hp⟩
  rw [hfilter] at hsum
  set F := (Ioo (n ^ 3) ((n + 1) ^ 3)).filter Nat.Prime with hF
  -- each term is at most log((n+1)^3) = 3 log(n+1) ≤ 3 (n+1)
  have hterm : ∀ p ∈ F, log (p : ℝ) ≤ 3 * ((n : ℝ) + 1) := by
    intro p hp
    simp only [hF, mem_filter, mem_Ioo] at hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.2.pos
    have hpb : (p : ℝ) ≤ ((n : ℝ) + 1) ^ 3 := by
      rw [← hcast2]; exact_mod_cast hp.1.2.le
    calc log (p : ℝ) ≤ log (((n : ℝ) + 1) ^ 3) := Real.log_le_log hp0 hpb
      _ = 3 * log ((n : ℝ) + 1) := by rw [Real.log_pow]; push_cast; ring
      _ ≤ 3 * ((n : ℝ) + 1) := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (n : ℝ) + 1 by linarith)
        linarith
  have hbound : ∑ p ∈ F, log (p : ℝ) ≤ F.card * (3 * ((n : ℝ) + 1)) := by
    have := Finset.sum_le_card_nsmul F (fun p => log (p : ℝ)) (3 * ((n : ℝ) + 1)) hterm
    simpa [nsmul_eq_mul] using this
  by_contra hlt
  rw [not_le] at hlt
  have hc : (F.card : ℝ) ≤ 3 := by exact_mod_cast Nat.lt_succ_iff.mp hlt
  have : (F.card : ℝ) * (3 * ((n : ℝ) + 1)) ≤ 3 * (3 * ((n : ℝ) + 1)) := by
    apply mul_le_mul_of_nonneg_right hc; linarith
  linarith

/-- The finite range `1 ≤ n ≤ 8`, in the kernel. -/
theorem small (n : ℕ) (h1 : 1 ≤ n) (h8 : n ≤ 8) :
    4 ≤ ((Finset.Ioo (n ^ 3) ((n + 1) ^ 3)).filter Nat.Prime).card := by
  have key : ∀ (a b : ℕ) (s : Finset ℕ), s.card = 4 →
      (∀ p ∈ s, a < p ∧ p < b ∧ p.Prime) → 4 ≤ ((Finset.Ioo a b).filter Nat.Prime).card := by
    intro a b s hs h
    rw [← hs]
    apply Finset.card_le_card
    intro p hp
    obtain ⟨h1, h2, h3⟩ := h p hp
    simp [h1, h2, h3]
  interval_cases n
  · exact key _ _ {2, 3, 5, 7} (by decide) (by intro p hp; fin_cases hp <;> norm_num)
  · exact key _ _ {11, 13, 17, 19} (by decide) (by intro p hp; fin_cases hp <;> norm_num)
  · exact key _ _ {29, 31, 37, 41} (by decide) (by intro p hp; fin_cases hp <;> norm_num)
  · exact key _ _ {67, 71, 73, 79} (by decide) (by intro p hp; fin_cases hp <;> norm_num)
  · exact key _ _ {127, 131, 137, 139} (by decide) (by intro p hp; fin_cases hp <;> norm_num)
  · exact key _ _ {223, 227, 229, 233} (by decide) (by intro p hp; fin_cases hp <;> norm_num)
  · exact key _ _ {347, 349, 353, 359} (by decide) (by intro p hp; fin_cases hp <;> norm_num)
  · exact key _ _ {521, 523, 541, 547} (by decide) (by intro p hp; fin_cases hp <;> norm_num)

/-- **A060199 under RH.** Statement copied verbatim from `OMA.S_oeis_a060199.main`. -/
theorem main_of_RH (hRH : RiemannHypothesis) (hSch : SchoenfeldThetaBound) :
    ∀ n : ℕ, 1 ≤ n →
      4 ≤ ((Finset.Ioo (n ^ 3) ((n + 1) ^ 3)).filter Nat.Prime).card := by
  intro n hn
  by_cases h : n ≤ 8
  · exact small n hn h
  · exact large hRH hSch n (by omega)

end Conditional.A060199

#print axioms Conditional.A060199.main_of_RH
