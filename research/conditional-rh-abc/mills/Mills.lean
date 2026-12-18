import Mathlib

/-!
# Mills' constant lies in `(1.3063778838, 1.3063778839)`, conditionally

* `Conditional.Mills.mem_Ioo_of_cubes`: if every interval `(n^3, (n+1)^3)`, `n ≥ 1`, contains a
  prime, then the least Mills number lies in `(1.3063778838, 1.3063778839)`
  (Caldwell–Cheng, J. Integer Seq. 8 (2005), Article 05.4.1).
* `Conditional.Mills.lower_bound_of_RH`: the same under `RiemannHypothesis` and
  `Conditional.A060199.SchoenfeldThetaBound` (Schoenfeld 1976, Thm 10, (6.2)); the cube-gap
  hypothesis is supplied by `Conditional.A060199.main_of_RH`, pasted verbatim below.

Lower bound: for any Mills number `A > 1`, `P k = ⌊A^(3^(k+1))⌋₊` is prime with `P k ^ 3 ≤ P (k+1)`,
forcing `P 3 ≥ 2521008887` (kernel-checked prime gaps), so `A^81 ≥ 2521008887 > 1.3063778838^81`.
Upper bound: from the hypothesis build primes `2, 11, 1361, 2521008887, …` with each in the next
cube gap, and `A₀ = ⨆ k, seq k ^ (1/3^(k+1))`; then `⌊A₀^(3^(k+1))⌋₊ = seq k` and
`A₀ ≤ 2521008888^(1/81) < 1.3063778839`.
-/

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


namespace Conditional.Mills

abbrev IsMills (A : ℝ) : Prop := ∀ (n : ℕ+), Prime ⌊A ^ (3 ^ (n : ℕ))⌋₊

abbrev IsMinMills (A : ℝ) : Prop := IsLeast {x | x > 1 ∧ IsMills x} A

/-! ### Lower bound -/

lemma floor_cube_ge {x : ℝ} (hx : 0 ≤ x) : ⌊x⌋₊ ^ 3 ≤ ⌊x ^ 3⌋₊ := by
  apply Nat.le_floor
  push_cast
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le hx) 3

lemma prime_ge_11 {p : ℕ} (hp : p.Prime) (h : 8 ≤ p) : 11 ≤ p := by
  by_contra h'
  interval_cases p <;> norm_num at hp

lemma prime_ge_1361 {p : ℕ} (hp : p.Prime) (h : 1331 ≤ p) : 1361 ≤ p := by
  by_contra h'
  interval_cases p <;> norm_num at hp

lemma prime_ge_2521008887 {p : ℕ} (hp : p.Prime) (h : 2521008881 ≤ p) : 2521008887 ≤ p := by
  by_contra h'
  interval_cases p <;> norm_num at hp

/-- Every Mills number exceeds `1.3063778838`. -/
theorem lower_of_isMills {A : ℝ} (h1 : 1 < A) (hM : IsMills A) : (1.3063778838 : ℝ) < A := by
  have hA0 : (0 : ℝ) ≤ A := by linarith
  set P : ℕ → ℕ := fun k => ⌊A ^ (3 ^ (k + 1))⌋₊ with hP
  have hprime : ∀ k, (P k).Prime := fun k => Nat.prime_iff.mpr (hM ⟨k + 1, Nat.succ_pos k⟩)
  have hstep : ∀ k, P k ^ 3 ≤ P (k + 1) := by
    intro k
    have : A ^ (3 ^ (k + 1 + 1)) = (A ^ (3 ^ (k + 1))) ^ 3 := by rw [← pow_mul, pow_succ]
    simp only [hP]; rw [this]
    exact floor_cube_ge (pow_nonneg hA0 _)
  have h0 : 2 ≤ P 0 := (hprime 0).two_le
  have h1' : 11 ≤ P 1 := by
    have := le_trans (Nat.pow_le_pow_left h0 3) (hstep 0)
    exact prime_ge_11 (hprime 1) (by simpa using this)
  have h2 : 1361 ≤ P 2 := by
    have := le_trans (Nat.pow_le_pow_left h1' 3) (hstep 1)
    exact prime_ge_1361 (hprime 2) (by simpa using this)
  have h3 : 2521008887 ≤ P 3 := by
    have := le_trans (Nat.pow_le_pow_left h2 3) (hstep 2)
    exact prime_ge_2521008887 (hprime 3) (by simpa using this)
  have hfl : (P 3 : ℝ) ≤ A ^ 81 := Nat.floor_le (pow_nonneg hA0 _)
  have h3R : (2521008887 : ℝ) ≤ P 3 := by exact_mod_cast h3
  by_contra hlt
  rw [not_lt] at hlt
  have : A ^ 81 ≤ (1.3063778838 : ℝ) ^ 81 := pow_le_pow_left₀ hA0 hlt 81
  have hnum : (1.3063778838 : ℝ) ^ 81 < 2521008887 := by norm_num
  linarith

/-! ### Upper bound: an explicit Mills number below `1.3063778839` -/

section Construction

variable (hC : ∀ n : ℕ, 1 ≤ n → ∃ p : ℕ, p.Prime ∧ n ^ 3 < p ∧ p < (n + 1) ^ 3)

/-- A prime in `(m^3, (m+1)^3)`, chosen from `hC`. -/
noncomputable def nxt (m : ℕ) : ℕ := if h : 1 ≤ m then Classical.choose (hC m h) else 0

lemma nxt_spec {m : ℕ} (hm : m.Prime) :
    (nxt hC m).Prime ∧ m ^ 3 < nxt hC m ∧ nxt hC m < (m + 1) ^ 3 := by
  have h1 : 1 ≤ m := hm.one_lt.le
  simp only [nxt, dif_pos h1]
  exact Classical.choose_spec (hC m h1)

/-- The sequence `2, 11, 1361, 2521008887, …`; term `k` is the floor of `A₀ ^ 3 ^ (k+1)`. -/
noncomputable def seq : ℕ → ℕ
  | 0 => 2
  | 1 => 11
  | 2 => 1361
  | 3 => 2521008887
  | (k + 4) => nxt hC (seq (k + 3))

set_option maxRecDepth 100000 in
lemma seq_prime : ∀ k, (seq hC k).Prime
  | 0 => by simp only [seq]; norm_num
  | 1 => by simp only [seq]; norm_num
  | 2 => by simp only [seq]; norm_num
  | 3 => by simp only [seq]; norm_num
  | (k + 4) => by simp only [seq]; exact (nxt_spec hC (seq_prime (k + 3))).1

lemma seq_step : ∀ k, seq hC k ^ 3 < seq hC (k + 1) ∧ seq hC (k + 1) < (seq hC k + 1) ^ 3
  | 0 => by simp only [seq]; norm_num
  | 1 => by simp only [seq]; norm_num
  | 2 => by simp only [seq]; norm_num
  | (k + 3) => by
      show seq hC (k + 3) ^ 3 < seq hC (k + 4) ∧ seq hC (k + 4) < (seq hC (k + 3) + 1) ^ 3
      simp only [seq]
      exact (nxt_spec hC (seq_prime hC (k + 3))).2

/-- `(a+1)^3 - 1 = a (a^2+3a+3)` is composite, so the next term is at most `(a+1)^3 - 2`. -/
lemma seq_succ_add_one_lt (k : ℕ) : seq hC (k + 1) + 1 < (seq hC k + 1) ^ 3 := by
  obtain ⟨hlo, hhi⟩ := seq_step hC k
  set a := seq hC k with ha
  set b := seq hC (k + 1) with hb
  have hpa : a.Prime := seq_prime hC k
  have hpb : b.Prime := seq_prime hC (k + 1)
  rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hhi) with h | h
  · exact h
  · exfalso
    have hbeq : b = a * (a ^ 2 + 3 * a + 3) := by
      have : b + 1 = (a + 1) ^ 3 := h
      nlinarith
    have hdvd : a ∣ b := ⟨_, hbeq⟩
    rcases hpb.eq_one_or_self_of_dvd a hdvd with h1 | h1
    · exact hpa.one_lt.ne' h1
    · have : a ≤ a ^ 3 := Nat.le_self_pow (by norm_num) a
      omega

/-- Lower approximant `seq k ^ (1 / 3^(k+1))`. -/
noncomputable def u (k : ℕ) : ℝ := (seq hC k : ℝ) ^ ((3 ^ (k + 1) : ℕ) : ℝ)⁻¹

/-- Upper approximant `(seq k + 1) ^ (1 / 3^(k+1))`. -/
noncomputable def v (k : ℕ) : ℝ := ((seq hC k : ℝ) + 1) ^ ((3 ^ (k + 1) : ℕ) : ℝ)⁻¹

lemma u_nonneg (k : ℕ) : 0 ≤ u hC k := Real.rpow_nonneg (Nat.cast_nonneg _) _

lemma v_nonneg (k : ℕ) : 0 ≤ v hC k := Real.rpow_nonneg (by positivity) _

lemma u_pow (k : ℕ) : u hC k ^ (3 ^ (k + 1)) = (seq hC k : ℝ) :=
  Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) (by positivity)

lemma v_pow (k : ℕ) : v hC k ^ (3 ^ (k + 1)) = (seq hC k : ℝ) + 1 :=
  Real.rpow_inv_natCast_pow (by positivity) (by positivity)

lemma pow_succ_exp (x : ℝ) (k : ℕ) : x ^ (3 ^ (k + 1 + 1)) = (x ^ (3 ^ (k + 1))) ^ 3 := by
  rw [← pow_mul, pow_succ]

lemma u_le_succ (k : ℕ) : u hC k ≤ u hC (k + 1) := by
  rw [← pow_le_pow_iff_left₀ (u_nonneg hC k) (u_nonneg hC (k + 1))
    (show 3 ^ (k + 1 + 1) ≠ 0 by positivity)]
  rw [pow_succ_exp, u_pow, u_pow]
  exact_mod_cast (seq_step hC k).1.le

lemma v_succ_le (k : ℕ) : v hC (k + 1) ≤ v hC k := by
  rw [← pow_le_pow_iff_left₀ (v_nonneg hC (k + 1)) (v_nonneg hC k)
    (show 3 ^ (k + 1 + 1) ≠ 0 by positivity)]
  rw [v_pow hC (k + 1), pow_succ_exp (v hC k) k, v_pow]
  exact_mod_cast (seq_succ_add_one_lt hC k).le

lemma u_le_v_self (k : ℕ) : u hC k ≤ v hC k := by
  rw [← pow_le_pow_iff_left₀ (u_nonneg hC k) (v_nonneg hC k)
    (show 3 ^ (k + 1) ≠ 0 by positivity)]
  rw [u_pow, v_pow]; linarith

lemma u_le_v (k m : ℕ) : u hC k ≤ v hC m :=
  calc u hC k ≤ u hC (max k m) := monotone_nat_of_le_succ (u_le_succ hC) (le_max_left k m)
    _ ≤ v hC (max k m) := u_le_v_self hC _
    _ ≤ v hC m := antitone_nat_of_succ_le (v_succ_le hC) (le_max_right k m)

/-- The constructed Mills number. -/
noncomputable def A₀ : ℝ := ⨆ k, u hC k

lemma bdd : BddAbove (Set.range (u hC)) := ⟨v hC 0, by rintro _ ⟨k, rfl⟩; exact u_le_v hC k 0⟩

lemma u_le_A₀ (k : ℕ) : u hC k ≤ A₀ hC := le_ciSup (bdd hC) k

lemma A₀_le_v (m : ℕ) : A₀ hC ≤ v hC m := ciSup_le fun k => u_le_v hC k m

lemma A₀_nonneg : 0 ≤ A₀ hC := (u_nonneg hC 0).trans (u_le_A₀ hC 0)

lemma floor_A₀ (k : ℕ) : ⌊A₀ hC ^ (3 ^ (k + 1))⌋₊ = seq hC k := by
  rw [Nat.floor_eq_iff (pow_nonneg (A₀_nonneg hC) _)]
  constructor
  · rw [← u_pow]
    exact pow_le_pow_left₀ (u_nonneg hC k) (u_le_A₀ hC k) _
  · rw [← pow_lt_pow_iff_left₀ (pow_nonneg (A₀_nonneg hC) _) (by positivity)
      (show (3 : ℕ) ≠ 0 by norm_num), ← pow_succ_exp]
    calc A₀ hC ^ (3 ^ (k + 1 + 1)) ≤ v hC (k + 1) ^ (3 ^ (k + 1 + 1)) :=
          pow_le_pow_left₀ (A₀_nonneg hC) (A₀_le_v hC (k + 1)) _
      _ = (seq hC (k + 1) : ℝ) + 1 := v_pow hC (k + 1)
      _ < ((seq hC k : ℝ) + 1) ^ 3 := by exact_mod_cast seq_succ_add_one_lt hC k

lemma isMills_A₀ : IsMills (A₀ hC) := by
  intro n
  obtain ⟨k, hk⟩ : ∃ k, (n : ℕ) = k + 1 := ⟨(n : ℕ) - 1, by have := n.pos; omega⟩
  rw [hk, floor_A₀]
  exact Nat.prime_iff.mp (seq_prime hC k)

lemma one_lt_A₀ : 1 < A₀ hC := by
  have h : (2 : ℝ) ≤ A₀ hC ^ 3 := by
    have := floor_A₀ hC 0
    have h2 : seq hC 0 = 2 := rfl
    rw [h2] at this
    have := Nat.floor_le (pow_nonneg (A₀_nonneg hC) (3 ^ (0 + 1)))
    simp_all
  by_contra hle
  rw [not_lt] at hle
  have := pow_le_one₀ (n := 3) (A₀_nonneg hC) hle
  linarith

lemma A₀_lt : A₀ hC < 1.3063778839 := by
  have h := v_pow hC 3
  have h3 : seq hC 3 = 2521008887 := rfl
  rw [h3] at h
  norm_num at h
  have hv : v hC 3 < 1.3063778839 := by
    rw [← pow_lt_pow_iff_left₀ (v_nonneg hC 3) (by norm_num) (show (81 : ℕ) ≠ 0 by norm_num), h]
    norm_num
  exact (A₀_le_v hC 3).trans_lt hv

end Construction

/-- Mills' theorem from the cube-gap hypothesis. -/
theorem exists_isMills (hC : ∀ n : ℕ, 1 ≤ n → ∃ p : ℕ, p.Prime ∧ n ^ 3 < p ∧ p < (n + 1) ^ 3) :
    ∃ A > 1, IsMills A :=
  ⟨A₀ hC, one_lt_A₀ hC, isMills_A₀ hC⟩

/-- **Caldwell–Cheng**, conditional on a prime in every cube gap `(n^3, (n+1)^3)`, `n ≥ 1`. -/
theorem mem_Ioo_of_cubes
    (hC : ∀ n : ℕ, 1 ≤ n → ∃ p : ℕ, p.Prime ∧ n ^ 3 < p ∧ p < (n + 1) ^ 3)
    {A : ℝ} (hA : IsMinMills A) : A ∈ Set.Ioo (1.3063778838 : ℝ) 1.3063778839 :=
  ⟨lower_of_isMills hA.1.1 hA.1.2,
    (hA.2 ⟨one_lt_A₀ hC, isMills_A₀ hC⟩).trans_lt (A₀_lt hC)⟩

/-- Under RH (+ Schoenfeld's explicit bound), every cube gap `(n^3, (n+1)^3)`, `n ≥ 1`,
contains a prime (via `Conditional.A060199.main_of_RH`, which gives at least four). -/
theorem cubes_of_RH (hRH : RiemannHypothesis) (hSch : Conditional.A060199.SchoenfeldThetaBound) :
    ∀ n : ℕ, 1 ≤ n → ∃ p : ℕ, p.Prime ∧ n ^ 3 < p ∧ p < (n + 1) ^ 3 := by
  intro n hn
  have h4 := Conditional.A060199.main_of_RH hRH hSch n hn
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega :
    0 < ((Finset.Ioo (n ^ 3) ((n + 1) ^ 3)).filter Nat.Prime).card)
  simp only [Finset.mem_filter, Finset.mem_Ioo] at hp
  exact ⟨p, hp.2, hp.1.1, hp.1.2⟩

/-- **Mills' constant lower bound** (Caldwell–Cheng 2005), conditional on RH and Schoenfeld's
explicit form of the prime number theorem under RH. -/
theorem lower_bound_of_RH (hRH : RiemannHypothesis)
    (hSch : Conditional.A060199.SchoenfeldThetaBound) {A : ℝ} (hA : IsMinMills A) :
    A ∈ Set.Ioo (1.3063778838 : ℝ) 1.3063778839 :=
  mem_Ioo_of_cubes (cubes_of_RH hRH hSch) hA

end Conditional.Mills


#print axioms Conditional.Mills.mem_Ioo_of_cubes
#print axioms Conditional.Mills.exists_isMills
#print axioms Conditional.Mills.lower_bound_of_RH
