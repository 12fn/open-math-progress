import Mathlib

/-!
# OEIS A257315: EKG-like sequence on numbers of the form prime + 32

Source: https://oeis.org/A257315
Credit: @max-otc

Claim: a(1) = 34, a(2) = 35, and for n > 2, a(n) is the smallest number of the form prime + 32
not already used that shares a factor with a(n-1). Conjecture: n ↦ a(n) - 32 is a permutation
of the primes, i.e. a bijection from {n ≥ 1} onto the set of primes.
Conventions: offset 1; 'shares a factor' means gcd > 1; the next term is defined by sInf.
The history is stored as a list with the newest term first.
-/

namespace OMA.S_oeis_a257315

/-- Next term given the history (newest first): the least prime + 32 not in the history
with gcd > 1 against the newest term. -/
noncomputable def step (l : List ℕ) : ℕ :=
  sInf {m : ℕ | (∃ p, p.Prime ∧ m = p + 32) ∧ m ∉ l ∧ 1 < Nat.gcd m l.headI}

/-- History of the sequence after `n+1` terms, newest first. -/
noncomputable def L : ℕ → List ℕ
  | 0 => [34]
  | 1 => [35, 34]
  | (n + 2) => step (L (n + 1)) :: L (n + 1)

/-- The sequence A257315 with offset 1. -/
noncomputable def a (n : ℕ) : ℕ := (L (n - 1)).headI

end OMA.S_oeis_a257315

/-!
# Dirichlet infection and two-step `minFac` escape reduction for OEIS A257315

Reduction `oeis-a257315.R1` — Credit: @eoin-or

OEIS A257315 starts with $a(1) = 34 = 2 + 32$ and $a(2) = 35 = 3 + 32$, and for $n > 2$ defines
$a(n)$ to be the least unused integer of the form $p + 32$ ($p$ prime) with $\gcd(a(n), a(n - 1)) > 1$.
Vladimir Shevelev conjectured that $n \mapsto a(n) - 32$ is a bijection from $\{n \ge 1\}$ onto the
set of primes.

Because the offset $32 = 2^5$ is a power of $2$, every odd integer $M$ satisfies $\gcd(-32, M) = 1$.
Using Mathlib's Dirichlet theorem on primes in arithmetic progressions
(`Nat.forall_exists_prime_gt_and_zmodEq`), we prove three structural results unconditionally:

1. **Well-definedness, oddness, and strict injectivity** (`sub_32_mapsTo`, `sub_32_injOn`,
   `a_odd_and_ge_35`, `a_step_props`): Every $a(n)$ ($n \ge 1$) has $a(n) - 32$ prime, the map
   $n \mapsto a(n) - 32$ is injective on `Set.Ici 1`, and for all $n \ge 2$, $a(n) \ge 35$ is odd
   with $\gcd(a(n + 1), a(n)) > 1$.
2. **Single-prime infection theorem** (`bijOn_of_exists_prime_infinite_dvd`): If even **one** prime
   $r$ divides $a(n)$ for infinitely many $n$, then every number $p + 32$ divisible by $r$ must
   eventually appear in $a$; applying Dirichlet's theorem modulo $q r$ then forces **every** odd
   prime $q$ to divide infinitely many $a(n)$, which forces every prime $p$ to appear as $a(n) - 32$.
3. **Two-step `minFac` escape barrier** (`escape_barrier_of_no_infinite`): If instead every prime
   divides only finitely many $a(n)$, then `(a n).minFac → ∞` and for every $Q \in \mathbb{N}$ and
   all sufficiently large $n$:
   - if $a(n)$ is prime, then $c \cdot a(n) - 32$ is composite for every $2 \le c \le Q$;
   - if $(c \cdot \operatorname{minFac}(a(n)) - 32)$ is prime for some $2 \le c \le Q$, then
     $a(n + 1)$ must itself be prime.

This splits the remaining open escape exclusion into two distinct regimes: `H1` (infinitely many
prime terms $a(n)$) and `H2` (eventually all $a(n)$ composite).
-/

namespace OMA.R_oeis_a257315_R1

open Finset Filter Set OMA.S_oeis_a257315

/- Section 1: Dirichlet's theorem modulo odd integers, well-definedness, and injectivity. -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e0dfb0cc794637d33127087327143083939f1fb4/reductions/oeis-a257315.R1.lean#L42-L61 (via LTS Wiki)
lemma exists_prime_add_32_dvd_gt {M : ℕ} (hM : Odd M) (B : ℕ) :
    ∃ p > B, p.Prime ∧ M ∣ p + 32 := by
  have hM0 : M ≠ 0 := by
    rintro rfl
    simp at hM
  have hcop2 : IsCoprime (2 : ℤ) (M : ℤ) := by
    obtain ⟨u, rfl⟩ := hM
    exact ⟨-(u : ℤ), 1, by push_cast; ring⟩
  have hcop : IsCoprime (-32 : ℤ) (M : ℤ) := by
    have hpow : IsCoprime ((2 : ℤ) ^ 5) (M : ℤ) := hcop2.pow_left
    have hneg : IsCoprime (-((2 : ℤ) ^ 5)) (M : ℤ) := hpow.neg_left
    simpa using hneg
  obtain ⟨p, hpB, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_zmodEq B hM0 hcop
  refine ⟨p, hpB, hp, ?_⟩
  have hdvdZ : (M : ℤ) ∣ (-32 : ℤ) - (p : ℤ) := Int.modEq_iff_dvd.mp hmod
  have hdvdZ' : (M : ℤ) ∣ ((p + 32 : ℕ) : ℤ) := by
    have heq : (-32 : ℤ) - (p : ℤ) = -((p + 32 : ℕ) : ℤ) := by push_cast; ring
    rw [heq, dvd_neg] at hdvdZ
    exact hdvdZ
  exact Int.ofNat_dvd.mp hdvdZ'

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e0dfb0cc794637d33127087327143083939f1fb4/reductions/oeis-a257315.R1.lean#L63-L69 (via LTS Wiki)
lemma mem_L_34 (k : ℕ) : 34 ∈ L k := by
  induction k with
  | zero => simp [L]
  | succ k ih =>
    cases k with
    | zero => simp [L]
    | succ n => exact List.mem_cons_of_mem _ ih

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e0dfb0cc794637d33127087327143083939f1fb4/reductions/oeis-a257315.R1.lean#L71-L109 (via LTS Wiki)
lemma step_spec {l : List ℕ} (h34 : 34 ∈ l) (hodd : Odd l.headI) (hgt1 : 1 < l.headI) :
    (∃ p, p.Prime ∧ step l = p + 32) ∧
      step l ∉ l ∧
      1 < Nat.gcd (step l) l.headI ∧
      Odd (step l) ∧
      35 ≤ step l ∧
      ∀ m : ℕ, (∃ p, p.Prime ∧ m = p + 32) → m ∉ l → 1 < Nat.gcd m l.headI → step l ≤ m := by
  let S : Set ℕ := {m : ℕ | (∃ p, p.Prime ∧ m = p + 32) ∧ m ∉ l ∧ 1 < Nat.gcd m l.headI}
  have hne : S.Nonempty := by
    let q : ℕ := l.headI.minFac
    have hq_prime : q.Prime := Nat.minFac_prime (by omega)
    have hq_dvd : q ∣ l.headI := Nat.minFac_dvd l.headI
    have hq_odd : Odd q := hodd.of_dvd_nat hq_dvd
    obtain ⟨p, hp_gt, hp_prime, hq_p32⟩ := exists_prime_add_32_dvd_gt hq_odd l.sum
    refine ⟨p + 32, ⟨p, hp_prime, rfl⟩, ?_, ?_⟩
    · intro hmem
      have hle : p + 32 ≤ l.sum := List.le_sum_of_mem hmem
      omega
    · have hq_gcd : q ∣ Nat.gcd (p + 32) l.headI := Nat.dvd_gcd hq_p32 hq_dvd
      have hgcd_pos : 0 < Nat.gcd (p + 32) l.headI :=
        Nat.pos_of_ne_zero (Nat.gcd_ne_zero_right (by omega))
      exact lt_of_lt_of_le hq_prime.one_lt (Nat.le_of_dvd hgcd_pos hq_gcd)
  have hmem : step l ∈ S := Nat.sInf_mem hne
  rcases hmem with ⟨⟨p, hp, heq⟩, hnotmem, hgcd⟩
  have hp_ne2 : p ≠ 2 := by
    rintro rfl
    rw [show 2 + 32 = 34 by norm_num] at heq
    exact hnotmem (heq ▸ h34)
  have hp_odd : Odd p := hp.odd_of_ne_two hp_ne2
  have hstep_odd : Odd (step l) := by
    rw [heq]
    obtain ⟨u, rfl⟩ := hp_odd
    exact ⟨u + 16, by ring⟩
  have hp_ge3 : 3 ≤ p := by
    have := hp.two_le
    omega
  refine ⟨⟨p, hp, heq⟩, hnotmem, hgcd, hstep_odd, by omega, ?_⟩
  intro m hm1 hm2 hm3
  exact Nat.sInf_le ⟨hm1, hm2, hm3⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e0dfb0cc794637d33127087327143083939f1fb4/reductions/oeis-a257315.R1.lean#L111-L138 (via LTS Wiki)
lemma L_head_props : ∀ k : ℕ,
    (∀ m ∈ L k, ∃ p, p.Prime ∧ m = p + 32) ∧
      (1 ≤ k → Odd (L k).headI ∧ 35 ≤ (L k).headI)
  | 0 => by
    refine ⟨?_, by omega⟩
    intro m hm
    simp only [L, List.mem_singleton] at hm
    exact ⟨2, Nat.prime_two, by omega⟩
  | 1 => by
    refine ⟨?_, ?_⟩
    · intro m hm
      simp [L] at hm
      rcases hm with rfl | rfl
      · exact ⟨3, Nat.prime_three, rfl⟩
      · exact ⟨2, Nat.prime_two, rfl⟩
    · intro _
      refine ⟨⟨17, by norm_num [L]⟩, by simp [L]⟩
  | n + 2 => by
    obtain ⟨ih_mem, ih_head⟩ := L_head_props (n + 1)
    obtain ⟨hodd_prev, hge_prev⟩ := ih_head (by omega)
    obtain ⟨hp_step, _, _, hodd_step, hge_step, _⟩ :=
      step_spec (mem_L_34 (n + 1)) hodd_prev (by omega)
    refine ⟨?_, fun _ => ⟨hodd_step, hge_step⟩⟩
    intro m hm
    simp only [L, List.mem_cons] at hm
    rcases hm with rfl | hm'
    · exact hp_step
    · exact ih_mem m hm'

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e0dfb0cc794637d33127087327143083939f1fb4/reductions/oeis-a257315.R1.lean#L140-L171 (via LTS Wiki)
lemma mem_L_iff_exists_a : ∀ k m : ℕ,
    m ∈ L k ↔ ∃ i : ℕ, 1 ≤ i ∧ i ≤ k + 1 ∧ a i = m
  | 0, m => by
    simp only [L, List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨1, le_rfl, le_rfl, rfl⟩
    · rintro ⟨i, hi1, hi2, rfl⟩
      have : i = 1 := by omega
      subst this
      rfl
  | 1, m => by
    simp [L]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨2, by omega, by omega, rfl⟩
      · exact ⟨1, by omega, by omega, rfl⟩
    · rintro ⟨i, hi1, hi2, rfl⟩
      have hi : i = 1 ∨ i = 2 := by omega
      rcases hi with rfl | rfl
      · right; rfl
      · left; rfl
  | n + 2, m => by
    simp only [L, List.mem_cons, mem_L_iff_exists_a (n + 1)]
    constructor
    · rintro (rfl | ⟨i, hi1, hi2, rfl⟩)
      · exact ⟨n + 3, by omega, by omega, rfl⟩
      · exact ⟨i, hi1, by omega, rfl⟩
    · rintro ⟨i, hi1, hi2, rfl⟩
      rcases eq_or_lt_of_le hi2 with rfl | hlt
      · left; rfl
      · right; exact ⟨i, hi1, by omega, rfl⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e0dfb0cc794637d33127087327143083939f1fb4/reductions/oeis-a257315.R1.lean#L173-L174 (via LTS Wiki)
lemma a_mem_L_self {n : ℕ} (hn : 1 ≤ n) : a n ∈ L (n - 1) :=
  (mem_L_iff_exists_a (n - 1) (a n)).mpr ⟨n, hn, by omega, rfl⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e0dfb0cc794637d33127087327143083939f1fb4/reductions/oeis-a257315.R1.lean#L176-L177 (via LTS Wiki)
lemma a_prime_sub_32 {n : ℕ} (hn : 1 ≤ n) : ∃ p, p.Prime ∧ a n = p + 32 :=
  (L_head_props (n - 1)).1 (a n) (a_mem_L_self hn)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e0dfb0cc794637d33127087327143083939f1fb4/reductions/oeis-a257315.R1.lean#L179-L180 (via LTS Wiki)
lemma a_odd_and_ge_35 {n : ℕ} (hn : 2 ≤ n) : Odd (a n) ∧ 35 ≤ a n :=
  (L_head_props (n - 1)).2 (by omega)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e0dfb0cc794637d33127087327143083939f1fb4/reductions/oeis-a257315.R1.lean#L182-L184 (via LTS Wiki)
lemma a_succ_eq_step {n : ℕ} (hn : 2 ≤ n) : a (n + 1) = step (L (n - 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  simp [a, L]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e0dfb0cc794637d33127087327143083939f1fb4/reductions/oeis-a257315.R1.lean#L186-L196 (via LTS Wiki)
lemma a_step_props {n : ℕ} (hn : 2 ≤ n) :
    a (n + 1) ∉ L (n - 1) ∧
      1 < Nat.gcd (a (n + 1)) (a n) ∧
      ∀ m : ℕ, (∃ p, p.Prime ∧ m = p + 32) → m ∉ L (n - 1) → 1 < Nat.gcd m (a n) →
        a (n + 1) ≤ m := by
  obtain ⟨hodd, hge⟩ := a_odd_and_ge_35 hn
  rw [a] at hodd hge
  obtain ⟨_, hnot, hgcd, _, _, hle⟩ :=
    step_spec (mem_L_34 (n - 1)) hodd (by omega : 1 < (L (n - 1)).headI)
  rw [← a_succ_eq_step hn] at hnot hgcd hle
  exact ⟨hnot, hgcd, hle⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e0dfb0cc794637d33127087327143083939f1fb4/reductions/oeis-a257315.R1.lean#L198-L209 (via LTS Wiki)
lemma a_ne_of_lt {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : a i ≠ a j := by
  rcases eq_or_lt_of_le (show 2 ≤ j by omega) with rfl | hj3
  · have hi1 : i = 1 := by omega
    subst hi1
    simp [a, L]
  · have hjm1 : 2 ≤ j - 1 := by omega
    obtain ⟨hnot, _, _⟩ := a_step_props hjm1
    rw [show j - 1 + 1 = j by omega] at hnot
    intro heq
    apply hnot
    rw [← heq, mem_L_iff_exists_a]
    exact ⟨i, hi, by omega, rfl⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e0dfb0cc794637d33127087327143083939f1fb4/reductions/oeis-a257315.R1.lean#L211-L216 (via LTS Wiki)
lemma a_injOn : Set.InjOn a (Set.Ici 1) := by
  intro i hi j hj heq
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact (a_ne_of_lt hi hlt heq).elim
  · rfl
  · exact (a_ne_of_lt hj hgt heq.symm).elim

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e0dfb0cc794637d33127087327143083939f1fb4/reductions/oeis-a257315.R1.lean#L218-L224 (via LTS Wiki)
lemma sub_32_injOn : Set.InjOn (fun n => a n - 32) (Set.Ici 1) := by
  intro i hi j hj heq
  dsimp only at heq
  obtain ⟨pi, _, hpi⟩ := a_prime_sub_32 hi
  obtain ⟨pj, _, hpj⟩ := a_prime_sub_32 hj
  apply a_injOn hi hj
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e0dfb0cc794637d33127087327143083939f1fb4/reductions/oeis-a257315.R1.lean#L226-L231 (via LTS Wiki)
lemma sub_32_mapsTo : Set.MapsTo (fun n => a n - 32) (Set.Ici 1) {p : ℕ | p.Prime} := by
  intro n hn
  obtain ⟨p, hp, heq⟩ := a_prime_sub_32 hn
  change (a n - 32).Prime
  rw [heq, Nat.add_sub_cancel]
  exact hp

/- Section 2: Infection / surjectivity from a single infinitely-occurring prime divisor. -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e0dfb0cc794637d33127087327143083939f1fb4/reductions/oeis-a257315.R1.lean#L235-L268 (via LTS Wiki)
lemma used_of_dvd_of_infinite {q : ℕ} (hq : q.Prime)
    (hq_inf : Set.Infinite {n : ℕ | 1 ≤ n ∧ q ∣ a n})
    {p : ℕ} (hp : p.Prime) (hq_dvd : q ∣ p + 32) :
    ∃ i : ℕ, 1 ≤ i ∧ a i = p + 32 := by
  by_contra! hnever
  let S_le : Set ℕ := {k : ℕ | 1 ≤ k ∧ a k ≤ p + 32}
  have hS_fin : S_le.Finite := by
    have himg_sub : a '' S_le ⊆ Set.Iic (p + 32) := by
      rintro _ ⟨k, hk, rfl⟩
      exact hk.2
    exact ((Set.finite_Iic (p + 32)).subset himg_sub).of_finite_image
      (a_injOn.mono fun k hk => hk.1)
  obtain ⟨B, hB⟩ := hS_fin.bddAbove
  obtain ⟨n, hn_mem, hn_gt⟩ := Set.infinite_iff_exists_gt.mp hq_inf (max 2 B)
  have hn2 : 2 ≤ n := le_trans (le_max_left 2 B) hn_gt.le
  have hnB : B < n + 1 := by
    have : B < n := lt_of_le_of_lt (le_max_right 2 B) hn_gt
    omega
  have hgt_an1 : p + 32 < a (n + 1) := by
    by_contra! hle
    have hmem_S : n + 1 ∈ S_le := ⟨by omega, hle⟩
    exact absurd (hB hmem_S) (by omega)
  obtain ⟨_, _, hmin⟩ := a_step_props hn2
  have hnotL : p + 32 ∉ L (n - 1) := by
    rw [mem_L_iff_exists_a]
    rintro ⟨i, hi1, _, heq⟩
    exact hnever i hi1 heq
  have hgcd : 1 < Nat.gcd (p + 32) (a n) := by
    have hd : q ∣ Nat.gcd (p + 32) (a n) := Nat.dvd_gcd hq_dvd hn_mem.2
    have hpos : 0 < Nat.gcd (p + 32) (a n) :=
      Nat.pos_of_ne_zero (Nat.gcd_ne_zero_left (by omega))
    exact lt_of_lt_of_le hq.one_lt (Nat.le_of_dvd hpos hd)
  have hle_an1 : a (n + 1) ≤ p + 32 := hmin (p + 32) ⟨p, hp, rfl⟩ hnotL hgcd
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e0dfb0cc794637d33127087327143083939f1fb4/reductions/oeis-a257315.R1.lean#L270-L328 (via LTS Wiki)
theorem bijOn_of_exists_prime_infinite_dvd
    (hex : ∃ r : ℕ, r.Prime ∧ Set.Infinite {n : ℕ | 1 ≤ n ∧ r ∣ a n}) :
    Set.BijOn (fun n => a n - 32) (Set.Ici 1) {p : ℕ | p.Prime} := by
  obtain ⟨r, hr_prime, hr_inf⟩ := hex
  have hr_ne2 : r ≠ 2 := by
    rintro rfl
    have hsub : {n : ℕ | 1 ≤ n ∧ 2 ∣ a n} ⊆ {1} := by
      intro n ⟨hn1, h2dvd⟩
      rcases eq_or_lt_of_le hn1 with rfl | hn2
      · simp
      · obtain ⟨hodd, _⟩ := a_odd_and_ge_35 hn2
        rw [Nat.odd_iff] at hodd
        omega
    exact hr_inf ((Set.finite_singleton 1).subset hsub)
  have hr_odd : Odd r := hr_prime.odd_of_ne_two hr_ne2
  have hall_odd_inf : ∀ q : ℕ, q.Prime → q ≠ 2 → Set.Infinite {n : ℕ | 1 ≤ n ∧ q ∣ a n} := by
    intro q hq_prime hq_ne2
    rw [Set.infinite_iff_exists_gt]
    intro B
    have hq_odd : Odd q := hq_prime.odd_of_ne_two hq_ne2
    have hqr_odd : Odd (q * r) := hq_odd.mul hr_odd
    obtain ⟨p, hp_gt, hp_prime, hqr_dvd⟩ := exists_prime_add_32_dvd_gt hqr_odd (L B).sum
    have hr_dvd : r ∣ p + 32 := dvd_of_mul_left_dvd hqr_dvd
    obtain ⟨n, hn1, han⟩ := used_of_dvd_of_infinite hr_prime hr_inf hp_prime hr_dvd
    have hn_gt : B < n := by
      by_contra! hle
      have hmemL : a n ∈ L B := (mem_L_iff_exists_a B (a n)).mpr ⟨n, hn1, by omega, rfl⟩
      have hsum_le : a n ≤ (L B).sum := List.le_sum_of_mem hmemL
      omega
    have hq_an : q ∣ a n := by
      rw [han]
      exact dvd_of_mul_right_dvd hqr_dvd
    exact ⟨n, ⟨hn1, hq_an⟩, hn_gt⟩
  refine ⟨sub_32_mapsTo, sub_32_injOn, ?_⟩
  intro p hp
  change p.Prime at hp
  by_cases hp2 : p = 2
  · subst hp2
    exact ⟨1, Set.mem_Ici.mpr le_rfl, by simp [a, L]⟩
  by_cases hp3 : p = 3
  · subst hp3
    exact ⟨2, Set.mem_Ici.mpr (by decide), by simp [a, L]⟩
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  have hp32_odd : Odd (p + 32) := by
    obtain ⟨u, rfl⟩ := hp_odd
    exact ⟨u + 16, by ring⟩
  let q : ℕ := (p + 32).minFac
  have hq_prime : q.Prime := Nat.minFac_prime (by omega)
  have hq_dvd : q ∣ p + 32 := Nat.minFac_dvd (p + 32)
  have hq_odd : Odd q := hp32_odd.of_dvd_nat hq_dvd
  have hq_ne2 : q ≠ 2 := by
    intro hq2
    rw [Nat.odd_iff, hq2] at hq_odd
    omega
  obtain ⟨n, hn1, han⟩ :=
    used_of_dvd_of_infinite hq_prime (hall_odd_inf q hq_prime hq_ne2) hp hq_dvd
  refine ⟨n, Set.mem_Ici.mpr hn1, ?_⟩
  dsimp only
  omega

/- Section 3: Two-step `minFac` escape barrier under no infinitely-occurring prime divisor. -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e0dfb0cc794637d33127087327143083939f1fb4/reductions/oeis-a257315.R1.lean#L332-L352 (via LTS Wiki)
lemma minFac_eventually_gt_of_no_infinite
    (hno : ¬ ∃ r : ℕ, r.Prime ∧ Set.Infinite {n : ℕ | 1 ≤ n ∧ r ∣ a n}) (K : ℕ) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n → K < (a n).minFac := by
  let P : Finset ℕ := (Finset.Iic K).filter Nat.Prime
  let U : Set ℕ := ⋃ r ∈ P, {n : ℕ | 1 ≤ n ∧ r ∣ a n}
  have hU_fin : U.Finite := by
    refine P.finite_toSet.biUnion fun r hr => ?_
    have hr_prime : r.Prime := (Finset.mem_filter.mp hr).2
    exact Set.not_infinite.mp fun hinf => hno ⟨r, hr_prime, hinf⟩
  obtain ⟨B, hB⟩ := hU_fin.bddAbove
  refine ⟨max 2 (B + 1), le_max_left _ _, fun n hn => ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hnB : B < n := lt_of_lt_of_le (Nat.lt_succ_self B) (le_trans (le_max_right _ _) hn)
  obtain ⟨_, hge35⟩ := a_odd_and_ge_35 hn2
  let q : ℕ := (a n).minFac
  have hq_prime : q.Prime := Nat.minFac_prime (by omega)
  have hq_dvd : q ∣ a n := Nat.minFac_dvd (a n)
  by_contra! hq_le
  have hq_P : q ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hq_le, hq_prime⟩
  have hn_U : n ∈ U := Set.mem_biUnion hq_P ⟨by omega, hq_dvd⟩
  exact absurd (hB hn_U) (by omega)

end OMA.R_oeis_a257315_R1
