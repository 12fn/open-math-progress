import Mathlib

/-!
# The phase of a positive definite sequence cannot always be removed by a rotation

For a probability measure `μ` on the unit circle let `φ(n) = ∫ zⁿ dμ`. J. Rosiński and
C. Ryll-Nardzewski (1985) asked: is there always a point `z₀` of the circle such that `|φ(n)| → 1`
implies `z₀ⁿ φ(n) → 1`? The answer is no.

* `coinMeasure`: the law of `exp(πi (±1/2! ± 1/3! ± 1/4! ± ⋯))` with independent fair signs.
* `coinMeasure_phase`: here `φ(n) = ∏_{k ≥ 2} cos(πn/k!)`, and for every `z₀` there are natural
  numbers `n_0 < n_1 < ⋯` with `|φ(n_i)| → 1` and `z₀^(n_i) φ(n_i) → -1`.
* `no_removable_phase`: the answer to the question.

The proof is direct. For `i ≥ 0` let `x_i` be the phase of `z₀ⁿ φ(n)` for `n = (i+1)!`, in turns and
computed as in `cosProd_near`. These real numbers satisfy `(i + 2) x_i = 1/2 + x_{i+1}`. By Dirichlet's
theorem and small steps, some `∑ c_i x_i` with integers `c_i` small compared with `i + 2` is near to
`1/2` modulo 1 (`phase_half`). Then `n = ∑ c_i (i+1)!` has `|φ(n)|` near 1 and `z₀ⁿ φ(n)` near -1.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory
noncomputable section
namespace RemovablePhase

/-! ## 1. Small steps add up to half a turn -/

/-- With steps of length at most `ε`, every number up to the total length is reached up to `ε`. -/
lemma walk (y : ℕ → ℝ) (L : ℕ → ℕ) {ε : ℝ} (hε : 0 ≤ ε) (hy : ∀ i, |y i| ≤ ε) (M : ℕ) :
    ∀ t : ℝ, 0 ≤ t → t ≤ ∑ i ∈ Finset.range M, (L i : ℝ) * |y i| →
      ∃ j : ℕ → ℕ, (∀ i, j i ≤ L i) ∧ |∑ i ∈ Finset.range M, (j i : ℝ) * |y i| - t| ≤ ε := by
  induction M with
  | zero =>
    intro t h0 h1
    refine ⟨fun _ => 0, fun _ => Nat.zero_le _, ?_⟩
    simp only [Finset.range_zero, Finset.sum_empty] at h1 ⊢
    rw [show t = 0 by linarith]; simpa using hε
  | succ M ih =>
    intro t h0 h1
    rw [Finset.sum_range_succ] at h1
    set T := ∑ i ∈ Finset.range M, (L i : ℝ) * |y i| with hT
    rcases le_or_gt t T with h | h
    · obtain ⟨j, hj, hs⟩ := ih t h0 h
      refine ⟨fun i => if i < M then j i else 0, fun i => ?_, ?_⟩
      · dsimp only; split_ifs
        · exact hj i
        · exact Nat.zero_le _
      · rw [Finset.sum_range_succ]
        have : ∑ i ∈ Finset.range M, ((if i < M then j i else 0 : ℕ) : ℝ) * |y i|
            = ∑ i ∈ Finset.range M, (j i : ℝ) * |y i| :=
          Finset.sum_congr rfl fun i hi => by rw [if_pos (Finset.mem_range.1 hi)]
        rw [this]; simpa using hs
    · have hpos : 0 < |y M| := by
        rcases (abs_nonneg (y M)).eq_or_lt with h' | h'
        · rw [← h'] at h1; linarith
        · exact h'
      set a := ⌊(t - T) / |y M|⌋₊ with ha
      have hq : 0 ≤ (t - T) / |y M| := div_nonneg (by linarith) hpos.le
      have h2 : (a : ℝ) * |y M| ≤ t - T := by
        rw [← le_div_iff₀ hpos]; exact Nat.floor_le hq
      have h3 : t - T < ((a : ℝ) + 1) * |y M| := by
        rw [← div_lt_iff₀ hpos]; exact Nat.lt_floor_add_one _
      have h4 : a ≤ L M := by
        rw [ha]; apply Nat.floor_le_of_le
        rw [div_le_iff₀ hpos]; linarith
      refine ⟨fun i => if i < M then L i else if i = M then a else 0, fun i => ?_, ?_⟩
      · dsimp only; split_ifs with hi hi'
        · exact le_rfl
        · rw [hi']; exact h4
        · exact Nat.zero_le _
      · rw [Finset.sum_range_succ]
        have : ∑ i ∈ Finset.range M, ((if i < M then L i else if i = M then a else 0 : ℕ) : ℝ) * |y i| = T :=
          Finset.sum_congr rfl fun i hi => by rw [if_pos (Finset.mem_range.1 hi)]
        rw [this]
        simp only [lt_irrefl, if_false, if_true]
        rw [abs_le]; have := hy M
        constructor <;> nlinarith

/-- Dirichlet: a real number has a multiple near to `1/2` modulo 1, or an odd multiple near to 0. -/
lemma dirichlet (Q : ℕ) (hQ : 0 < Q) (ξ : ℝ) :
    (∃ c : ℕ, c ≤ Q ∧ ∃ p : ℤ, |c * ξ - 1 / 2 - p| ≤ 1 / Q) ∨
    (∃ d : ℕ, 0 < d ∧ d ≤ Q ∧ Odd d ∧ ∃ p : ℤ, |d * ξ - p| ≤ 1 / Q) := by
  obtain ⟨q, h1, h2⟩ := Real.exists_rat_abs_sub_le_and_den_le ξ hQ
  have hd : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hq : (q : ℝ) = q.num / q.den := by exact_mod_cast (Rat.num_div_den q).symm
  have key : |q.den * ξ - q.num| ≤ 1 / Q := by
    have : (q.den : ℝ) * ξ - q.num = q.den * (ξ - q) := by rw [hq]; field_simp
    rw [this, abs_mul, abs_of_pos hd]
    calc (q.den : ℝ) * |ξ - q| ≤ q.den * (1 / ((Q + 1) * q.den)) := by gcongr
      _ = 1 / (Q + 1) := by field_simp
      _ ≤ 1 / Q := by gcongr; linarith
  rcases Nat.even_or_odd q.den with he | ho
  · left
    obtain ⟨c, hc⟩ := he
    have hodd : Odd q.num := by
      rw [← Int.not_even_iff_odd]; intro h
      have h3 := q.reduced
      have h4 : 2 ∣ q.num.natAbs := Int.natCast_dvd.1 (by exact_mod_cast h.two_dvd)
      have h5 : 2 ∣ q.den := ⟨c, by omega⟩
      have := Nat.dvd_gcd h4 h5
      rw [Nat.Coprime] at h3; rw [h3] at this; omega
    obtain ⟨p, hp⟩ := hodd
    refine ⟨c, by omega, p, ?_⟩
    have hc' : (q.den : ℝ) = c + c := by exact_mod_cast hc
    have hp' : (q.num : ℝ) = 2 * p + 1 := by exact_mod_cast hp
    have : (q.den : ℝ) * ξ - q.num = 2 * (c * ξ - 1 / 2 - p) := by rw [hc', hp']; ring
    rw [this, abs_mul, abs_two] at key
    have := abs_nonneg ((c : ℝ) * ξ - 1 / 2 - p)
    linarith
  · right
    exact ⟨q.den, q.den_pos, h2, ho, q.num, key⟩

/-- The arithmetic heart. If `(i + 2) x_i = 1/2 + x_{i+1}` for all `i`, then a combination
`∑ c_i x_i` with integers `c_i` that are small compared with `i + 2` is near to `1/2` modulo 1. -/
lemma phase_half (x : ℕ → ℝ) (hx : ∀ i : ℕ, ((i : ℝ) + 2) * x i = 1 / 2 + x (i + 1))
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ (S : Finset ℕ) (c : ℕ → ℤ) (δ : ℝ) (p : ℤ), 0 ≤ δ ∧ (∀ i ∈ S, |(c i : ℝ)| ≤ δ * (i + 2)) ∧
      δ * ∑ i ∈ S, |(c i : ℝ)| / (i + 2) ≤ η ∧ |∑ i ∈ S, (c i : ℝ) * x i - 1 / 2 - p| ≤ ε := by
  obtain ⟨Q, hQ⟩ := exists_nat_gt (1 / ε)
  have hQ0 : (0 : ℝ) < Q := lt_trans (by positivity) hQ
  have hQn : 0 < Q := by exact_mod_cast hQ0
  have hQε : 1 / (Q : ℝ) ≤ ε := by
    rw [div_le_iff₀ hQ0]; rw [div_lt_iff₀ hε] at hQ; linarith
  -- the size of the coefficients
  obtain ⟨δ, hδ0, hδ1, hδη⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ * (2 * Q / ε + 1) ≤ η := by
    refine ⟨min 1 (η / (2 * Q / ε + 1)), by positivity, min_le_left _ _, ?_⟩
    rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
  have hδη' : δ * δ ≤ η := by
    have : (0 : ℝ) ≤ 2 * Q / ε := by positivity
    nlinarith
  obtain ⟨K, hK⟩ := exists_nat_gt (Q / δ)
  have hK' : ∀ i : ℕ, K ≤ i → (Q : ℝ) ≤ δ * (i + 2) := by
    intro i hi
    rw [div_lt_iff₀ hδ0] at hK
    have : (K : ℝ) ≤ i := by exact_mod_cast hi
    nlinarith
  by_cases h1 : ∃ i, K ≤ i ∧ ∃ c : ℕ, c ≤ Q ∧ ∃ p : ℤ, |c * x i - 1 / 2 - p| ≤ ε
  · -- one coefficient is enough
    obtain ⟨i, hi, c, hc, p, hp⟩ := h1
    have hc' : |(((c : ℕ) : ℤ) : ℝ)| ≤ δ * (i + 2) := by
      rw [Int.cast_natCast, Nat.abs_cast]
      exact le_trans (by exact_mod_cast hc) (hK' i hi)
    refine ⟨{i}, fun _ => c, δ, p, hδ0.le, ?_, ?_, ?_⟩
    · intro k hk; rw [Finset.mem_singleton.1 hk]; exact hc'
    · rw [Finset.sum_singleton]
      refine le_trans ?_ hδη'
      gcongr
      rw [div_le_iff₀ (by positivity)]; exact hc'
    · simpa using hp
  · -- many coefficients, each giving many small steps
    have h2 : ∀ i, ∃ (d : ℕ) (p : ℤ), K ≤ i →
        0 < d ∧ d ≤ Q ∧ |d * x i - p| ≤ ε ∧ ε ≤ (i + 2) * |d * x i - p| := by
      intro i
      by_cases hi : K ≤ i
      swap
      · exact ⟨0, 0, fun h => absurd h hi⟩
      rcases dirichlet Q hQn (x i) with ⟨c, hc, p, hp⟩ | ⟨d, hd0, hd, ⟨m, hm⟩, p, hp⟩
      · exact absurd ⟨i, hi, c, hc, p, hp.trans hQε⟩ h1
      · refine ⟨d, p, fun _ => ⟨hd0, hd, hp.trans hQε, ?_⟩⟩
        by_contra hlt
        push Not at hlt
        apply h1
        refine ⟨i + 1, by omega, d, hd, (i + 2) * p - (m + 1), ?_⟩
        have hm' : (d : ℝ) = 2 * m + 1 := by exact_mod_cast hm
        have : (d : ℝ) * x (i + 1) - 1 / 2 - (((i + 2) * p - (m + 1) : ℤ) : ℝ)
            = (i + 2) * (d * x i - p) := by
          push_cast
          have h3 := hx i
          have : x (i + 1) = (i + 2) * x i - 1 / 2 := by linarith
          rw [this, hm']; ring
        rw [this, abs_mul, abs_of_pos (by positivity)]
        exact hlt.le
    choose d p hdp using h2
    set y : ℕ → ℝ := fun i => d (K + i) * x (K + i) - p (K + i) with hy
    have hle : ∀ i, K ≤ K + i := fun i => Nat.le_add_right _ _
    set L : ℕ → ℕ := fun i => ⌊δ * ((K + i : ℕ) + 2) / Q⌋₊ with hL
    have hLy : ∀ i, δ * ε / (2 * Q) ≤ L i * |y i| := by
      intro i
      obtain ⟨-, -, -, h4⟩ := hdp (K + i) (hle i)
      have h5 : 1 ≤ δ * ((K + i : ℕ) + 2) / Q := by
        rw [le_div_iff₀ hQ0, one_mul]; exact hK' _ (hle i)
      have h6 : δ * ((K + i : ℕ) + 2) / Q / 2 ≤ L i := by
        have h7 := Nat.lt_floor_add_one (δ * ((K + i : ℕ) + 2) / Q)
        have h8 : (1 : ℝ) ≤ L i := by exact_mod_cast Nat.le_floor (by simpa using h5)
        change _ < (L i : ℝ) + 1 at h7
        linarith
      calc δ * ε / (2 * Q) ≤ δ * (((K + i : ℕ) + 2) * |y i|) / (2 * Q) := by gcongr
        _ = δ * ((K + i : ℕ) + 2) / Q / 2 * |y i| := by field_simp
        _ ≤ L i * |y i| := by gcongr
    set M := ⌈Q / (δ * ε)⌉₊ with hM
    have hM1 : Q / (δ * ε) ≤ M := Nat.le_ceil _
    have hM2 : (M : ℝ) < Q / (δ * ε) + 1 := Nat.ceil_lt_add_one (by positivity)
    obtain ⟨j, hj, hs⟩ := walk y L hε.le (fun i => (hdp (K + i) (hle i)).2.2.1) M (1 / 2)
      (by norm_num) (by
        calc (1 / 2 : ℝ) = Q / (δ * ε) * (δ * ε / (2 * Q)) := by field_simp
          _ ≤ M * (δ * ε / (2 * Q)) := by gcongr
          _ = ∑ i ∈ Finset.range M, δ * ε / (2 * Q) := by simp
          _ ≤ _ := Finset.sum_le_sum fun i _ => hLy i)
    -- the sign of a step
    obtain ⟨σ, hσ⟩ : ∃ σ : ℕ → ℤ, ∀ i, |(σ i : ℝ)| = 1 ∧ (σ i : ℝ) * y i = |y i| := by
      refine ⟨fun i => if 0 ≤ y i then 1 else -1, fun i => ?_⟩
      dsimp only; split_ifs with h
      · simp [abs_of_nonneg h]
      · simp [abs_of_neg (not_le.1 h)]
    have hc : ∀ i, |((σ i * j i * d (K + i) : ℤ) : ℝ)| ≤ δ * ((K + i : ℕ) + 2) := by
      intro i
      push_cast
      rw [abs_mul, abs_mul, (hσ i).1, one_mul, Nat.abs_cast, Nat.abs_cast]
      have h3 : (j i : ℝ) ≤ δ * ((K + i : ℕ) + 2) / Q :=
        (Nat.cast_le.2 (hj i)).trans (Nat.floor_le (by positivity))
      have h4 : (d (K + i) : ℝ) ≤ Q := by exact_mod_cast (hdp (K + i) (hle i)).2.1
      calc (j i : ℝ) * d (K + i) ≤ δ * ((K + i : ℕ) + 2) / Q * Q := by gcongr
        _ = _ := by rw [div_mul_cancel₀ _ hQ0.ne']; push_cast; ring
    refine ⟨(Finset.range M).map (addLeftEmbedding K),
      fun k => σ (k - K) * j (k - K) * d k, δ, ∑ i ∈ Finset.range M, σ i * j i * p (K + i),
      hδ0.le, ?_, ?_, ?_⟩
    · intro k hk
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hk
      simpa using hc i
    · rw [Finset.sum_map]
      calc δ * _ ≤ δ * ∑ i ∈ Finset.range M, δ := by
            gcongr with i _
            rw [div_le_iff₀ (by positivity)]
            simpa using hc i
        _ = δ * (M * δ) := by simp
        _ ≤ δ * ((Q / (δ * ε) + 1) * δ) := by gcongr
        _ = δ * (Q / ε + δ) := by field_simp
        _ ≤ δ * (2 * Q / ε + 1) := by
            gcongr; linarith
        _ ≤ η := hδη
    · rw [Finset.sum_map]
      convert hs using 2
      push_cast
      rw [sub_right_comm, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [addLeftEmbedding_apply, Nat.add_sub_cancel_left]
      rw [← (hσ i).2, hy]; ring

/-! ## 2. The product of cosines -/

/-- `f(n) = cos(πn/2!) cos(πn/3!) cos(πn/4!) ⋯` -/
def cosProd (n : ℤ) : ℝ := ∏' k : ℕ, Real.cos (Real.pi * n / (k + 2).factorial)

lemma two_pow_le_factorial (j : ℕ) : (2 : ℝ) ^ j ≤ (j + 2).factorial := by
  have := Nat.factorial_mul_pow_le_factorial (m := 1) (n := j + 1)
  have h : 2 ^ j ≤ (j + 2).factorial := by
    calc 2 ^ j ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ _ := by simpa [add_comm, add_left_comm, add_assoc] using this
  exact_mod_cast h

lemma summable_inv_factorial : Summable fun k : ℕ => (1 : ℝ) / (k + 2).factorial := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
    (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
  rw [one_div_pow]
  exact one_div_le_one_div_of_le (by positivity) (two_pow_le_factorial k)

lemma hasProd_cos (n : ℤ) :
    HasProd (fun k : ℕ => Real.cos (Real.pi * n / (k + 2).factorial)) (cosProd n) := by
  have h : Summable fun k : ℕ => ‖Real.cos (Real.pi * n / (k + 2).factorial) - 1‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
      (summable_inv_factorial.mul_left ((Real.pi * n) ^ 2 / 2))
    have h1 := Real.one_sub_sq_div_two_le_cos (x := Real.pi * n / (k + 2).factorial)
    have h2 := Real.cos_le_one (Real.pi * n / (k + 2).factorial)
    have h3 : (1 : ℝ) ≤ (k + 2).factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
    rw [Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    calc _ ≤ (Real.pi * n / (k + 2).factorial) ^ 2 / 2 := by linarith
      _ = (Real.pi * n) ^ 2 / 2 * (1 / ((k + 2).factorial * (k + 2).factorial)) := by
          field_simp
      _ ≤ _ := by
          gcongr
          nlinarith
  have := (multipliable_one_add_of_summable h).hasProd
  simpa [cosProd] using this

lemma tendsto_cos (n : ℤ) : Tendsto
    (fun J => ∏ k ∈ Finset.range J, Real.cos (Real.pi * n / (k + 2).factorial)) atTop
    (𝓝 (cosProd n)) := (hasProd_cos n).tendsto_prod_nat

/-- The part of `(i+1)!/(j+2)!` that matters modulo 1. -/
def part (i j : ℕ) : ℝ := if i ≤ j then ((i + 1).factorial : ℝ) / (j + 2).factorial else 0

lemma part_nonneg (i j : ℕ) : 0 ≤ part i j := by unfold part; split_ifs <;> positivity

lemma part_le (i j : ℕ) :
    part i j ≤ 1 / (i + 2) * (if i ≤ j then (1 / 2 : ℝ) ^ (j - i) else 0) := by
  unfold part; split_ifs with h
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    have h1 : (i + 2).factorial * 2 ^ m ≤ (i + m + 2).factorial := by
      calc (i + 2).factorial * 2 ^ m ≤ (i + 2).factorial * (i + 2 + 1) ^ m := by gcongr; omega
        _ ≤ (i + 2 + m).factorial := Nat.factorial_mul_pow_le_factorial
        _ = _ := by congr 1; omega
    have h2 : ((i + 2 : ℝ) * (i + 1).factorial) * 2 ^ m ≤ (i + m + 2).factorial := by
      have : (i + 2).factorial = (i + 2) * (i + 1).factorial := Nat.factorial_succ _
      rw [this] at h1; exact_mod_cast h1
    rw [Nat.add_sub_cancel_left, one_div_pow, one_div_mul_one_div, div_le_div_iff₀ (by positivity)
      (by positivity)]
    nlinarith
  · simp

lemma part_succ (i j : ℕ) :
    ((i : ℝ) + 2) * part i j = (if j = i then 1 else 0) + part (i + 1) j := by
  have h1 : ((i + 2).factorial : ℝ) = (i + 2) * (i + 1).factorial := by
    exact_mod_cast Nat.factorial_succ (i + 1)
  unfold part
  rcases lt_trichotomy i j with h | h | h
  · rw [if_pos h.le, if_neg h.ne', if_pos (show i + 1 ≤ j from h), h1]; ring
  · subst h
    rw [if_pos le_rfl, if_pos rfl, if_neg (by omega), h1]; field_simp; simp
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; simp

/-- `(i+1)!/(j+2)!` and `part i j` differ by an integer. -/
lemma part_int (i j : ℕ) : ∃ N : ℤ, ((i + 1).factorial : ℝ) / (j + 2).factorial = part i j + N := by
  unfold part; split_ifs with h
  · exact ⟨0, by simp⟩
  · obtain ⟨N, hN⟩ := Nat.factorial_dvd_factorial (show j + 2 ≤ i + 1 by omega)
    refine ⟨N, ?_⟩
    rw [hN]; push_cast; field_simp; simp

lemma geom_col_sum (i J : ℕ) :
    ∑ j ∈ Finset.range J, (if i ≤ j then (1 / 2 : ℝ) ^ (j - i) else 0) ≤ 2 := by
  rw [← Finset.sum_filter]
  have h : (Finset.range J).filter (i ≤ ·) = Finset.Ico i J := by ext; simp; omega
  rw [h, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel_left]
  have := Summable.sum_le_tsum (Finset.range (J - i)) (fun _ _ => by positivity)
    (summable_geometric_two)
  rwa [tsum_geometric_two] at this

lemma geom_row_sum (S : Finset ℕ) (j : ℕ) :
    ∑ i ∈ S, (if i ≤ j then (1 / 2 : ℝ) ^ (j - i) else 0) ≤ 2 := by
  rw [← Finset.sum_filter]
  calc _ ≤ ∑ i ∈ Finset.range (j + 1), (1 / 2 : ℝ) ^ (j - i) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) (fun _ _ _ => by positivity)
        have := (Finset.mem_filter.1 hi).2
        exact Finset.mem_range.2 (by omega)
    _ = ∑ i ∈ Finset.range (j + 1), (1 / 2 : ℝ) ^ i := by
        have := Finset.sum_range_reflect (fun i => (1 / 2 : ℝ) ^ i) (j + 1)
        simpa using this
    _ ≤ 2 := by
        have := Summable.sum_le_tsum (Finset.range (j + 1)) (fun _ _ => by positivity)
          (summable_geometric_two)
        rwa [tsum_geometric_two] at this

lemma part_col_sum (i J : ℕ) : ∑ j ∈ Finset.range J, part i j ≤ 2 / (i + 2) := by
  calc _ ≤ ∑ j ∈ Finset.range J, 1 / ((i : ℝ) + 2) * (if i ≤ j then (1 / 2 : ℝ) ^ (j - i) else 0) :=
        Finset.sum_le_sum fun j _ => part_le i j
    _ = 1 / ((i : ℝ) + 2) * ∑ j ∈ Finset.range J, (if i ≤ j then (1 / 2 : ℝ) ^ (j - i) else 0) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ 1 / ((i : ℝ) + 2) * 2 := by gcongr; exact geom_col_sum i J
    _ = _ := by ring

lemma summable_part (i : ℕ) : Summable (part i) :=
  summable_of_sum_range_le (part_nonneg i) (part_col_sum i)

lemma tsum_part (i : ℕ) : ((i : ℝ) + 2) * ∑' j, part i j = 1 + ∑' j, part (i + 1) j := by
  rw [← tsum_mul_left]
  simp_rw [part_succ]
  rw [Summable.tsum_add _ (summable_part _), tsum_ite_eq]
  exact (hasSum_ite_eq i (1 : ℝ)).summable

/-- `cos t` and `exp(it)` change by the same sign when `πN` is added to `t`. -/
lemma cos_mul_exp (t : ℝ) (N : ℤ) :
    (Real.cos (Real.pi * (t + N)) : ℂ) * Complex.exp ((Real.pi * (t + N) : ℝ) * Complex.I)
      = Real.cos (Real.pi * t) * Complex.exp ((Real.pi * t : ℝ) * Complex.I) := by
  have h : ∀ s : ℝ, (Real.cos s : ℂ) * Complex.exp (s * Complex.I)
      = (Complex.exp (2 * s * Complex.I) + 1) / 2 := by
    intro s
    rw [Complex.ofReal_cos, Complex.cos, div_mul_eq_mul_div, add_mul, ← Complex.exp_add,
      ← Complex.exp_add]
    congr 2
    · congr 1; ring
    · rw [show -(s : ℂ) * Complex.I + s * Complex.I = 0 by ring, Complex.exp_zero]
  rw [h, h]
  congr 2
  rw [show 2 * ((Real.pi * (t + N) : ℝ) : ℂ) * Complex.I
    = 2 * ((Real.pi * t : ℝ) : ℂ) * Complex.I + N * (2 * Real.pi * Complex.I) by push_cast; ring]
  exact Complex.exp_periodic.int_mul N _

lemma one_sub_prod_le (a : ℕ → ℝ) (ha : ∀ j, |a j| ≤ 1) (J : ℕ) :
    |1 - ∏ j ∈ Finset.range J, a j| ≤ ∑ j ∈ Finset.range J, (1 - a j) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ]
    set P := ∏ j ∈ Finset.range J, a j with hP
    have h1 : |P| ≤ 1 := by
      rw [hP, Finset.abs_prod]; exact Finset.prod_le_one (fun _ _ => abs_nonneg _) fun j _ => ha j
    have h2 := (abs_le.1 (ha J)).2
    calc |1 - P * a J| = |(1 - P) + P * (1 - a J)| := by congr 1; ring
      _ ≤ |1 - P| + |P * (1 - a J)| := abs_add_le _ _
      _ ≤ _ := by
          rw [abs_mul, abs_of_nonneg (show 0 ≤ 1 - a J by linarith)]
          nlinarith

/-- For every point `z` of the circle some `zⁿ f(n)` is as near to `-1` as we like. -/
theorem cosProd_near (z : Circle) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℤ, ‖((z ^ n : Circle) : ℂ) * cosProd n + 1‖ ≤ ε := by
  obtain ⟨θ, rfl⟩ : ∃ θ : ℝ, Circle.exp θ = z := ⟨_, Circle.exp_arg z⟩
  set s : ℝ := ∑' k : ℕ, (1 : ℝ) / (k + 2).factorial with hs
  set x : ℕ → ℝ := fun i =>
    (∑' j, part i j) / 2 - (i + 1).factorial * (s / 2 - θ / (2 * Real.pi)) with hx
  have hxrec : ∀ i : ℕ, ((i : ℝ) + 2) * x i = 1 / 2 + x (i + 1) := by
    intro i
    have h1 : ((i + 1 + 1).factorial : ℝ) = (i + 2) * (i + 1).factorial := by
      exact_mod_cast Nat.factorial_succ (i + 1)
    have h2 := tsum_part i
    simp only [hx]
    rw [h1]
    linear_combination h2 / 2
  have hpi := Real.pi_pos
  obtain ⟨S, c, δ, p, hδ, hc, hη, hp⟩ := phase_half x hxrec
    (ε := ε / (4 * Real.pi)) (η := ε / (4 * Real.pi ^ 2)) (by positivity) (by positivity)
  set n : ℤ := ∑ i ∈ S, c i * (i + 1).factorial with hn
  refine ⟨n, ?_⟩
  set ρ : ℕ → ℝ := fun j => ∑ i ∈ S, c i * part i j with hρ
  -- modulo 1, `n/(j+2)!` is `ρ j`
  have hint : ∀ j, ∃ N : ℤ, (n : ℝ) / (j + 2).factorial = ρ j + N := by
    intro j
    choose N hN using fun i => part_int i j
    refine ⟨∑ i ∈ S, c i * N i, ?_⟩
    rw [hn, hρ]; push_cast
    rw [Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_div_assoc, hN]; ring
  -- the numbers `ρ j` are small, and their sum is not large
  have hρ1 : ∀ j, |ρ j| ≤ 2 * δ := by
    intro j
    calc |ρ j| ≤ ∑ i ∈ S, |c i * part i j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ S, δ * (if i ≤ j then (1 / 2 : ℝ) ^ (j - i) else 0) := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [abs_mul, abs_of_nonneg (part_nonneg i j)]
          calc _ ≤ δ * (i + 2) * (1 / (i + 2) * (if i ≤ j then (1 / 2 : ℝ) ^ (j - i) else 0)) :=
                mul_le_mul (hc i hi) (part_le i j) (part_nonneg i j) (by positivity)
            _ = _ := by field_simp
      _ = δ * ∑ i ∈ S, (if i ≤ j then (1 / 2 : ℝ) ^ (j - i) else 0) := (Finset.mul_sum _ _ _).symm
      _ ≤ δ * 2 := by gcongr; exact geom_row_sum S j
      _ = _ := by ring
  have hρ2 : ∀ J, ∑ j ∈ Finset.range J, |ρ j| ≤ 2 * ∑ i ∈ S, |(c i : ℝ)| / (i + 2) := by
    intro J
    calc _ ≤ ∑ j ∈ Finset.range J, ∑ i ∈ S, |(c i : ℝ)| * part i j := by
          refine Finset.sum_le_sum fun j _ => (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
          exact Finset.sum_congr rfl fun i _ => by rw [abs_mul, abs_of_nonneg (part_nonneg i j)]
      _ = ∑ i ∈ S, |(c i : ℝ)| * ∑ j ∈ Finset.range J, part i j := by
          rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
      _ ≤ ∑ i ∈ S, |(c i : ℝ)| * (2 / (i + 2)) := by gcongr with i _; exact part_col_sum i J
      _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have hF : ∀ J, |1 - ∏ j ∈ Finset.range J, Real.cos (Real.pi * ρ j)| ≤ ε / 2 := by
    intro J
    refine (one_sub_prod_le _ (fun j => Real.abs_cos_le_one _) J).trans ?_
    calc _ ≤ ∑ j ∈ Finset.range J, Real.pi ^ 2 * δ * |ρ j| := by
          refine Finset.sum_le_sum fun j _ => ?_
          have h1 := Real.one_sub_sq_div_two_le_cos (x := Real.pi * ρ j)
          have h2 : ρ j ^ 2 ≤ 2 * δ * |ρ j| := by
            rw [← sq_abs, sq]; exact mul_le_mul_of_nonneg_right (hρ1 j) (abs_nonneg _)
          have h3 : 0 ≤ Real.pi ^ 2 := by positivity
          nlinarith
      _ = Real.pi ^ 2 * δ * ∑ j ∈ Finset.range J, |ρ j| := (Finset.mul_sum _ _ _).symm
      _ ≤ Real.pi ^ 2 * δ * (2 * ∑ i ∈ S, |(c i : ℝ)| / (i + 2)) := by gcongr; exact hρ2 J
      _ = 2 * Real.pi ^ 2 * (δ * ∑ i ∈ S, |(c i : ℝ)| / (i + 2)) := by ring
      _ ≤ 2 * Real.pi ^ 2 * (ε / (4 * Real.pi ^ 2)) := by gcongr
      _ = ε / 2 := by field_simp; ring
  -- the limit
  set R : ℝ := ∑ i ∈ S, c i * ∑' j, part i j with hR
  have hRlim : Tendsto (fun J => ∑ j ∈ Finset.range J, ρ j) atTop (𝓝 R) := by
    refine HasSum.tendsto_sum_nat ?_
    exact hasSum_sum fun i _ => (summable_part i).hasSum.mul_left _
  have hslim : Tendsto (fun J => ∑ j ∈ Finset.range J, (n : ℝ) / (j + 2).factorial) atTop
      (𝓝 (n * s)) := by
    refine HasSum.tendsto_sum_nat ?_
    have h := summable_inv_factorial.hasSum.mul_left (n : ℝ)
    simp only [mul_one_div] at h
    exact h
  have hexp : ∀ {u : ℕ → ℝ} {a : ℝ}, Tendsto u atTop (𝓝 a) →
      Tendsto (fun J => Complex.exp ((Real.pi * u J : ℝ) * Complex.I)) atTop
        (𝓝 (Complex.exp ((Real.pi * a : ℝ) * Complex.I))) := by
    intro u a hu
    have : Continuous fun t : ℝ => Complex.exp ((Real.pi * t : ℝ) * Complex.I) := by fun_prop
    exact (this.tendsto a).comp hu
  have hfin : ∀ J, ((∏ j ∈ Finset.range J, Real.cos (Real.pi * n / (j + 2).factorial) : ℝ) : ℂ)
      * Complex.exp ((Real.pi * ∑ j ∈ Finset.range J, (n : ℝ) / (j + 2).factorial : ℝ) * Complex.I)
      = ((∏ j ∈ Finset.range J, Real.cos (Real.pi * ρ j) : ℝ) : ℂ)
      * Complex.exp ((Real.pi * ∑ j ∈ Finset.range J, ρ j : ℝ) * Complex.I) := by
    intro J
    simp only [Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum,
      Complex.ofReal_prod]
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    obtain ⟨N, hN⟩ := hint j
    rw [mul_div_assoc, hN]
    exact cos_mul_exp _ _
  set F : ℂ := cosProd n * Complex.exp ((Real.pi * (n * s) : ℝ) * Complex.I)
    * Complex.exp (-((Real.pi * R : ℝ) * Complex.I)) with hFdef
  have hFlim : Tendsto (fun J => ((∏ j ∈ Finset.range J, Real.cos (Real.pi * ρ j) : ℝ) : ℂ)) atTop
      (𝓝 F) := by
    have h1 := ((Complex.continuous_ofReal.tendsto _).comp (tendsto_cos n)).mul (hexp hslim)
    have h2 := (hexp hRlim).inv₀ (Complex.exp_ne_zero _)
    have h3 := h1.mul h2
    rw [← Complex.exp_neg] at h3
    refine h3.congr fun J => ?_
    simp only [Function.comp_apply]
    rw [hfin J, mul_inv_cancel_right₀ (Complex.exp_ne_zero _)]
  have hF1 : ‖1 - F‖ ≤ ε / 2 := by
    refine le_of_tendsto ((tendsto_const_nhds.sub hFlim).norm) (Eventually.of_forall fun J => ?_)
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real]
    exact hF J
  -- the phase
  set r : ℝ := ∑ i ∈ S, (c i : ℝ) * x i - 1 / 2 - p with hr
  have hphase : (n : ℝ) * θ = 2 * Real.pi * r + Real.pi + p * (2 * Real.pi)
      + Real.pi * (n * s) - Real.pi * R := by
    have : ∑ i ∈ S, (c i : ℝ) * x i = R / 2 - n * (s / 2 - θ / (2 * Real.pi)) := by
      rw [hR, hn]; push_cast
      rw [Finset.sum_div, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp only [hx]; ring
    rw [hr, this]; field_simp; ring
  have hval : (((Circle.exp θ) ^ n : Circle) : ℂ) * cosProd n
      = -(Complex.exp ((2 * Real.pi * r : ℝ) * Complex.I) * F) := by
    have h1 : (((Circle.exp θ) ^ n : Circle) : ℂ)
        = -(Complex.exp ((2 * Real.pi * r : ℝ) * Complex.I)
          * (Complex.exp ((Real.pi * (n * s) : ℝ) * Complex.I)
          * Complex.exp (-((Real.pi * R : ℝ) * Complex.I)))) := by
      rw [Circle.coe_zpow, Circle.coe_exp, ← Complex.exp_int_mul,
        show (n : ℂ) * (θ * Complex.I) = ((n * θ : ℝ) : ℂ) * Complex.I by push_cast; ring, hphase,
        ← Complex.exp_add, ← Complex.exp_add, ← neg_one_mul, ← Complex.exp_pi_mul_I,
        ← Complex.exp_add]
      refine Eq.trans ?_ (Complex.exp_periodic.int_mul p _)
      congr 1
      push_cast; ring
    rw [h1, hFdef]; ring
  rw [hval]
  have h1 : ‖Complex.exp ((2 * Real.pi * r : ℝ) * Complex.I) - 1‖ ≤ ε / 2 := by
    have h2 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * r)
    rw [mul_comm] at h2
    refine h2.trans ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
    calc 2 * Real.pi * |r| ≤ 2 * Real.pi * (ε / (4 * Real.pi)) := by gcongr
      _ = ε / 2 := by field_simp; ring
  calc _ = ‖Complex.exp ((2 * Real.pi * r : ℝ) * Complex.I) * (1 - F)
        - (Complex.exp ((2 * Real.pi * r : ℝ) * Complex.I) - 1)‖ := by congr 1; ring
    _ ≤ _ := norm_sub_le _ _
    _ ≤ ε / 2 + ε / 2 := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]; exact add_le_add hF1 h1
    _ = ε := by ring

lemma cosProd_zero : cosProd 0 = 1 := by simp [cosProd]

lemma cosProd_neg (n : ℤ) : cosProd (-n) = cosProd n := by
  unfold cosProd
  refine tprod_congr fun k => ?_
  rw [← Real.cos_neg]; congr 1; push_cast; ring

/-- Only `n = 0` gives the modulus 1. -/
lemma abs_cosProd_lt_one {n : ℤ} (hn : n ≠ 0) : |cosProd n| < 1 := by
  set k := n.natAbs with hk
  have h0 : 0 < k := Int.natAbs_pos.2 hn
  have h1 : k < (k + 2).factorial := lt_of_lt_of_le (by omega) (Nat.self_le_factorial (k + 2))
  have h2 : |Real.cos (Real.pi * n / (k + 2).factorial)| < 1 := by
    have h3 : |(n : ℝ)| = k := by rw [hk, Nat.cast_natAbs]; simp
    have hf : (0 : ℝ) < (k + 2).factorial := by positivity
    have h4 : Real.cos (Real.pi * n / (k + 2).factorial)
        = Real.cos (Real.pi * (k / (k + 2).factorial)) := by
      rw [← Real.cos_abs, abs_div, abs_mul, abs_of_pos Real.pi_pos, h3, abs_of_pos hf,
        mul_div_assoc]
    have h5 : (0 : ℝ) < k / (k + 2).factorial := by positivity
    have h6 : (k : ℝ) / (k + 2).factorial < 1 := by
      rw [div_lt_one hf]; exact_mod_cast h1
    have hpi := Real.pi_pos
    have h7 : 0 < Real.sin (Real.pi * (k / (k + 2).factorial)) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
    rw [h4, ← sq_lt_one_iff_abs_lt_one]
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi * ((k : ℝ) / (k + 2).factorial))]
  refine lt_of_le_of_lt ?_ h2
  refine le_of_tendsto (tendsto_cos n).abs ?_
  filter_upwards [eventually_gt_atTop k] with J hJ
  rw [Finset.abs_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_range.2 hJ)]
  exact mul_le_of_le_one_right (abs_nonneg _)
    (Finset.prod_le_one (fun _ _ => abs_nonneg _) fun _ _ => Real.abs_cos_le_one _)

/-- For every `z` on the circle there are natural numbers `n_0 < n_1 < ⋯` with `|f(n_i)| → 1` and
`z^(n_i) f(n_i) → -1`. -/
theorem cosProd_tendsto (z : Circle) : ∃ n : ℕ → ℕ, StrictMono n ∧
    Tendsto (fun i => |cosProd (n i)|) atTop (𝓝 1) ∧
    Tendsto (fun i => ((z ^ (n i) : Circle) : ℂ) * cosProd (n i)) atTop (𝓝 (-1)) := by
  -- natural numbers instead of integers
  have h1 : ∀ i : ℕ, ∃ n : ℕ, ‖((z ^ n : Circle) : ℂ) * cosProd n + 1‖ ≤ 1 / ((i : ℝ) + 1) := by
    intro i
    obtain ⟨m, hm⟩ := cosProd_near z (ε := 1 / ((i : ℝ) + 1)) (by positivity)
    refine ⟨m.natAbs, ?_⟩
    obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg m
    · rw [Int.natAbs_natCast]; rwa [zpow_natCast] at hm
    · rw [Int.natAbs_neg, Int.natAbs_natCast]
      rw [cosProd_neg, ← Complex.norm_conj] at hm
      simpa [← Circle.coe_inv_eq_conj] using hm
  choose n hn using h1
  have h2 : Tendsto (fun i => ((z ^ (n i) : Circle) : ℂ) * cosProd (n i)) atTop (𝓝 (-1)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [sub_neg_eq_add]; exact hn i
  have h3 : Tendsto (fun i => |cosProd (n i)|) atTop (𝓝 1) := by
    have h := h2.norm
    simp only [norm_mul, Circle.norm_coe, one_mul, Complex.norm_real, Real.norm_eq_abs, norm_neg,
      norm_one] at h
    exact h
  have h4 : Tendsto n atTop atTop := by
    have h5 : ∀ m : ℕ, ∀ᶠ i in atTop, n i ≠ m := by
      intro m
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · have h6 := h2.eventually_ne (show (-1 : ℂ) ≠ 1 by norm_num)
        filter_upwards [h6] with i hi h
        apply hi; rw [h]; simp [cosProd_zero]
      · have h6 := h3.eventually_ne (abs_cosProd_lt_one (n := m) (by omega)).ne'
        filter_upwards [h6] with i hi h
        apply hi; rw [h]
    refine tendsto_atTop.2 fun N => ?_
    have h7 : ∀ᶠ i in atTop, ∀ m ∈ Finset.range N, n i ≠ m :=
      (Filter.eventually_all_finset _).2 fun m _ => h5 m
    filter_upwards [h7] with i hi
    by_contra hlt
    exact hi (n i) (Finset.mem_range.2 (by omega)) rfl
  obtain ⟨φ, hφ, hφ'⟩ := strictMono_subseq_of_tendsto_atTop h4
  exact ⟨n ∘ φ, hφ', h3.comp hφ.tendsto_atTop, h2.comp hφ.tendsto_atTop⟩

/-! ## 3. The measure -/

/-- Mathlib has no σ-algebra on `Circle` yet: we take the Borel sets. -/
instance : MeasurableSpace Circle := borel Circle

instance : BorelSpace Circle := ⟨rfl⟩

/-- A fair coin. -/
def coin : Measure Bool := (2⁻¹ : ENNReal) • Measure.dirac true + (2⁻¹ : ENNReal) • Measure.dirac false

instance : IsProbabilityMeasure coin := ⟨by simp [coin, ENNReal.inv_two_add_inv_two]⟩

/-- The value of the coin: `1` or `-1`. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

/-- The random series `±1/2! ± 1/3! ± 1/4! ± ⋯`. -/
def series (ω : ℕ → Bool) : ℝ := ∑' k : ℕ, sgn (ω k) / (k + 2).factorial

/-- The law of `exp(πi (±1/2! ± 1/3! ± 1/4! ± ⋯))`, where the signs are independent and fair. -/
def coinMeasure : Measure Circle :=
  (Measure.infinitePi fun _ : ℕ => coin).map fun ω => Circle.exp (Real.pi * series ω)

lemma abs_sgn (b : Bool) : |sgn b| = 1 := by cases b <;> simp [sgn]

lemma norm_term (ω : ℕ → Bool) (k : ℕ) :
    ‖sgn (ω k) / ((k + 2).factorial : ℝ)‖ ≤ 1 / (k + 2).factorial := by
  rw [Real.norm_eq_abs, abs_div, abs_sgn, Nat.abs_cast]

lemma continuous_series : Continuous series := by
  refine continuous_tsum (fun k => ?_) summable_inv_factorial fun k ω => norm_term ω k
  exact ((continuous_of_discreteTopology (f := sgn)).comp (continuous_apply k)).div_const _

lemma measurable_point : Measurable fun ω => Circle.exp (Real.pi * series ω) :=
  (Circle.exp.continuous.comp (continuous_const.mul continuous_series)).measurable

instance : IsProbabilityMeasure coinMeasure :=
  Measure.isProbabilityMeasure_map measurable_point.aemeasurable

lemma integral_coin (t : ℝ) :
    ∫ b, Complex.exp ((t * sgn b : ℝ) * Complex.I) ∂coin = Real.cos t := by
  have h (b : Bool) : IsFiniteMeasure ((2⁻¹ : ENNReal) • Measure.dirac b) :=
    Measure.smul_finite _ (by simp)
  rw [coin, integral_add_measure (Integrable.of_finite) (Integrable.of_finite),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    Complex.ofReal_cos, Complex.cos]
  simp [sgn]
  ring

lemma integral_coins (n : ℤ) (J : ℕ) :
    ∫ ω, ∏ k ∈ Finset.range J, Complex.exp ((Real.pi * n / (k + 2).factorial * sgn (ω k) : ℝ)
      * Complex.I) ∂(Measure.infinitePi fun _ : ℕ => coin)
      = ((∏ k ∈ Finset.range J, Real.cos (Real.pi * n / (k + 2).factorial) : ℝ) : ℂ) := by
  let g : (k : Finset.range J) → Bool → ℂ := fun k b =>
    Complex.exp ((Real.pi * n / ((k : ℕ) + 2).factorial * sgn b : ℝ) * Complex.I)
  have h := integral_restrict_infinitePi (μ := fun _ : ℕ => coin) (s := Finset.range J)
    (f := fun y => ∏ k, g k (y k)) (Measurable.of_discrete.aestronglyMeasurable)
  rw [integral_fintype_prod_eq_prod] at h
  simp only [g, integral_coin, Finset.restrict] at h
  rw [Complex.ofReal_prod, ← Finset.prod_coe_sort (Finset.range J), ← h]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  exact (Finset.prod_coe_sort (Finset.range J) fun k => Complex.exp
    ((Real.pi * n / (k + 2).factorial * sgn (ω k) : ℝ) * Complex.I)).symm

/-- The Fourier coefficients of the measure are the products of cosines. -/
theorem integral_coinMeasure (n : ℤ) :
    ∫ z : Circle, ((z ^ n : Circle) : ℂ) ∂coinMeasure = cosProd n := by
  have hc : Continuous fun z : Circle => ((z ^ n : Circle) : ℂ) :=
    continuous_subtype_val.comp (continuous_zpow n)
  rw [coinMeasure, integral_map measurable_point.aemeasurable hc.aestronglyMeasurable]
  have hlim : Tendsto (fun J : ℕ => ∫ ω, ∏ k ∈ Finset.range J,
      Complex.exp ((Real.pi * n / (k + 2).factorial * sgn (ω k) : ℝ) * Complex.I)
      ∂(Measure.infinitePi fun _ : ℕ => coin)) atTop
      (𝓝 (∫ ω, (((Circle.exp (Real.pi * series ω)) ^ n : Circle) : ℂ)
        ∂(Measure.infinitePi fun _ : ℕ => coin))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun J => ?_)
      (integrable_const _) (fun J => Eventually.of_forall fun ω => ?_)
      (Eventually.of_forall fun ω => ?_)
    · refine Continuous.aestronglyMeasurable ?_
      have hs : Continuous sgn := continuous_of_discreteTopology
      fun_prop
    · rw [norm_prod]
      exact Finset.prod_le_one (fun _ _ => norm_nonneg _) fun _ _ =>
        (Complex.norm_exp_ofReal_mul_I _).le
    · have h1 : HasSum (fun k : ℕ => sgn (ω k) / (k + 2).factorial) (series ω) :=
        (Summable.of_norm_bounded summable_inv_factorial (norm_term ω)).hasSum
      have h2 := h1.tendsto_sum_nat
      have h3 : Continuous fun t : ℝ => Complex.exp ((Real.pi * n * t : ℝ) * Complex.I) := by
        fun_prop
      have h4 : (((Circle.exp (Real.pi * series ω)) ^ n : Circle) : ℂ)
          = Complex.exp ((Real.pi * n * series ω : ℝ) * Complex.I) := by
        rw [Circle.coe_zpow, Circle.coe_exp, ← Complex.exp_int_mul]
        congr 1; push_cast; ring
      rw [h4]
      refine ((h3.tendsto _).comp h2).congr fun J => ?_
      simp only [Function.comp_apply]
      rw [← Complex.exp_sum, ← Finset.sum_mul, ← Complex.ofReal_sum, Finset.mul_sum]
      congr 4 with k
      ring
  refine tendsto_nhds_unique hlim ?_
  simp_rw [integral_coins]
  exact (Complex.continuous_ofReal.tendsto _).comp (tendsto_cos n)

/-! ## 4. The answer -/

/-- **The example.** `coinMeasure` is a probability measure on the circle, its Fourier coefficients
are `f(n) = ∏_{k ≥ 2} cos(πn/k!)`, and for every `z₀` on the circle there are natural numbers
`n_0 < n_1 < ⋯` with `|f(n_i)| → 1` and `z₀^(n_i) f(n_i) → -1`. -/
theorem coinMeasure_phase :
    IsProbabilityMeasure coinMeasure ∧
    (∀ n : ℤ, ∫ z : Circle, ((z ^ n : Circle) : ℂ) ∂coinMeasure
      = ((∏' k : ℕ, Real.cos (Real.pi * n / (k + 2).factorial) : ℝ) : ℂ)) ∧
    ∀ z₀ : Circle, ∃ n : ℕ → ℕ, StrictMono n ∧
      Tendsto (fun i => ‖∫ z : Circle, ((z ^ (n i) : Circle) : ℂ) ∂coinMeasure‖) atTop (𝓝 1) ∧
      Tendsto (fun i => ((z₀ ^ (n i) : Circle) : ℂ)
        * ∫ z : Circle, ((z ^ (n i) : Circle) : ℂ) ∂coinMeasure) atTop (𝓝 (-1)) := by
  refine ⟨inferInstance, integral_coinMeasure, fun z₀ => ?_⟩
  obtain ⟨n, h1, h2, h3⟩ := cosProd_tendsto z₀
  have h : ∀ i, ∫ z : Circle, ((z ^ (n i) : Circle) : ℂ) ∂coinMeasure = cosProd (n i) := by
    intro i; simpa using integral_coinMeasure (n i)
  refine ⟨n, h1, ?_, ?_⟩
  · simp only [h, Complex.norm_real, Real.norm_eq_abs]; exact h2
  · simp only [h]; exact h3

/-- **The answer to the question of Rosiński and Ryll-Nardzewski for the integers is no.** There is
a probability measure `μ` on the circle such that no `z₀` on the circle has the property: whenever
`|φ(n_i)| → 1` for integers `n_i`, then `z₀^(n_i) φ(n_i) → 1`. Here `φ(n) = ∫ zⁿ dμ`. -/
theorem no_removable_phase :
    ∃ μ : Measure Circle, IsProbabilityMeasure μ ∧
      ¬ ∃ z₀ : Circle, ∀ n : ℕ → ℤ,
        Tendsto (fun i => ‖∫ z : Circle, ((z ^ (n i) : Circle) : ℂ) ∂μ‖) atTop (𝓝 1) →
        Tendsto (fun i => ((z₀ ^ (n i) : Circle) : ℂ)
          * ∫ z : Circle, ((z ^ (n i) : Circle) : ℂ) ∂μ) atTop (𝓝 1) := by
  refine ⟨coinMeasure, inferInstance, ?_⟩
  rintro ⟨z₀, hz⟩
  obtain ⟨n, -, h2, h3⟩ := coinMeasure_phase.2.2 z₀
  have h4 := hz (fun i => (n i : ℤ)) (by simpa only [zpow_natCast] using h2)
  simp only [zpow_natCast] at h4
  have := tendsto_nhds_unique h4 h3
  norm_num at this

end RemovablePhase

#print axioms RemovablePhase.cosProd_near
#print axioms RemovablePhase.coinMeasure_phase
#print axioms RemovablePhase.no_removable_phase
