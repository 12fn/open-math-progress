import OMAStatements.S_oeis_a175799
import Certificate

open Polynomial
open scoped Polynomial
namespace PiPrefix
open OMA.S_oeis_a175799

noncomputable def integerPrefix (n : ℕ) : ℤ[X] :=
  ∑ k ∈ Finset.range (n + 1), C (d k : ℤ) * X ^ k

theorem integerPrefix_map (n : ℕ) : (integerPrefix n).map (algebraMap ℤ ℚ) = P n := by
  simp [integerPrefix, P, Polynomial.map_sum]

theorem integerPrefix_coeff (n k : ℕ) :
    (integerPrefix n).coeff k = if k ≤ n then (d k : ℤ) else 0 := by
  simp [integerPrefix, finsetSum_coeff]

theorem decimal_zero : d 0 = 3 := by
  have h : ⌊Real.pi⌋₊ = 3 := (Nat.floor_eq_iff Real.pi_pos.le).mpr
    ⟨Real.pi_gt_three.le, by norm_num; exact Real.pi_lt_four⟩
  simp [d, h]

theorem decimal_one : d 1 = 1 := by
  have h : ⌊Real.pi * 10⌋₊ = 31 := (Nat.floor_eq_iff (by positivity)).mpr (by
    constructor <;> norm_num <;> linarith [Real.pi_gt_d2, Real.pi_lt_d2])
  simp [d, h]

theorem integerPrefix_ne_zero (n : ℕ) : integerPrefix n ≠ 0 := by
  intro h
  have h0 := congrArg (fun f : ℤ[X] => f.coeff 0) h
  simp [integerPrefix_coeff, decimal_zero] at h0

theorem integerPrefix_coeff_bound (n k : ℕ) : |(integerPrefix n).coeff k| ≤ 9 := by
  rw [integerPrefix_coeff]
  split_ifs
  · have hd : d k < 10 := Nat.mod_lt _ (by decide)
    rw [abs_of_nonneg (by positivity)]; omega
  · norm_num

theorem integerPrefix_linear (n : ℕ) (hn : 1 ≤ n) :
    (integerPrefix n).derivative.eval 0 = 1 := by
  simp [← coeff_zero_eq_eval_zero, coeff_derivative, integerPrefix_coeff, hn, decimal_one]

theorem decimal_from_floor {k N v : ℕ} (hk : k ≤ N) (hv : ⌊Real.pi * 10 ^ N⌋₊ = v) :
    d k = v / 10 ^ (N - k) % 10 := by
  have he : Real.pi * 10 ^ k = Real.pi * 10 ^ N / ((10 ^ (N-k) : ℕ) : ℝ) := by
    apply (eq_div_iff (by positivity)).mpr
    push_cast
    rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hk]
  rw [d, he, Nat.floor_div_natCast, hv]

theorem prefix_separable_of_gcd (n b : ℕ) (hb : 11 ≤ b)
    (h : let F := integerPrefix n
         let g := Int.gcd (F.eval (b : ℤ)) (F.derivative.eval (b : ℤ))
         0 < g ∧ g ≤ b - 10) : (P n).Separable := by
  rw [← integerPrefix_map]
  exact separable_of_small_gcd (integerPrefix_ne_zero n) (integerPrefix_coeff_bound n) hb h.1 h.2

theorem prefix_separable_iff_coprime_value (n : ℕ) (hn : 1 ≤ n) :
    (P n).Separable ↔ ∃ b : ℕ, 11 ≤ b ∧
      Int.gcd ((integerPrefix n).eval (b : ℤ)) ((integerPrefix n).derivative.eval (b : ℤ)) = 1 := by
  let F := integerPrefix n
  have hlin : F.derivative.eval 0 = 1 := integerPrefix_linear n hn
  have hdeg : F.natDegree ≠ 0 := by
    intro h
    rw [eq_C_of_natDegree_eq_zero h, derivative_C, eval_zero] at hlin
    contradiction
  constructor
  · intro h
    rw [← integerPrefix_map] at h
    let R := F.resultant F.derivative
    have hr : R ≠ 0 := resultant_ne_zero_of_separable h
    refine ⟨11 * R.natAbs, by have := Int.natAbs_pos.mpr hr; omega, ?_⟩
    apply coprime_at_resultant_multiples hdeg hlin
    change R ∣ ((11 * R.natAbs : ℕ) : ℤ)
    push_cast
    exact dvd_mul_of_dvd_right (by simpa using Int.dvd_natAbs_self (a := R)) _
  · rintro ⟨b, hb, h⟩
    apply prefix_separable_of_gcd n b hb
    dsimp only
    rw [h]
    omega

end PiPrefix
