import Mathlib

open intervalIntegral
namespace PiPrefix

noncomputable def integrand (q k : ℕ) (t : ℝ) : ℝ := t ^ (2*k) / (1 + (t/q)^2)
noncomputable def moment (q k : ℕ) : ℝ := ∫ t in (0:ℝ)..1, integrand q k t

theorem integrand_cont (q k : ℕ) : Continuous (integrand q k) := by
  unfold integrand
  apply Continuous.div
  · fun_prop
  · fun_prop
  · intro t; positivity

theorem moment_bounds (q k : ℕ) : 0 ≤ moment q k ∧ moment q k ≤ 1 := by
  refine ⟨integral_nonneg (by norm_num) (fun t ht => ?_), ?_⟩
  · dsimp [integrand]; have := ht.1; positivity
  · unfold moment
    calc
      _ ≤ ∫ _ in (0:ℝ)..1, (1:ℝ) := by
        apply integral_mono_on (by norm_num) (integrand_cont q k |>.intervalIntegrable ..)
          (continuous_const.intervalIntegrable ..)
        intro t ht
        unfold integrand
        apply (div_le_iff₀ (by positivity)).mpr
        have ht' : t ^ (2*k) ≤ 1 := pow_le_one₀ ht.1 ht.2
        nlinarith [sq_nonneg (t / q)]
      _ = _ := by simp

theorem moment_step (q k : ℕ) (hq : 0 < q) :
    moment q k + moment q (k+1) / (q : ℝ)^2 = 1 / ((2*k+1 : ℕ) : ℝ) := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  simp only [moment, ← integral_div]
  rw [← integral_add ((integrand_cont q k).intervalIntegrable ..)
    (((integrand_cont q (k+1)).div_const _).intervalIntegrable ..)]
  calc
    _ = ∫ t in (0:ℝ)..1, t ^ (2*k) := by
      apply integral_congr
      intro t _
      dsimp [integrand]
      rw [show 2*(k+1)=2*k+2 by omega, pow_add]
      have h : 1 + (t / q)^2 ≠ 0 := by positivity
      field_simp
    _ = _ := by rw [integral_pow]; simp

theorem moment_zero (q : ℕ) (hq : 0 < q) :
    moment q 0 / q = Real.arctan ((q : ℝ)⁻¹) := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  simp only [moment, ← integral_div, integrand, Nat.mul_zero, pow_zero]
  calc
    _ = Real.arctan (1 / (q : ℝ)) - Real.arctan (0 / (q : ℝ)) := by
      apply integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => Real.arctan (x / q))
      · intro t _
        have h := (Real.hasDerivAt_arctan (t / q)).comp t ((hasDerivAt_id t).div_const (q : ℝ))
        simpa [Function.comp_def, one_div, div_eq_mul_inv] using h
      · apply Continuous.intervalIntegrable
        apply Continuous.div_const
        apply Continuous.div
        · fun_prop
        · fun_prop
        · intro t; positivity
    _ = _ := by simp [one_div]

def Encloses (u : ℤ × ℤ) (x : ℝ) : Prop := (u.1 : ℝ) ≤ x ∧ x ≤ (u.2 : ℝ)

theorem quotient_window (a : ℤ) (m : ℕ) :
    ((a / (m : ℤ) : ℤ) : ℝ) ≤ (a : ℝ) / m ∧
      (a : ℝ) / m ≤ ((a / (m : ℤ) : ℤ) : ℝ) + 1 := by
  have hf : ⌊(a : ℝ) / m⌋ = a / (m : ℤ) := by simp [Int.floor_div_natCast]
  rw [← hf]
  exact ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩

def tighten (q D k : ℕ) (u : ℤ × ℤ) : ℤ × ℤ :=
  let a := (D : ℤ) / ((2*k+1 : ℕ) : ℤ)
  let s := ((q^2 : ℕ) : ℤ)
  (a - u.2 / s - 1, a + 1 - u.1 / s)

theorem tighten_correct {q : ℕ} (hq : 0 < q) (D k : ℕ) (u : ℤ × ℤ)
    (hu : Encloses u (D * moment q (k+1))) :
    Encloses (tighten q D k u) (D * moment q k) := by
  obtain ⟨hl, hh⟩ := hu
  have hD := quotient_window (D : ℤ) (2*k+1)
  have hu' := (quotient_window u.2 (q^2)).2
  have hl' := (quotient_window u.1 (q^2)).1
  have hd : (0:ℝ) ≤ (q : ℝ)^2 := by positivity
  have hm := congrArg (fun x : ℝ => (D : ℝ)*x) (moment_step q k hq)
  simp only [mul_add, mul_div_assoc', mul_one] at hm
  have hhi := div_le_div_of_nonneg_right hh hd
  have hlo := div_le_div_of_nonneg_right hl hd
  simp only [Nat.cast_pow] at hu' hl'
  dsimp [Encloses, tighten]
  simp only [Int.cast_sub, Int.cast_add, Int.cast_one]
  push_cast at hD hm
  constructor <;> linarith [hD.1, hD.2]

def descend (q D : ℕ) : ℕ → ℤ × ℤ → ℤ × ℤ
  | 0, u => u
  | k+1, u => descend q D k (tighten q D k u)

theorem descend_correct {q : ℕ} (hq : 0 < q) (D k : ℕ) (u : ℤ × ℤ)
    (hu : Encloses u (D * moment q k)) : Encloses (descend q D k u) (D * moment q 0) := by
  induction k generalizing u with
  | zero => exact hu
  | succ k ih => exact ih _ (tighten_correct hq D k u hu)

def arctanBox (q D k : ℕ) : ℤ × ℤ :=
  let u := descend q D k (0, D)
  (u.1 / (q : ℤ), u.2 / (q : ℤ) + 1)

theorem arctanBox_correct {q : ℕ} (hq : 0 < q) (D k : ℕ) :
    Encloses (arctanBox q D k) (D * Real.arctan (q : ℝ)⁻¹) := by
  let u := descend q D k (0,D)
  have h : Encloses u (D * moment q 0) := by
    apply descend_correct hq D k
    obtain ⟨hk0, hk1⟩ := moment_bounds q k
    constructor <;> dsimp <;> push_cast <;> nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) D) hk0,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) D) (sub_nonneg.mpr hk1)]
  rw [← moment_zero q hq, ← mul_div_assoc]
  have hq' : (0:ℝ) ≤ q := by positivity
  constructor
  · exact (quotient_window u.1 q).1.trans (div_le_div_of_nonneg_right h.1 hq')
  · change _ ≤ ((u.2 / (q : ℤ) + 1 : ℤ) : ℝ)
    push_cast
    exact (div_le_div_of_nonneg_right h.2 hq').trans (quotient_window u.2 q).2

def piBox (D k : ℕ) : ℤ × ℤ :=
  let a := arctanBox 5 D k
  let b := arctanBox 239 D k
  (16*a.1 - 4*b.2, 16*a.2 - 4*b.1)

theorem piBox_correct (D k : ℕ) : Encloses (piBox D k) (D * Real.pi) := by
  obtain ⟨hal,hau⟩ := arctanBox_correct (q := 5) (by decide) D k
  obtain ⟨hbl,hbu⟩ := arctanBox_correct (q := 239) (by decide) D k
  norm_num only [Nat.cast_ofNat] at hal hau hbl hbu
  have hm := congrArg (fun x : ℝ => (D : ℝ)*x) Real.four_mul_arctan_inv_5_sub_arctan_inv_239
  dsimp [Encloses, piBox]
  push_cast
  constructor <;> linarith

end PiPrefix
