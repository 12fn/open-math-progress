import Mathlib

/-!
# OEIS A281505: numbers y^2 - x^2 with x^2 + y^2 prime and 0 < x < y

Source: https://oeis.org/A281505
Credit: Sudharsan Rajendiran

A281505 lists, in increasing order (offset 1), the numbers of the form `y^2 - x^2` such that
`x^2 + y^2` is prime and `0 < x < y`. Carl Pomerance conjectured (Jan 25 2017) that
`a(n) = n (log n)^c / (log log n)^O(1)`, where `c = 1 - (1 + log log 2)/log 2 = 0.086...`.

Conventions: `a n = Nat.nth P (n - 1)` where `P m` says `m` has such a representation (the set is
infinite, so `Nat.nth` enumerates it). The factor `(log log n)^O(1)` is read as `(log log n)^(e(n))`
with `e` bounded, i.e. there is a constant `E` such that eventually
`n (log n)^c / (log log n)^E ≤ a(n) ≤ n (log n)^c (log log n)^E`.
-/

namespace OMA.S_oeis_a281505

/-- `m` is of the form `y^2 - x^2` with `0 < x < y` and `x^2 + y^2` prime. -/
def P (m : ℕ) : Prop :=
  ∃ x y : ℕ, 0 < x ∧ x < y ∧ m = y ^ 2 - x ^ 2 ∧ (x ^ 2 + y ^ 2).Prime

/-- A281505(n), the `n`-th such number (offset 1). -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth P (n - 1)

/-- Pomerance's exponent `c = 1 - (1 + log log 2)/log 2`. -/
noncomputable def c : ℝ := 1 - (1 + Real.log (Real.log 2)) / Real.log 2

end OMA.S_oeis_a281505
namespace A281505
open OMA.S_oeis_a281505 Filter Real
open scoped Classical

theorem prime_not_sq {b : ℕ} (h : Nat.Prime (b^2)) : False := by
  rw [pow_two, Nat.prime_mul_iff] at h
  rcases h with h | h <;> exact h.1.ne_one h.2

theorem ordered_squares {p : ℕ} (hp : Nat.Prime p) (h4 : p % 4 = 1) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x ^ 2 + y ^ 2 = p := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, y, he⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  have hx : x ≠ 0 := by
    rintro rfl
    rw [← he, zero_pow (by decide : 2 ≠ 0), zero_add] at hp
    exact prime_not_sq hp
  have hy : y ≠ 0 := by
    rintro rfl
    rw [← he, zero_pow (by decide : 2 ≠ 0), add_zero] at hp
    exact prime_not_sq hp
  rcases lt_trichotomy x y with h | rfl | h
  · exact ⟨x, y, Nat.pos_of_ne_zero hx, h, he⟩
  · omega
  · exact ⟨y, x, Nat.pos_of_ne_zero hy, h, (add_comm _ _).trans he⟩

theorem infinite_P : (Set.ofPred P).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro M
  obtain ⟨p, hp, hM, h4⟩ := Nat.exists_prime_gt_modEq_one (2 * (M + 1)^2) (by decide : 4 ≠ 0)
  obtain ⟨x, y, hx, hxy, he⟩ := ordered_squares hp h4
  have hMy : M < y := by
    by_contra! h
    have h₁ : x ^ 2 ≤ (M + 1)^2 := by gcongr; omega
    have h₂ : y ^ 2 ≤ (M + 1)^2 := by gcongr; omega
    omega
  refine ⟨y ^ 2 - x ^ 2, show P _ from ⟨x, y, hx, hxy, rfl, he.symm ▸ hp⟩, ?_⟩
  rw [Nat.sq_sub_sq]
  exact lt_of_lt_of_le (by omega : M < y + x)
    (Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt hxy))

def OddLeg (m : ℕ) : Prop :=
  0 < m ∧ Odd m ∧ ∃ b p : ℕ, 0 < b ∧ p.Prime ∧ m^2 + b^2 = p^2

theorem oddLeg_of_P {m : ℕ} (hm : P m) : OddLeg m := by
  obtain ⟨x, y, hx, hxy, rfl, hp⟩ := hm
  have hy : 0 < y := hx.trans hxy
  have hsq : x^2 < y^2 := by gcongr
  have ho := Nat.odd_iff.mp (hp.odd_of_ne_two (by nlinarith))
  refine ⟨by omega, Nat.odd_iff.mpr (by omega), 2*x*y, x^2+y^2, by positivity, hp, ?_⟩
  zify [hsq.le]
  ring

theorem product_iff {m : ℕ} : P m ↔
    ∃ u v p : ℕ, 0 < u ∧ u < v ∧ m = u*v ∧ u^2 + v^2 = 2*p ∧ p.Prime := by
  constructor
  · rintro ⟨x, y, hx, hxy, rfl, hp⟩
    refine ⟨y-x, y+x, x^2+y^2, by omega, by omega, ?_, ?_, hp⟩
    · rw [Nat.sq_sub_sq, mul_comm]
    · zify [hxy.le]
      ring
  · rintro ⟨u, v, p, hu, huv, rfl, he, hp⟩
    have hpar : u % 2 = v % 2 := by
      have h := congrArg (· % 2) he
      rw [pow_two, pow_two, Nat.add_mod, Nat.mul_mod u u, Nat.mul_mod v v, Nat.mul_mod 2 p] at h
      have hu' : u % 2 = 0 ∨ u % 2 = 1 := by omega
      have hv' : v % 2 = 0 ∨ v % 2 = 1 := by omega
      rcases hu' with h₁ | h₁ <;> rcases hv' with h₂ | h₂ <;> simp [h₁, h₂] at h ⊢
    let x := (v-u)/2
    let y := (v+u)/2
    have hx : 0 < x := by unfold x; omega
    have hy : x < y := by unfold x y; omega
    have hsum : y+x = v := by unfold x y; omega
    have hdiff : y-x = u := by unfold x y; omega
    refine ⟨x, y, hx, hy, ?_, ?_⟩
    · rw [Nat.sq_sub_sq, hsum, hdiff, mul_comm]
    · suffices x^2+y^2 = p by rwa [this]
      rw [← hsum, ← hdiff] at he
      zify [hy.le] at he ⊢
      linarith

theorem c_pos : 0 < c := by
  have h : 0 < log 2 := log_pos (by norm_num)
  have h' : log 2 < 1 := by linarith [log_lt_sub_one_of_pos (x := 2) (by norm_num) (by norm_num)]
  unfold c
  apply sub_pos.mpr
  rw [div_lt_iff₀ h]
  linarith [log_lt_sub_one_of_pos h h'.ne]

noncomputable def A (X : ℕ) : ℕ := Nat.count OddLeg (X+1)

theorem next_index (X : ℕ) (hX : 0 < X) :
    Nat.count P X + 1 ≤ X ∧ X ≤ a (Nat.count P X + 1) ∧ Nat.count P X ≤ A X := by
  have h0 : ¬ P 0 := fun h => (lt_irrefl 0) (oddLeg_of_P h).1
  refine ⟨?_, ?_, ?_⟩
  · exact lt_of_le_of_ne (Nat.count_le P) (fun h => h0 (Nat.count_iff_forall.mp h 0 hX))
  · simpa only [a, Nat.add_sub_cancel] using Nat.le_nth_count infinite_P X
  · exact (Nat.count_mono_left (q := OddLeg) fun _ _ h => oddLeg_of_P h).trans
      (Nat.count_monotone OddLeg (Nat.le_succ X))

theorem count_tendsto : Tendsto (Nat.count P) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop (Nat.nth P b)] with X hX
  exact (Nat.count_nth_of_infinite infinite_P b).symm.le.trans (Nat.count_monotone P hX)

theorem loglog_large : ∀ᶠ n : ℕ in atTop, 2 ≤ log (log n) := by
  have h : Tendsto (fun n : ℕ => log (log n)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  exact h.eventually (eventually_ge_atTop 2)

theorem scale_le {E : ℝ} {n X B : ℕ}
    (hn : 1 < n) (hnX : n ≤ X) (hnB : n ≤ 2 * B)
    (hll : 2 ≤ log (log n)) :
    (n : ℝ) * log n ^ c * log (log n) ^ E ≤
      (B : ℝ) * (log X ^ c * log (log X) ^ (max E 0 + 1)) := by
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  have hl : 0 < log n := log_pos hn'
  have hl' := log_le_log (by linarith : (0:ℝ) < n) (by exact_mod_cast hnX : (n:ℝ) ≤ X)
  have hll' := log_le_log hl hl'
  have hll0 : 0 < log (log n) := by linarith
  have hllX : 0 < log (log X) := hll0.trans_le hll'
  have hB : (n:ℝ) ≤ B * log (log X) := calc
    _ ≤ B * (2 : ℝ) := by rw [mul_comm]; exact_mod_cast hnB
    _ ≤ _ := mul_le_mul_of_nonneg_left (hll.trans hll') (by positivity)
  have h₁ := Real.rpow_le_rpow hl.le hl' c_pos.le
  have h₂ : log (log n) ^ E ≤ log (log X) ^ (max E 0) :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ log (log n)) (le_max_left E 0)).trans
      (Real.rpow_le_rpow hll0.le hll' (le_max_right E 0))
  calc
    _ ≤ ((B:ℝ) * log (log X)) * log X ^ c * log (log X) ^ (max E 0) := by
      gcongr
    _ = _ := by rw [rpow_add hllX, rpow_one]; ring

/-- The upper estimate alone implies the conjectured lower bound for distinct odd legs. -/
theorem lower_of_upper {E : ℝ}
    (h : ∀ᶠ n : ℕ in atTop, (a n : ℝ) ≤ (n : ℝ) * log n ^ c * log (log n) ^ E) :
    ∀ᶠ X : ℕ in atTop,
      (X : ℝ) / (log X ^ c * log (log X) ^ (max E 0 + 1)) ≤ (A X : ℝ) := by
  have hidx : Tendsto (fun X => Nat.count P X + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_succ _) count_tendsto
  filter_upwards [eventually_gt_atTop 1, hidx.eventually h, hidx.eventually loglog_large,
    hidx.eventually (eventually_gt_atTop 1), loglog_large] with X hX hu hll hn hllX
  obtain ⟨hi, ha, hk⟩ := next_index X (by omega)
  have hlX : 0 < log X := log_pos (by exact_mod_cast hX)
  have hllX' : 0 < log (log X) := by linarith
  apply (div_le_iff₀ (by positivity : 0 < log X ^ c * log (log X) ^ (max E 0 + 1))).mpr
  have hB : Nat.count P X + 1 ≤ 2 * A X := by omega
  exact (show (X : ℝ) ≤ a (Nat.count P X + 1) by exact_mod_cast ha).trans
    (hu.trans (scale_le hn hi hB hll))

theorem odd_leg_barrier
    (h : ∃ E : ℝ, ∀ᶠ n : ℕ in Filter.atTop,
      (n : ℝ) * Real.log n ^ c / Real.log (Real.log n) ^ E ≤ (a n : ℝ) ∧
        (a n : ℝ) ≤ (n : ℝ) * Real.log n ^ c * Real.log (Real.log n) ^ E) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ X : ℕ in atTop,
      (X : ℝ) / (log X ^ c * log (log X) ^ D) ≤ (A X : ℝ) := by
  obtain ⟨E, h⟩ := h
  exact ⟨max E 0 + 1, by positivity, lower_of_upper (E := E) (h.mono fun _ h' => h'.2)⟩

end A281505
#print axioms A281505.odd_leg_barrier
#print axioms A281505.product_iff
