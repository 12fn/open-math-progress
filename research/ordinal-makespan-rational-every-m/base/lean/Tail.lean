import Fill
import Mathlib.Algebra.Order.Archimedean.Real.Basic

open Finset
namespace OrdinalSched
variable {m N : ℕ}

def quota (w : ℕ → Fin m) (f : Fin m → ℝ) : Prop :=
  ∀ i t, rc (profile w) i t ≤ f i * t + 1

theorem capped {f : Fin m → ℝ} (pos : ∀ i, 0 ≤ f i) (one : ∑ i, f i = 1) :
    ∃ a : ℕ → Fin m, ∀ i k, (profile a).c i k ≤ ⌈f i * k⌉₊ := by
  let B := fun i (k : ℕ) => ⌈f i * k⌉₊
  have inc (i) : Monotone (B i) := by
    intro j k le
    exact Nat.ceil_mono (mul_le_mul_of_nonneg_left (by exact_mod_cast le) (pos i))
  have cover (k) : k ≤ ∑ i, B i k := by
    have h := sum_le_sum (s := univ) (fun i _ => Nat.le_ceil (f i * (k:ℝ)))
    rw [← sum_mul, one, one_mul, ← Nat.cast_sum] at h
    exact_mod_cast h
  obtain ⟨s,hs⟩ := build inc cover
  obtain ⟨a,rfl⟩ := word s
  exact ⟨a,hs⟩

theorem block {f : Fin m → ℝ} (pos : ∀ i, 0 ≤ f i) (one : ∑ i, f i = 1)
    (den : ∀ i, ∃ u : ℕ, f i * N = u) (hn : 0 < N) :
    ∃ w : ℕ → Fin m, (∀ j, w (N+j) = w j) ∧ quota w f := by
  obtain ⟨a,hs⟩ := capped pos one
  let B := fun i (k : ℕ) => ⌈f i * k⌉₊
  let w := fun j => a (j % N)
  have per : ∀ j, w (N+j) = w j := by simp [w, Nat.add_mod_left]
  have same (i) {k : ℕ} (hk : k ≤ N) :
      rc (profile w) i k ≤ (B i k : ℝ) := by
    have eq : (profile w).c i k = (profile a).c i k := by
      simp only [profile]
      apply sum_congr rfl
      intro j hj
      simp [w, Nat.mod_eq_of_lt ((mem_range.mp hj).trans_le hk)]
    unfold rc
    rw [eq]
    exact_mod_cast hs i k
  have full (i) : rc (profile w) i N ≤ f i * N := by
    apply (same i le_rfl).trans
    obtain ⟨u, hu⟩ := den i
    simp [B, hu]
  refine ⟨w, per, fun i k => ?_⟩
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k ≤ N
    · exact (same i hk).trans (Nat.ceil_lt_add_one
        (mul_nonneg (pos i) (Nat.cast_nonneg k))).le
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge hk)
    have eq : rc (profile w) i (N+t) = rc (profile w) i N + rc (profile w) i t := by
      simp only [rc, profile, sum_range_add, per, Nat.cast_add]
    rw [eq, Nat.cast_add]
    linarith [full i, ih t (by omega)]

-- Summation by parts, stripping the smallest layer first.
theorem quota_work {w : ℕ → Fin m} {f : Fin m → ℝ} (hw : quota w f)
    (i : Fin m) (n : ℕ) {p : ℕ → ℝ} (hp : ∀ j < n, 0 ≤ p j)
    (dec : Antitone p) (hp0 : 0 ≤ p 0) :
    work w n p i ≤ f i * (∑ j ∈ range n, p j) + p 0 := by
  induction n generalizing p with
  | zero => simpa [work] using hp0
  | succ n ih =>
    let q := fun j => p j - p n
    have hq : Antitone q := fun _ _ h => sub_le_sub (dec h) le_rfl
    have step := ih (p := q)
      (fun j hj => sub_nonneg.mpr (dec hj.le)) hq (sub_nonneg.mpr (dec (Nat.zero_le n)))
    have eq : work w (n+1) p i = work w n q i + rc (profile w) i (n+1) * p n := by
      rw [← work_const, work_succ, work_succ, ← add_assoc]
      congr 1
      unfold work
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      split <;> simp [q]
    have c := mul_le_mul_of_nonneg_right (hw i (n+1)) (hp n (by omega))
    simp only [q, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at step
    rw [eq, sum_range_succ]
    push_cast at c
    linarith

end OrdinalSched
