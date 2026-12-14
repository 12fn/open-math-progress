import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace A270390

def A : Matrix (Fin 2) (Fin 2) ℤ := !![6, 4; 4, 6]

def PrimitivePower (n : ℕ) : Prop :=
  ∀ d : ℕ, (∀ i j, (d : ℤ) ∣ (A ^ n - 1) i j) → d ∣ 1

theorem power_entries (n : ℕ) :
    ∃ x y : ℤ, A ^ n = !![x, y; y, x] ∧ x + y = 10 ^ n ∧ x - y = 2 ^ n := by
  induction n with
  | zero =>
    refine ⟨1, 0, ?_, by simp, by simp⟩
    rw [pow_zero]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  | succ n ih =>
    obtain ⟨x, y, h, hs, hd⟩ := ih
    refine ⟨6*x + 4*y, 4*x + 6*y, ?_, ?_, ?_⟩
    · rw [pow_succ, h]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [A, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    · rw [pow_succ, ← hs]
      ring
    · rw [pow_succ, ← hd]
      ring

theorem cast_pow_sub_one (d b n : ℕ) (hb : 0 < b) :
    d ∣ b ^ n - 1 ↔ (d : ℤ) ∣ (b : ℤ) ^ n - 1 := by
  rw [← Int.natCast_dvd_natCast, Nat.cast_sub (Nat.one_le_pow n b hb),
    Nat.cast_pow, Nat.cast_one]

theorem entries_dvd_gcd (n d : ℕ) (h : ∀ i j, (d : ℤ) ∣ (A ^ n - 1) i j) :
    d ∣ Nat.gcd (2 ^ n - 1) (5 ^ n - 1) := by
  obtain ⟨x, y, he, hs, hd⟩ := power_entries n
  rw [he] at h
  have hx : (d : ℤ) ∣ x - 1 := by simpa using h 0 0
  have hy : (d : ℤ) ∣ y := by simpa using h 0 1
  have h2 : (d : ℤ) ∣ 2 ^ n - 1 := by
    rw [← hd, sub_right_comm]
    exact dvd_sub hx hy
  have h10 : (d : ℤ) ∣ 10 ^ n - 1 := by
    rw [← hs, add_sub_right_comm]
    exact dvd_add hx hy
  have h5 : (d : ℤ) ∣ 5 ^ n - 1 := by
    have id : (5 : ℤ) ^ n - 1 = (10 ^ n - 1) - 5 ^ n * (2 ^ n - 1) := by
      rw [show (10 : ℤ) = 5 * 2 by rfl, mul_pow]
      ring
    rw [id]
    exact dvd_sub h10 (dvd_mul_of_dvd_right h2 _)
  apply Nat.dvd_gcd
  · rw [cast_pow_sub_one d 2 n (by decide)]
    simpa using h2
  · rw [cast_pow_sub_one d 5 n (by decide)]
    simpa using h5

theorem cancel_two {n : ℕ} (hn : 0 < n) {d z : ℤ}
    (hd : d ∣ 2 ^ n - 1) (hz : d ∣ 2 * z) : d ∣ z := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [pow_succ] at hd
  have eq : z = 2 ^ m * (2 * z) - (2 ^ m * 2 - 1) * z := by ring
  rw [eq]
  exact dvd_sub (dvd_mul_of_dvd_right hz _) (dvd_mul_of_dvd_left hd _)

theorem gcd_dvd_entries {n d : ℕ} (hn : 0 < n)
    (h : d ∣ Nat.gcd (2 ^ n - 1) (5 ^ n - 1)) :
    ∀ i j, (d : ℤ) ∣ (A ^ n - 1) i j := by
  have h2 : (d : ℤ) ∣ 2 ^ n - 1 := by
    simpa using (cast_pow_sub_one d 2 n (by decide)).mp (h.trans (Nat.gcd_dvd_left _ _))
  have h5 : (d : ℤ) ∣ 5 ^ n - 1 := by
    simpa using (cast_pow_sub_one d 5 n (by decide)).mp (h.trans (Nat.gcd_dvd_right _ _))
  have h10 : (d : ℤ) ∣ 10 ^ n - 1 := by
    rw [show (10 : ℤ) = 5 * 2 by rfl, mul_pow,
      show (5 : ℤ) ^ n * 2 ^ n - 1 = 5 ^ n * (2 ^ n - 1) + (5 ^ n - 1) by ring]
    exact dvd_add (dvd_mul_of_dvd_right h2 _) h5
  obtain ⟨x, y, he, hs, hd⟩ := power_entries n
  have hx : (d : ℤ) ∣ x - 1 := by
    apply cancel_two hn h2
    rw [show 2 * (x - 1) = (x + y - 1) + (x - y - 1) by ring, hs, hd]
    exact dvd_add h10 h2
  have hy : (d : ℤ) ∣ y := by
    apply cancel_two hn h2
    rw [show 2 * y = (x + y - 1) - (x - y - 1) by ring, hs, hd]
    exact dvd_sub h10 h2
  rw [he]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [hx, hy]

theorem primitive_iff {n : ℕ} (hn : 0 < n) :
    PrimitivePower n ↔ Nat.gcd (2 ^ n - 1) (5 ^ n - 1) = 1 := by
  constructor
  · intro h
    exact Nat.eq_one_of_dvd_one (h _ (gcd_dvd_entries hn (dvd_refl _)))
  · intro h d hd
    exact h ▸ entries_dvd_gcd n d hd

theorem conjectureB_iff :
    Set.Infinite {n : ℕ | 0 < n ∧ PrimitivePower n} ↔
    Set.Infinite {n : ℕ | 0 < n ∧ Nat.gcd (2 ^ n - 1) (5 ^ n - 1) = 1} := by
  have eq : {n : ℕ | 0 < n ∧ PrimitivePower n} =
      {n : ℕ | 0 < n ∧ Nat.gcd (2 ^ n - 1) (5 ^ n - 1) = 1} := by
    ext n
    exact and_congr_right fun hn => primitive_iff hn
  rw [eq]

end A270390
#print axioms A270390.conjectureB_iff
