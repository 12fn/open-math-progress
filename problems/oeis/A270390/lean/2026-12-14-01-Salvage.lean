import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Matrix.Block

namespace A270390

open Matrix

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Primitivity in the sense of Ailon and Rudnick, Conjecture B. -/
def Primitive (U : Matrix ι ι ℤ) : Prop :=
  ∀ d : ℕ, 1 < d → ¬ ∀ i j, (d : ℤ) ∣ (U - 1) i j

theorem upper_power (A : Matrix ι ι ℤ) (B : Matrix κ κ ℤ) (C : Matrix ι κ ℤ)
    (n : ℕ) : ∃ X, (fromBlocks A C 0 B) ^ n = fromBlocks (A ^ n) X 0 (B ^ n) := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨X, hx⟩ := ih
    exact ⟨A ^ n * C + X * B, by simp [pow_succ, hx, fromBlocks_multiply]⟩

theorem dvd_det_power {A : Matrix ι ι ℤ} {d t n : ℕ}
    (ha : A.det = (t : ℤ)) (ht : 0 < t)
    (h : ∀ i j, (d : ℤ) ∣ (A ^ n - 1) i j) : d ∣ t ^ n - 1 := by
  let f := Int.castRingHom (ZMod d)
  have hzero : f.mapMatrix (A ^ n - 1) = 0 := by
    ext i j
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (h i j)
  rw [map_sub, map_one, sub_eq_zero] at hzero
  have he := f.map_det (A ^ n)
  rw [hzero, det_one, det_pow, ha, map_pow, map_natCast] at he
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ ht), Nat.cast_pow,
      Nat.cast_one, he, sub_self]

theorem primitive_of_gcd {A : Matrix ι ι ℤ} {B : Matrix κ κ ℤ} (C : Matrix ι κ ℤ)
    (ha : A.det = 2) (hb : B.det = 5) {n : ℕ}
    (hn : Nat.gcd (2 ^ n - 1) (5 ^ n - 1) = 1) :
    Primitive ((fromBlocks A C 0 B) ^ n) := by
  intro d hd h
  obtain ⟨X, hx⟩ := upper_power A B C n
  rw [hx] at h
  have h₂ : d ∣ 2 ^ n - 1 := by
    apply dvd_det_power (A := A) (by simpa using ha) (by decide)
    intro i j
    simpa [Matrix.one_apply] using h (.inl i) (.inl j)
  have h₅ : d ∣ 5 ^ n - 1 := by
    apply dvd_det_power (A := B) (by simpa using hb) (by decide)
    intro i j
    simpa [Matrix.one_apply] using h (.inr i) (.inr j)
  have hdiv := Nat.dvd_gcd h₂ h₅
  rw [hn] at hdiv
  exact (Nat.not_le_of_lt hd) (Nat.le_of_dvd Nat.one_pos hdiv)

/-- The target implies simultaneous primitivity in all block sizes with
diagonal block determinants 2 and 5. -/
theorem target_implies_block_family
    (h : Set.Infinite {n : ℕ | 0 < n ∧ Nat.gcd (2 ^ n - 1) (5 ^ n - 1) = 1}) :
    Set.Infinite {n : ℕ | 0 < n ∧
      ∀ (A : Matrix ι ι ℤ) (B : Matrix κ κ ℤ) (C : Matrix ι κ ℤ),
        A.det = 2 → B.det = 5 → Primitive ((fromBlocks A C 0 B) ^ n)} := by
  apply Set.Infinite.mono _ h
  intro n hn
  exact ⟨hn.1, fun _ _ C ha hb => primitive_of_gcd C ha hb hn.2⟩

def singletonBlock (t : ℤ) : Matrix Unit Unit ℤ := diagonal (fun _ => t)

theorem singleton_det (t : ℤ) : (singletonBlock t).det = t := by
  rw [det_unique]
  exact diagonal_apply_eq _ _

theorem singleton_iff {n : ℕ} (hn : 0 < n) :
    Primitive ((fromBlocks (singletonBlock 2) 0 0 (singletonBlock 5)) ^ n) ↔
    Nat.gcd (2 ^ n - 1) (5 ^ n - 1) = 1 := by
  refine ⟨fun h => ?_, primitive_of_gcd 0 (singleton_det 2) (singleton_det 5)⟩
  let d := Nat.gcd (2 ^ n - 1) (5 ^ n - 1)
  have h₂ : (d : ℤ) ∣ (2 : ℤ) ^ n - 1 := by
    have hd : d ∣ 2 ^ n - 1 := Nat.gcd_dvd_left _ _
    simpa [Nat.cast_sub (Nat.one_le_pow n 2 (by decide))] using Int.ofNat_dvd.mpr hd
  have h₅ : (d : ℤ) ∣ (5 : ℤ) ^ n - 1 := by
    have hd : d ∣ 5 ^ n - 1 := Nat.gcd_dvd_right _ _
    simpa [Nat.cast_sub (Nat.one_le_pow n 5 (by decide))] using Int.ofNat_dvd.mpr hd
  have hpos : 0 < d := Nat.gcd_pos_of_pos_left _ (Nat.sub_pos_of_lt
    (Nat.one_lt_pow hn.ne' (by decide)))
  change d = 1
  by_contra hne
  apply h d (by omega)
  rw [fromBlocks_diagonal_pow]
  rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) <;>
    simp [singletonBlock, diagonal_pow, h₂, h₅]

/-- Infinitely many *common* exponents for the full block family are
equivalent to the original statement. -/
theorem block_family_iff :
    Set.Infinite {n : ℕ | 0 < n ∧
      ∀ (I J : Type) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
        (A : Matrix I I ℤ) (B : Matrix J J ℤ) (C : Matrix I J ℤ),
        A.det = 2 → B.det = 5 → Primitive ((fromBlocks A C 0 B) ^ n)} ↔
    Set.Infinite {n : ℕ | 0 < n ∧ Nat.gcd (2 ^ n - 1) (5 ^ n - 1) = 1} := by
  constructor
  · intro h
    apply Set.Infinite.mono _ h
    intro n hn
    exact ⟨hn.1, (singleton_iff hn.1).mp
      (hn.2 Unit Unit (singletonBlock 2) (singletonBlock 5) 0
        (singleton_det 2) (singleton_det 5))⟩
  · intro h
    apply Set.Infinite.mono _ h
    intro n hn
    refine ⟨hn.1, ?_⟩
    intro I J _ _ _ _ A B C ha hb
    exact primitive_of_gcd C ha hb hn.2

end A270390

#print axioms A270390.target_implies_block_family
#print axioms A270390.block_family_iff
