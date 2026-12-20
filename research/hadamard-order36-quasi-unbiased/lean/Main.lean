import Data
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Matrix
namespace Eight

def spread : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, x => x % 2 + 64 * spread n (x / 2)

def dist36 (x y : Nat) := (spread 36 x ^^^ spread 36 y) % 63

def pairs {α : Type} (r : α → α → Bool) : List α → Bool
  | [] => true
  | x :: xs => xs.all (r x) && pairs r xs

def within (A : List Nat) : Bool :=
  A.length == 36 && pairs (fun x y => dist36 x y == 18) A

def between (A B : List Nat) : Bool :=
  A.all fun x => B.all fun y =>
    let d := dist36 x y
    d == 12 || d == 18 || d == 24

def test (F : List (List Nat)) : Bool :=
  F.length == 8 && F.all within && pairs between F

-- Interpret raw binary rows, least significant bit first.
def entry : ℕ → ℕ → ℚ
  | x, 0 => if x % 2 = 0 then 1 else -1
  | x, j+1 => entry (x / 2) j

theorem entry_sign (x j : ℕ) : entry x j = 1 ∨ entry x j = -1 := by
  induction j generalizing x with
  | zero => rw [entry]; split <;> simp
  | succ j ih => exact ih (x / 2)

def hamming : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n+1, x, y => (x % 2 ^^^ y % 2) + hamming n (x / 2) (y / 2)

private theorem bit_bound (x y : ℕ) : (x % 2 ^^^ y % 2) < 2 :=
  Nat.xor_lt_two_pow (n := 1) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))

theorem hamming_le (n x y : ℕ) : hamming n x y ≤ n := by
  induction n generalizing x y with
  | zero => simp [hamming]
  | succ n ih =>
    rw [hamming]
    have := ih (x / 2) (y / 2)
    have := bit_bound x y
    omega

theorem split_xor (x y a b : ℕ) :
    ((x % 2 + 64 * a) ^^^ (y % 2 + 64 * b)) =
        (x % 2 ^^^ y % 2) + 64 * (a ^^^ b) := by
  let u := x % 2 + 64 * a
  let v := y % 2 + 64 * b
  have hu : u % 64 = x % 2 := by unfold u; omega
  have hv : v % 64 = y % 2 := by unfold v; omega
  have ha : u / 64 = a := by unfold u; omega
  have hb : v / 64 = b := by unfold v; omega
  have h₁ : (u ^^^ v) % 64 = u % 64 ^^^ v % 64 := Nat.xor_mod_two_pow (n := 6)
  have h₂ : (u ^^^ v) / 64 = u / 64 ^^^ v / 64 := Nat.xor_div_two_pow (n := 6)
  have h := Nat.mod_add_div (u ^^^ v) 64
  rw [h₁, h₂, hu, hv, ha, hb] at h
  exact h.symm

-- XOR gives a single 0/1 per base-64 digit. Mod 63 sums them without wrap.
theorem dist_correct (n x y : ℕ) (hn : n < 63) :
    (spread n x ^^^ spread n y) % 63 = hamming n x y := by
  induction n generalizing x y with
  | zero => simp [spread, hamming]
  | succ n ih =>
    rw [spread, spread, split_xor, hamming]
    have h := ih (x / 2) (y / 2) (by omega)
    have hb := hamming_le n (x / 2) (y / 2)
    have := bit_bound x y
    omega

theorem first_bit (x y : ℕ) :
    entry x 0 * entry y 0 = 1 - 2 * (↑(x % 2 ^^^ y % 2) : ℚ) := by
  rw [entry, entry]
  have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
  have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
  rcases hx with h|h <;> rcases hy with k|k <;> rw [h,k] <;> norm_num

theorem entry_succ_aux (x i : ℕ) : entry x (i+1) = entry (x/2) i := by rw [entry]

theorem inner (n x y : ℕ) :
    (∑ i : Fin n, entry x i * entry y i) = (n : ℚ) - 2 * hamming n x y := by
  induction n generalizing x y with
  | zero => simp [hamming]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, entry_succ_aux, first_bit, ih, hamming, Nat.cast_add,
      Nat.cast_succ]
    ring

abbrev Idx := Fin 36
abbrev Mat := Matrix Idx Idx ℚ

def Hadamard (A : Mat) : Prop :=
  (∀ i j, A i j = 1 ∨ A i j = -1) ∧ A * Aᵀ = (36 : ℚ) • (1 : Mat)

def WeighingNine (W : Mat) : Prop :=
  (∀ i j, W i j = 0 ∨ W i j = 1 ∨ W i j = -1) ∧ W * Wᵀ = (9 : ℚ) • (1 : Mat)

def Quasi (A B : Mat) : Prop :=
  WeighingNine ((1 / 12 : ℚ) • (A * Bᵀ))

theorem col_gram {A : Mat} (h : Hadamard A) :
    Aᵀ * A = (36 : ℚ) • (1 : Mat) := by
  have h1 : A * ((1/36 : ℚ) • Aᵀ) = 1 := by
    rw [Matrix.mul_smul, h.2, smul_smul]
    norm_num
  have h2 := mul_eq_one_comm.mp h1
  rw [Matrix.smul_mul] at h2
  rw [← h2, smul_smul]
  norm_num

theorem weigh {A B : Mat} (ha : Hadamard A) (hb : Hadamard B)
    (h : ∀ i j, (A * Bᵀ) i j = 0 ∨ (A * Bᵀ) i j = 12 ∨ (A * Bᵀ) i j = -12) :
    Quasi A B := by
  constructor
  · intro i j
    rw [Matrix.smul_apply, smul_eq_mul]
    rcases h i j with e | e | e <;> rw [e] <;> norm_num
  · rw [transpose_smul, transpose_mul, transpose_transpose,
        Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc,
        Matrix.mul_assoc A Bᵀ B, col_gram hb, Matrix.mul_smul, Matrix.mul_one,
        Matrix.smul_mul, ha.2, smul_smul, smul_smul, smul_smul]
    norm_num

theorem pairs_sound {α : Type} (r : α → α → Bool) (L : List α)
    (h : pairs r L = true) : L.Pairwise fun x y => r x y = true := by
  induction L with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
    rw [pairs, Bool.and_eq_true, List.all_eq_true] at h
    exact .cons h.1 (ih h.2)

def decode (A : List ℕ) (ha : A.length = 36) : Mat :=
  Matrix.of fun i j => entry (A.get (i.cast ha.symm)) j

theorem product_entry (A B : List ℕ) (ha : A.length = 36) (hb : B.length = 36)
    (i j : Idx) :
    (decode A ha * (decode B hb)ᵀ) i j =
      36 - 2 * (dist36 (A.get (i.cast ha.symm)) (B.get (j.cast hb.symm)) : ℚ) := by
  rw [Matrix.mul_apply, dist36, dist_correct _ _ _ (by decide)]
  simp only [decode, Matrix.of_apply, transpose_apply]
  rw [inner, Nat.cast_ofNat]

theorem within_sound (A : List ℕ) (ha : A.length = 36) (ok : within A = true) :
    Hadamard (decode A ha) := by
  rw [within, Bool.and_eq_true] at ok
  have h := List.pairwise_iff_get.mp (pairs_sound _ _ ok.2)
  constructor
  · intro i j
    exact entry_sign _ _
  · ext i j
    rw [product_entry, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split
    · next e => subst j; simp [dist36]
    · next e =>
      have d : dist36 (A.get (i.cast ha.symm)) (A.get (j.cast ha.symm)) = 18 := by
        rcases lt_or_gt_of_ne e with hij | hji
        · exact beq_iff_eq.mp (h (i.cast ha.symm) (j.cast ha.symm) hij)
        · rw [dist36, Nat.xor_comm]
          exact beq_iff_eq.mp (h (j.cast ha.symm) (i.cast ha.symm) hji)
      rw [d]
      norm_num

theorem between_symm {A B} (h : between A B = true) : between B A = true := by
  simp only [between, List.all_eq_true] at *
  intro x hx y hy
  simp only [dist36, Nat.xor_comm (spread 36 x)]
  exact h y hy x hx

theorem between_sound (A B : List ℕ) (ha : A.length = 36) (hb : B.length = 36)
    (ok : between A B = true) :
    ∀ i j, (decode A ha * (decode B hb)ᵀ) i j = 0 ∨
           (decode A ha * (decode B hb)ᵀ) i j = 12 ∨
           (decode A ha * (decode B hb)ᵀ) i j = -12 := by
  intro i j
  simp only [between, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at ok
  rw [product_entry]
  rcases ok _ (A.get_mem (i.cast ha.symm)) _ (B.get_mem (j.cast hb.symm))
    with (d | d) | d <;> rw [d] <;> norm_num

def Family (H : Fin 8 → Mat) : Prop :=
  Function.Injective H ∧ (∀ k, Hadamard (H k)) ∧
    ∀ k l, k ≠ l → Quasi (H k) (H l)

theorem sound (F : List (List ℕ)) (ok : test F = true) :
    ∃ H : Fin 8 → Mat, Family H := by
  simp only [test, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
  have len : F.length = 8 := ok.1.1
  let A := fun i : Fin 8 => F.get (i.cast len.symm)
  have good (i : Fin 8) : within (A i) = true := ok.1.2 _ (F.get_mem _)
  have size (i : Fin 8) : (A i).length = 36 := by
    have g := good i
    rw [within, Bool.and_eq_true, beq_iff_eq] at g
    exact g.1
  let H := fun i : Fin 8 => decode (A i) (size i)
  have had (i : Fin 8) : Hadamard (H i) := within_sound _ _ (good i)
  have cross (i j : Fin 8) (ne : i ≠ j) :
      ∀ r s, (H i * (H j)ᵀ) r s = 0 ∨ (H i * (H j)ᵀ) r s = 12 ∨
        (H i * (H j)ᵀ) r s = -12 := by
    have h := List.pairwise_iff_get.mp (pairs_sound _ _ ok.2)
    apply between_sound (A i) (A j) (size i) (size j)
    rcases lt_or_gt_of_ne ne with hij | hji
    · exact h (i.cast len.symm) (j.cast len.symm) hij
    · exact between_symm (h (j.cast len.symm) (i.cast len.symm) hji)
  refine ⟨H, ?_, had, fun i j ne => weigh (had i) (had j) (cross i j ne)⟩
  intro i j e
  by_contra ne
  have d := cross i j ne 0 0
  rw [e, (had j).2, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul] at d
  norm_num at d

set_option maxHeartbeats 10000000 in
theorem verified : test certificate = true := by decide +kernel

theorem eight_exist : ∃ H : Fin 8 → Mat, Family H :=
  sound certificate verified

theorem pair_exists : ∃ A B : Mat,
    A ≠ B ∧ Hadamard A ∧ Hadamard B ∧ Quasi A B := by
  obtain ⟨H, hinj, h, q⟩ := eight_exist
  exact ⟨H 0, H 1, hinj.ne (by decide), h 0, h 1, q 0 1 (by decide)⟩

#print axioms eight_exist
#print axioms pair_exists
end Eight
