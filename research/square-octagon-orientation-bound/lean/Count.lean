import Inject
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Card

namespace Oct
abbrev Triple := {z : Fin 3 × Fin 7 × Fin 7 //
  0 < z.1.val + z.2.1.val + z.2.2.val ∧ z.1.val + z.2.1.val + z.2.2.val < 14}

set_option maxHeartbeats 4000000 in
theorem triples : Fintype.card Triple = 145 := by decide +kernel

abbrev Code (k n : ℕ) := (Fin k × Fin n) → Fin 3 × Triple
theorem codes (k n : ℕ) : Nat.card (Code k n) = 435^(k*n) := by
  rw [Nat.card_eq_fintype_card]
  simp only [Code, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, triples]

variable {m n : ℕ} {r : V}
def small {k : ℕ} (v : ℤ) (h : 0 < v ∧ v < (k : ℤ) + 1) : Fin k :=
  ⟨v.toNat - 1, by omega⟩

theorem decode {k : ℕ} {u v : ℤ} {a : 0 < u ∧ u < (k : ℤ) + 1}
    {b : 0 < v ∧ v < (k : ℤ) + 1} (e : small u a = small v b) : u = v := by
  have := congrArg Fin.val e
  dsimp [small] at this
  omega

def pair (f : Orient m n r) (x y : ℕ) (i : x+1 < m) (j : y < n) :
    Fin 3 × Triple :=
  let a := square_range f.property (show x < m by omega) j
  let b := square_range f.property i j
  let c := oct_range f.property x y
  let d := oct_range f.property (x+1) y
  (small _ a, ⟨(small _ b, small _ c, small _ d), by
    have h := triple_range f.property i j
    dsimp [small]
    omega⟩)

abbrev Last (m n : ℕ) := (Fin (m%2) × Fin n) → Fin 3

def encode (f : Orient m n r) : Code (m/2) n × Last m n :=
  (fun z => pair f (2*z.1.val) z.2.val (by omega) z.2.isLt,
   fun z => small _ (square_range f.property (show m-1 < m by have := z.1.isLt; omega) z.2.isLt))

theorem unique : Function.Injective (@encode m n r) := by
  intro f g e
  have same (x y : ℕ) (i : 2*x+1 < m) (j : y < n) :
      pair f (2*x) y i j = pair g (2*x) y i j :=
    congrFun (congrArg Prod.fst e) (⟨x,by omega⟩,⟨y,j⟩)
  apply Subtype.ext
  apply determined f.property g.property
  · intro x y i j
    by_cases h : 2*(x/2)+1 < m
    · have eq := same (x/2) y h j
      unfold pair at eq
      dsimp only at eq
      rcases (show x = 2*(x/2) ∨ x = 2*(x/2)+1 by omega) with a|a
      · rw [a]
        refine decode (a := ?_) (b := ?_) (congrArg Prod.fst eq) <;>
          apply square_range (m := m) (n := n) (r := r) _ (by omega) j <;> exact Subtype.property _
      · rw [a]
        refine decode (a := ?_) (b := ?_) (congrArg (fun z => z.2.val.1) eq) <;>
          apply square_range (m := m) (n := n) (r := r) _ (by omega) j <;> exact Subtype.property _
    · have eq := congrFun (congrArg Prod.snd e) (⟨0,by omega⟩,⟨y,j⟩)
      unfold encode at eq
      dsimp only at eq
      rw [show x = m-1 by omega]
      exact decode eq
  · intro x y i j
    have eq := same (x/2) y (by omega) (by omega)
    unfold pair at eq
    dsimp only at eq
    suffices pad m n f.val x y = pad m n g.val x y by
      simpa [pad, i, j] using this
    rcases (show x = 2*(x/2) ∨ x = 2*(x/2)+1 by omega) with a|a
    · rw [a]
      refine decode (a := ?_) (b := ?_) (congrArg (fun z => z.2.val.2.1) eq) <;>
        apply oct_range (r := r) <;> exact Subtype.property _
    · rw [a]
      refine decode (a := ?_) (b := ?_) (congrArg (fun z => z.2.val.2.2) eq) <;>
        apply oct_range (r := r) <;> exact Subtype.property _

instance finiteOrient : Finite (Orient m n r) := Finite.of_injective _ unique

noncomputable def a₀ (m n : ℕ) (r : V) := Nat.card (Orient m n r)

theorem rectangle : a₀ m n r ≤ 435^(m/2*n) * 3^(m%2*n) := by
  have b := Nat.card_le_card_of_injective _ (@unique m n r)
  rw [Nat.card_prod, codes, Nat.card_eq_fintype_card (α := Last m n)] at b
  simpa only [a₀, Last, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin] using b

theorem uniform : a₀ m n r ^ 2 ≤ 435^(m*n) := by
  refine le_trans (Nat.pow_le_pow_left rectangle 2) ?_
  rw [mul_pow, ← pow_mul, ← pow_mul, show m*n = m/2*n*2 + m%2*n by
    have h : m = m/2*2 + m%2 := by omega
    calc
      m*n = (m/2*2 + m%2)*n := congrArg (· * n) h
      _ = _ := by ring, pow_add, Nat.mul_comm (m%2*n) 2, pow_mul (3 : ℕ) 2]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 3^2 ≤ 435) _)
end Oct
