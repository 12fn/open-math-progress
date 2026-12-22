import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

noncomputable section
namespace Walk
open Finset
abbrev Cube (n : ℕ) := Fin n → ZMod 2
def k (n : ℕ) := Nat.log 2 (n+1)
def m (n : ℕ) := 2 ^ k n
abbrev V (n : ℕ) := Cube (k n)
abbrev NZ (n : ℕ) := {v : V n // v ≠ 0}
variable {n : ℕ}
theorem size (n : ℕ) : Fintype.card (V n) = m n := by
  simp [V, Cube, ZMod.card, m]
theorem nonzeroSize (n : ℕ) : Fintype.card (NZ n) = m n - 1 := by
  rw [Fintype.card_subtype_compl (fun x : V n => x = 0), Fintype.card_subtype_eq, size]
theorem large (hn : 7 ≤ n) : 8 ≤ m n := by
  have h : 3 ≤ k n := Nat.log_mono_right (b:=2) (show 8 ≤ n+1 by omega)
  exact Nat.pow_le_pow_right (by decide : 0 < 2) h
def col (hn : 7 ≤ n) (i : Fin n) : NZ n :=
  (Fintype.equivFin (NZ n)).symm ⟨i.val % Fintype.card (NZ n),
    Nat.mod_lt _ (by rw [nonzeroSize]; have := large hn; omega)⟩
theorem covers (hn : 7 ≤ n) (v : V n) (hv : v ≠ 0) :
    ∃ i, (col hn i).val = v := by
  let w : NZ n := ⟨v,hv⟩
  let j := Fintype.equivFin (NZ n) w
  have h := j.isLt
  have h' : m n ≤ n+1 := Nat.pow_log_le_self _ (Nat.succ_ne_zero _)
  have hj : j.val < n := by have := nonzeroSize n; omega
  refine ⟨⟨j.val,hj⟩, ?_⟩
  change ((Fintype.equivFin (NZ n)).symm ⟨j.val % _,_⟩).val = v
  simp only [Nat.mod_eq_of_lt h, Fin.eta, j, Equiv.symm_apply_apply]
  rfl
def unitAt (i : Fin n) : Cube n := fun j => if j = i then 1 else 0
def adj (x y : Cube n) : Prop := ∃ i, y = x + unitAt i
theorem twice (a : Cube n) : a + a = 0 := by
  ext i
  change a i + a i = 0
  exact (by decide : ∀ b : ZMod 2, b + b = 0) _
def syn (hn : 7 ≤ n) (x : Cube n) : V n := ∑ i, x i • (col hn i).val
theorem syn_add (hn : 7 ≤ n) (x y : Cube n) :
    syn hn (x+y) = syn hn x + syn hn y := by
  simp [syn, add_smul, sum_add_distrib]
theorem syn_unit (hn : 7 ≤ n) (i : Fin n) :
    syn hn (unitAt i) = (col hn i).val := by
  unfold syn
  rw [Fintype.sum_eq_single i]
  · simp [unitAt]
  · intro j hj; simp [unitAt,hj]
theorem onto (hn : 7 ≤ n) (v : V n) : ∃ x, syn hn x = v := by
  by_cases h : v = 0
  · exact ⟨0, by simp [h,syn]⟩
  obtain ⟨i,hi⟩ := covers hn _ h
  exact ⟨unitAt i, (syn_unit hn i).trans hi⟩

def av {α : Type} [Fintype α] (f : α → ℝ) :=
  (∑ x, f x) / Fintype.card α
variable {α : Type} [Fintype α]
theorem av_const [Nonempty α] (a : ℝ) : av (fun _ : α => a) = a := by
  simp [av,nsmul_eq_mul, mul_div_cancel_left₀, Fintype.card_ne_zero]
theorem av_add (f g : α → ℝ) :
    av (fun x => f x + g x) = av f + av g := by
  simp [av,sum_add_distrib,add_div]
theorem av_mul (a : ℝ) (f : α → ℝ) :
    av (fun x => a * f x) = a * av f := by
  simp [av, ← Finset.mul_sum, mul_div_assoc]
theorem av_mono {f g : α → ℝ} (h : ∀ x, f x ≤ g x) : av f ≤ av g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (by positivity)
theorem shift (z : Cube n) (f : Cube n → ℝ) :
    av (fun x => f (x+z)) = av f := by
  unfold av
  rw [Fintype.sum_equiv (Equiv.addRight z) (fun x => f (x+z)) f (fun _ => rfl)]
theorem uniform (hn : 7 ≤ n) (f : V n → ℝ) :
    av (fun x => f (syn hn x)) = av f := by
  have eq (v : V n) : av (fun x => f (syn hn x + v)) = av (fun x => f (syn hn x)) := by
    obtain ⟨z,rfl⟩ := onto hn v
    simp_rw [← syn_add]
    exact shift z (fun x => f (syn hn x))
  have swap {α β : Type} [Fintype α] [Fintype β] (g : α → β → ℝ) :
      av (fun a => av (g a)) = av (fun b => av (fun a => g a b)) := by
    simp only [av, div_eq_mul_inv, ← sum_mul]
    rw [sum_comm]
    ring
  have eq' (x : Cube n) : av (fun v => f (syn hn x + v)) = av f := by
    simp_rw [add_comm (syn hn x)]
    exact shift _ f
  have h := swap (α:=V n) (fun v (x : Cube n) => f (syn hn x + v))
  simp_rw [eq,eq',av_const] at h
  exact h

def hit (hn : 7 ≤ n) (x : Cube n) : ℝ := if syn hn x = 0 then 1 else 0
def p (n : ℕ) : ℝ := 1 / m n
theorem density (hn : 7 ≤ n) : av (hit hn) = p n := by
  refine (uniform hn (fun v => if v = 0 then 1 else 0)).trans ?_
  simp [av, p, m]
end Walk
