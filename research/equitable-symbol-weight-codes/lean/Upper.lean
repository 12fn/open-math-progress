import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset

def occ {M q : ℕ} (f : Fin M → Fin q) (s : Fin q) : ℕ :=
  ∑ i, if f i = s then 1 else 0

lemma col_bound {M q : ℕ} (f : Fin M → Fin q) (k : ℕ) :
    (2*k+1)*M ≤ (∑ i, ∑ j, if f i = f j then 1 else 0) + q*(k*(k+1)) := by
  have h₁ : ∑ s, occ f s = M := by
    unfold occ
    rw [sum_comm]
    simp
  have h₂ : ∑ s, occ f s * occ f s = ∑ i, ∑ j, if f i = f j then 1 else 0 := by
    simp only [occ, sum_mul, ite_mul, zero_mul, one_mul]
    rw [sum_comm]
    simp [eq_comm]
  have h (s : Fin q) : (2*k+1)*occ f s ≤ occ f s * occ f s + k*(k+1) := by
    rcases le_or_gt (occ f s) k with e | e
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le e
      rw [hd]
      nlinarith
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt e)
      rw [hd]
      nlinarith
  have z := sum_le_sum (s:=univ) (fun s _ => h s)
  rw [← mul_sum, h₁, sum_add_distrib, h₂] at z
  simpa using z

def Separated {M n q : ℕ} (C : Fin M → Fin n → Fin q) (l : ℕ) : Prop :=
  ∀ i j, i ≠ j → (∑ a, if C i a = C j a then 1 else 0) ≤ l

theorem count_agreements {M n q l : ℕ} (C : Fin M → Fin n → Fin q)
    (sep : Separated C l) (hn : l ≤ n) (k : ℕ) :
    n*((2*k+1)*M) ≤ M*(M*l+(n-l)) + n*(q*(k*(k+1))) := by
  let v := fun (i j : Fin M) (a : Fin n) => if C i a = C j a then 1 else (0 : ℕ)
  have h (i j : Fin M) : ∑ a, v i j a ≤ l + (if i=j then n-l else 0) := by
    by_cases hij : i=j
    · subst j
      simp [v,Nat.add_sub_of_le hn]
    · simpa [hij,v] using sep i j hij
  have hu (i : Fin M) : ∑ j, ∑ a, v i j a ≤ M*l+(n-l) := by
    have z := sum_le_sum (s:=univ) (fun j _ => h i j)
    simpa [sum_add_distrib] using z
  have ub : ∑ i, ∑ j, ∑ a, v i j a ≤ M*(M*l+(n-l)) := by
    simpa using sum_le_sum (s:=univ) (fun i _ => hu i)
  have lo := sum_le_sum (s:=univ) (fun a _ => col_bound (fun i => C i a) k)
  change (∑ _a : Fin n, (2*k+1)*M) ≤ (∑ a, ((∑ i, ∑ j, v i j a) + q*(k*(k+1)))) at lo
  rw [sum_add_distrib, sum_comm (f:=fun a i => ∑ j, v i j a)] at lo
  have swap (i : Fin M) : ∑ a, ∑ j, v i j a = ∑ j, ∑ a, v i j a := sum_comm
  simp only [swap, sum_const, card_univ, Fintype.card_fin] at lo
  exact le_trans lo (Nat.add_le_add_right ub _)

lemma restrict_bound {M n q l b : ℕ} (C : Fin M → Fin n → Fin q)
    (sep : Separated C l) (hn : l ≤ n) (k : ℕ)
    (h : b*(b*l+(n-l)) + n*(q*(k*(k+1))) < n*((2*k+1)*b)) : M < b := by
  by_contra! hmb
  have hs : Separated (fun i : Fin b => C (Fin.castLE hmb i)) l := by
    intro i j hij
    apply sep
    exact fun eq => hij (Fin.ext (congrArg (@Fin.val M) eq))
  exact Nat.not_lt_of_ge (count_agreements _ hs hn k) h

theorem upperMixed {M q : ℕ} (hq : 7 ≤ q) (C : Fin M → Fin (2*q-3) → Fin q)
    (sep : Separated C 1) : M ≤ 2*q+1 := by
  apply Nat.le_of_lt_succ
  apply restrict_bound C sep (by omega) 2
  have a : 2*q-3-1+4=2*q := by omega
  have b : 2*q-3+3=2*q := by omega
  simp only [Nat.succ_eq_add_one]
  nlinarith [congrArg (· * q) a, congrArg (· * q) b]

theorem upperFive {M q : ℕ} (hq : 5 ≤ q) (C : Fin M → Fin (5*q-1) → Fin q)
    (sep : Separated C 4) : M ≤ 5*q := by
  apply Nat.le_of_lt_succ
  apply restrict_bound C sep (by omega) 5
  have a : 5*q-1-4+5=5*q := by omega
  have b : 5*q-1+1=5*q := by omega
  simp only [Nat.succ_eq_add_one]
  nlinarith [congrArg (· * q) a, congrArg (· * q) b]

#print axioms upperMixed
#print axioms upperFive
