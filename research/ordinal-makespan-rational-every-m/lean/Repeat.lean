import Rational
import Mathlib.Order.WellQuasiOrder

open Finset
namespace OrdinalSched
variable {m L P : ℕ} {a w : ℕ → Fin m} {d : Fin m → ℕ} {u : Fin m → ℝ}

theorem commonPeriod (nn : ∀ i, 0 ≤ u i) (rat : ∀ i, ∃ q : ℚ, u i = q) :
    ∃ Q : ℕ, 0 < Q ∧ ∀ i, ∃ n : ℕ, u i * Q = n := by
  choose q hq using rat
  let Q := ∏ i, (q i).den
  refine ⟨Q,prod_pos (fun i _ => (q i).den_pos),fun i => ?_⟩
  obtain ⟨k,hk⟩ := dvd_prod_of_mem (fun j => (q j).den) (mem_univ i)
  have pos : 0 ≤ (q i).num := Rat.num_nonneg.mpr (by
    have := nn i; rw [hq] at this; exact_mod_cast this)
  have eq : ((q i).num.toNat:ℝ) = (q i).num := by exact_mod_cast Int.toNat_of_nonneg pos
  have dp : (0:ℝ) < (q i).den := by exact_mod_cast (q i).den_pos
  refine ⟨(q i).num.toNat*k,?_⟩
  unfold Q
  rw [hk,hq,Rat.cast_def,Nat.cast_mul,Nat.cast_mul,eq,← mul_assoc,div_mul_cancel₀ _ dp.ne']

theorem lineShift {s : Schedule m} {i : Fin m} {h n p : ℕ} {f : ℝ} (le : h ≤ n) :
    line s i h f (n+p) = line s i h f n + f*p := by
  simp only [line,min_eq_right le,min_eq_right (le.trans (Nat.le_add_right n p)),
    rank,Nat.cast_add]
  ring

-- Find two endpoints of the same phase with nondecreasing unused capacity.
theorem repeatable {s : Schedule m}
    (nn : ∀ i, 0 ≤ u i) (rat : ∀ i, ∃ q : ℚ, u i = q)
    (dom : ∀ i k, rc s i k ≤ line s i (d i) (u i) k) (K : ℕ) :
    ∃ L P : ℕ, K ≤ L ∧ 0 < P ∧ (∀ i, d i ≤ L) ∧
      ∀ i, rc s i (L+P) ≤ rc s i L + u i * P := by
  obtain ⟨Q,qp,counts⟩ := commonPeriod nn rat
  let B := max K (univ.sup d)
  let pos := fun j => B + Q*j
  let E := fun i => line s i (d i) (u i)
  let spare := fun j i => ⌊E i (pos j)⌋₊ - s.c i (pos j)
  obtain ⟨j,k,lt,ge⟩ := wellQuasiOrdered_le spare
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le lt.le
  have np : 0 < n := by omega
  have pk : pos k = pos j + Q*n := by simp [pos,hn,mul_add,add_assoc]
  have le (i) : d i ≤ pos j := (le_sup (f := d) (mem_univ i)).trans
    ((le_max_right K _).trans (Nat.le_add_right _ _))
  refine ⟨pos j,Q*n,(le_max_left _ _).trans (Nat.le_add_right _ _),Nat.mul_pos qp np,le,
    fun i => ?_⟩
  obtain ⟨c,hc⟩ := counts i
  have ec : u i * (↑(Q*n:ℕ):ℝ) = ↑(c*n:ℕ) := by rw [Nat.cast_mul,← mul_assoc,hc,Nat.cast_mul]
  have lp : 0 ≤ E i (pos j) := (Nat.cast_nonneg _).trans (dom i _)
  have eq : ⌊E i (pos k)⌋₊ = ⌊E i (pos j)⌋₊ + c*n := by
    unfold E
    rw [pk,lineShift (le i),ec,Nat.floor_add_natCast lp]
  have l : s.c i (pos j) ≤ ⌊E i (pos j)⌋₊ := Nat.le_floor (dom i _)
  have r : s.c i (pos k) ≤ ⌊E i (pos k)⌋₊ := Nat.le_floor (dom i _)
  have g := ge i
  change ⌊E i (pos j)⌋₊ - s.c i (pos j) ≤ ⌊E i (pos k)⌋₊ - s.c i (pos k) at g
  rw [eq] at g r
  have use : s.c i (pos k) ≤ s.c i (pos j) + c*n := by omega
  rw [ec,← pk]
  unfold rc
  exact_mod_cast use

theorem count_succ (a : ℕ → Fin m) (i : Fin m) (k : ℕ) :
    rc (profile a) i (k+1) = rc (profile a) i k + if a k = i then 1 else 0 := by
  simp only [rc,profile,sum_range_succ,Nat.cast_add]
  split <;> simp

theorem periodicStep (per : repeats w L P) (i : Fin m) (n : ℕ) :
    rc (profile w) i (L+n+P) + rc (profile w) i L =
    rc (profile w) i (L+n) + rc (profile w) i (L+P) := by
  induction n with
  | zero => simp [add_comm]
  | succ n ih =>
    rw [show L+n.succ+P = L+n+P+1 by omega,show L+n.succ = L+n+1 by omega,
      count_succ,count_succ,show L+n+P = L+(P+n) by omega,per]
    rw [show L+(P+n) = L+n+P by omega]
    linarith

theorem pump (hp : 0 < P) (le : ∀ i, d i ≤ L)
    (dom : ∀ i k, k ≤ L+P → rc (profile a) i k ≤ line (profile a) i (d i) (u i) k)
    (inc : ∀ i, rc (profile a) i (L+P) ≤ rc (profile a) i L + u i * P) :
    ∃ w : ℕ → Fin m, repeats w L P ∧ (∀ j < L+P, w j = a j) ∧
      ∀ i k, rc (profile w) i k ≤ line (profile a) i (d i) (u i) k := by
  let w := splice a L (fun j => a (L + j % P))
  have per : repeats w L P := by simp [repeats,w,splice,Nat.add_mod_left]
  have same (j) (hj : j < L+P) : w j = a j := by
    by_cases lt : j < L
    · simp [w,splice,lt]
    simp [w,splice,lt,Nat.mod_eq_of_lt (show j-L < P by omega),Nat.add_sub_of_le (by omega : L ≤ j)]
  refine ⟨w,per,same,fun i k => ?_⟩
  have eq (n) (hn : n ≤ L+P) : rc (profile w) i n = rc (profile a) i n := by
    simp only [rc,profile]
    congr 1
    apply sum_congr rfl
    intro j hj
    rw [same j ((mem_range.mp hj).trans_le hn)]
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases le_or_gt k (L+P) with h|h
    · rw [eq _ h]; exact dom _ _ h
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h.le
    rw [show L+P+n = L+n+P by omega]
    rw [lineShift ((le i).trans (Nat.le_add_right L n))]
    have step := periodicStep per i n
    rw [eq _ (Nat.le_add_right L P),eq _ le_rfl] at step
    linarith [ih (L+n) (by omega),inc i]

#print axioms repeatable
#print axioms pump
end OrdinalSched
