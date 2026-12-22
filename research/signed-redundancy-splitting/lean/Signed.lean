import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! A cell has binary digits S,A,B in that order. Entropies are in nats. -/
namespace Signed
noncomputable section
open Real
abbrev Cell := Fin 8
abbrev Table := Cell → ℝ

def flipS : Cell → Cell := ![4,5,6,7,0,1,2,3]
def flipA : Cell → Cell := ![2,3,0,1,6,7,4,5]
def flipB : Cell → Cell := ![1,0,3,2,5,4,7,6]
def sa (q : Table) (i : Cell) := q i + q (flipB i)
def sb (q : Table) (i : Cell) := q i + q (flipA i)
def ab (q : Table) (i : Cell) := q i + q (flipS i)
def ms (q : Table) (i : Cell) := sa q i + sa q (flipA i)
def ma (q : Table) (i : Cell) := sa q i + sa q (flipS i)
def mb (q : Table) (i : Cell) := sb q i + sb q (flipS i)

def Law (q : Table) := (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1
def Same (q p : Table) := (∀ i, sa q i = sa p i) ∧ (∀ i, sb q i = sb p i) ∧
  (∀ i, ab q i = ab p i)
def entropy (q : Table) := ∑ i, -(q i * log (q i))
def Fit (p r : Table) := Law r ∧ Same r p ∧
  ∀ q, Law q → Same q p → q ≠ r → entropy q < entropy r

def p : Table := ![1/20,2/20,4/20,2/20,3/20,4/20,3/20,1/20]

theorem pos (i : Cell) : 0 < p i := by
  fin_cases i <;> norm_num [p]

theorem law : Law p := by
  exact ⟨fun i => (pos i).le, by norm_num [p, Fin.sum_univ_succ]⟩

lemma cross (q : Table) (h : Same q p) :
    ∑ i, q i * log (p i) = ∑ i, p i * log (p i) := by
  obtain ⟨ha,hb,hc⟩ := h
  have h0 := ha 0
  have h2 := ha 2
  have h4 := ha 4
  have h6 := ha 6
  have h02 := hb 0
  have h46 := hb 4
  have h04 := hc 0
  simp only [sa,sb,ab,flipA,flipB,flipS,p,Matrix.cons_val] at h0 h2 h4 h6 h02 h46 h04
  norm_num at h0 h2 h4 h6 h02 h46 h04
  have d0 : q 0 + q 7 = 1/10 := by linarith
  have d1 : q 1 + q 3 = 1/5 := by linarith
  have d2 : q 2 + q 5 = 2/5 := by linarith
  have d3 : q 4 + q 6 = 3/10 := by linarith
  norm_num [Fin.sum_univ_succ,p,Fin.reduceSucc,Matrix.cons_val]
  linarith! only [congrArg (fun x => x * log (1/20)) d0,
    congrArg (fun x => x * log (1/10)) d1, congrArg (fun x => x * log (1/5)) d2,
    congrArg (fun x => x * log (3/20)) d3]

lemma tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hne : x ≠ y) :
    -(x * log x) < y - x - x * log y := by
  rcases hx.eq_or_lt with h|h
  · subst x
    simpa using hy
  have hu := log_lt_sub_one_of_pos (div_pos hy h)
    (mt (div_eq_one_iff_eq h.ne').mp hne.symm)
  rw [log_div hy.ne' h.ne'] at hu
  have hv := mul_lt_mul_of_pos_left hu h
  rw [mul_sub x (y / x), mul_div_cancel₀ y h.ne'] at hv
  linarith

theorem fit : Fit p p := by
  refine ⟨law, ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩, ?_⟩
  intro q hq hs hn
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  calc
    entropy q < ∑ j, (p j - q j - q j * log (p j)) := by
      apply Finset.sum_lt_sum
      · intro j _
        by_cases h : q j = p j
        · simp [h]
        exact (tangent (hq.1 j) (pos j) h).le
      exact ⟨i,Finset.mem_univ _,tangent (hq.1 i) (pos i) hi⟩
    _ = entropy p := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, law.2, hq.2, cross q hs]
      simp [entropy,Finset.sum_neg_distrib]

def a (q : Table) (i : Cell) := sa q i / (ms q i * ma q i)
def b (q : Table) (i : Cell) := sb q i / (ms q i * mb q i)
def jnt (q : Table) (i : Cell) := q i / (ms q i * ab q i)
def c (q : Table) (i : Cell) := a q i * b q i / jnt q i

def selected (plus : Bool) (x : ℝ) : Prop := if plus then 1 < x else x < 1

open Classical in
def common (plus : Bool) (q : Table) : ℝ :=
  ∑ i, if selected plus (a q i) ∧ selected plus (b q i) ∧
          selected plus (jnt q i) ∧ selected plus (c q i)
       then q i * log (c q i) else 0
open Classical in
def alone (plus : Bool) (q : Table) : ℝ :=
  ∑ i, if selected plus (b q i) then q i * log (b q i) else 0

set_option maxHeartbeats 1500000 in
lemma cp : common true p = 8/20 * log (35/33) := by
  simp only [common,selected,c,jnt,a,b,ms,ma,mb,sa,sb,ab,Fin.sum_univ_succ,
    flipS,flipA,flipB,p,Matrix.cons_val,Matrix.cons_val_succ,
    Matrix.cons_val_zero]
  norm_num
  ring

set_option maxHeartbeats 1500000 in
lemma cm : common false p = 2/20 * log (8/9) + 3/20 * log (112/121) := by
  simp only [common,selected,c,jnt,a,b,ms,ma,mb,sa,sb,ab,Fin.sum_univ_succ,
    flipS,flipA,flipB,p,Matrix.cons_val,Matrix.cons_val_succ,Matrix.cons_val_zero]
  norm_num

lemma bp : alone true p = 10/20 * log (100/99) := by
  simp only [alone,selected,b,ms,mb,sa,sb,Fin.sum_univ_succ,
    flipS,flipA,flipB,p,Matrix.cons_val,Matrix.cons_val_succ,Matrix.cons_val_zero]
  norm_num
  ring

lemma bm : alone false p = 4/20 * log (80/81) + 6/20 * log (120/121) := by
  simp only [alone,selected,b,ms,mb,sa,sb,Fin.sum_univ_succ,
    flipS,flipA,flipB,p,Matrix.cons_val,Matrix.cons_val_succ,Matrix.cons_val_zero]
  norm_num
  ring

theorem positive : alone true p < common true p := by
  rw [bp, cp]
  have h := log_lt_log (x := (100/99:ℝ)^10) (y := (35/33:ℝ)^8)
    (by norm_num) (by norm_num)
  rw [log_pow, log_pow] at h
  norm_num at h
  linarith

theorem negative : -alone false p < -common false p := by
  rw [bm, cm]
  have h := log_lt_log (x := (8/9:ℝ)^2 * (112/121:ℝ)^3)
    (y := (80/81:ℝ)^4 * (120/121:ℝ)^6) (by norm_num) (by norm_num)
  rw [log_mul (by norm_num) (by norm_num), log_mul (by norm_num) (by norm_num),
    log_pow, log_pow, log_pow, log_pow] at h
  norm_num at h
  linarith

theorem counterexample :
    ∃ q : Table, (∀ i, 0 < q i) ∧ Fit q q ∧
      alone true q < common true q ∧ -alone false q < -common false q :=
  ⟨p,pos,fit,positive,negative⟩

theorem local_failure :
    1 < a p 2 ∧ 1 < b p 2 ∧ 1 < jnt p 2 ∧ b p 2 < c p 2 := by
  simp only [c,jnt,a,b,ms,ma,mb,sa,sb,ab,flipS,flipA,flipB,p,Matrix.cons_val]
  norm_num

#print axioms local_failure
#print axioms counterexample
end
end Signed
