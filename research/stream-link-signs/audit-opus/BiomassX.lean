import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Order.FixedPoints
import Mathlib.Order.CompleteLatticeIntervals
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Matrix.Mul

namespace Biomass
noncomputable section
abbrev V := Fin 4 → ℝ
def r : V := ![7250/7161,12200/1351,199000/99281,80/79]
def u : V := ![868/1000,965/1000,1091/1000,1185/1000]
def mass (x : V) : ℝ := x 0 + x 1 + x 2 + x 3
def incoming (k w : ℝ) (x : V) : V :=
  ![3*x 2+3*x 3, 3*x 3, 4*x 0+w*x 3, 4*x 0+4*x 1+k*x 2]
def outflow (k w : ℝ) : V := ![8,4,3+k,6+w]
def F (k w : ℝ) (x : V) (i : Fin 4) :=
  incoming k w x i - outflow k w i * x i + r i * x i * (1-x i)
def Eqm (k w : ℝ) (x : V) := (∀ i, 0 < x i) ∧ ∀ i, F k w x i = 0

lemma data_ok : (∀ i, 0 < r i) ∧ r 3 < r 2 ∧ 1 < u 2 ∧ u 2 < u 3 ∧ Eqm 0 0 u := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals try intro i; fin_cases i
  all_goals simp [F,incoming,outflow,u,r,Matrix.cons_val]
  all_goals norm_num

variable {k w : ℝ}
lemma inc (hk : 0 ≤ k) (hw : 0 ≤ w) {x y : V} (h : x ≤ y) (i : Fin 4) :
    incoming k w x i ≤ incoming k w y i := by
  fin_cases i <;> simp [incoming,Matrix.cons_val] <;>
    linarith [h 0,h 1,h 2,h 3,mul_le_mul_of_nonneg_left (h 2) hk,
      mul_le_mul_of_nonneg_left (h 3) hw]

lemma cmp (hk : 0 ≤ k) (hw : 0 ≤ w) {x y : V} (hx : Eqm k w x) (hy : Eqm k w y) :
    x ≤ y := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun j => x j / y j) Finset.univ_nonempty
  let t := x i / y i
  have ht : x i = t * y i := (div_mul_cancel₀ _ (hy.1 i).ne').symm
  have hxy : x ≤ (fun j => t * y j) :=
    fun j => (div_le_iff₀ (hy.1 j)).mp (hi j (Finset.mem_univ j))
  have tle : t ≤ 1 := by
    by_contra! h
    have p := inc hk hw hxy i
    have sc : incoming k w (fun j => t*y j) i = t * incoming k w y i := by
      fin_cases i <;> simp [incoming,Matrix.cons_val] <;> ring
    rw [sc] at p
    have a := hx.2 i
    have b := hy.2 i
    unfold F at a b
    rw [ht] at a
    have pos := mul_pos (mul_pos (mul_pos (data_ok.1 i) (show 0 < t by linarith))
      (sq_pos_of_pos (hy.1 i))) (sub_pos.mpr h)
    linarith only [a,p,congrArg (fun z => t*z) b,pos]
  exact fun j => (hxy j).trans (mul_le_of_le_one_left (hy.1 j).le tle)

lemma unique (hk : 0 ≤ k) (hw : 0 ≤ w) {x y : V} (hx : Eqm k w x) (hy : Eqm k w y) :
    x = y := le_antisymm (cmp hk hw hx hy) (cmp hk hw hy hx)

def step (k w : ℝ) (x : V) : V := fun i => x i + F k w x i / 100
lemma box (hk : 0 ≤ k) (hw : 0 ≤ w) (kb : k ≤ 1) (wb : w ≤ 1)
    (a b : V) (ha : ∀ i, 0 < a i) (hab : a ≤ b) (hb : ∀ i, b i ≤ 2)
    (fa : ∀ i, 0 ≤ F k w a i) (fb : ∀ i, F k w b i ≤ 0) :
    ∃ x ∈ Set.Icc a b, Eqm k w x := by
  have mono (x y : V) (xy : x ≤ y) (yb : y ≤ b) : step k w x ≤ step k w y := by
    intro i
    have ub := (yb i).trans (hb i)
    have rb : r i ≤ 10 := by fin_cases i <;> norm_num [r,Matrix.cons_val]
    have ob : outflow k w i ≤ 8 := by fin_cases i <;> simp [outflow,Matrix.cons_val] <;> linarith
    have p : 0 ≤ 100-outflow k w i+r i*(1-x i-y i) := by
      linarith [mul_le_mul_of_nonneg_left (show -3 ≤ 1-x i-y i by linarith [xy i]) (data_ok.1 i).le]
    unfold step F
    linarith only [mul_nonneg p (sub_nonneg.mpr (xy i)),inc hk hw xy i]
  have l : a ≤ step k w a := by intro i; unfold step; linarith [fa i]
  have h : step k w b ≤ b := by intro i; unfold step; linarith [fb i]
  have : Fact (a ≤ b) := ⟨hab⟩
  let T : Set.Icc a b →o Set.Icc a b :=
    ⟨fun x => ⟨step k w x.val, l.trans (mono a x.val x.property.1 x.property.2),
        (mono x.val b x.property.2 le_rfl).trans h⟩,
      fun x y hxy => mono x.val y.val hxy y.property.2⟩
  let x := T.lfp
  have fx : step k w x.val = x.val := congrArg Subtype.val T.map_lfp
  refine ⟨x.val,x.property,fun i => (ha i).trans_le (x.property.1 i),?_⟩
  intro i
  have e := congrFun fx i
  unfold step at e
  linarith only [e]

def line (z : V) (k : ℝ) : V := fun i => u i + k*z i/100000
def dl : V := ![-2192,3740,-21975,15597]
def dh : V := ![-2106,3837,-21866,15715]
def sl : V := ![142,-375,1834,-1408]
def sh : V := ![229,-278,1943,-1290]

set_option maxHeartbeats 800000 in
lemma directed (hk : 0 < k) (kb : k ≤ 1/1000) :
    ∃ x, Eqm k 0 x ∧ mass x < mass u := by
  have hh : k^2 ≤ k/1000 := by nlinarith
  obtain ⟨x,hx,ex⟩ := box hk.le le_rfl (by linarith) (by norm_num)
    (line dl k) (line dh k)
    (by intro i; fin_cases i <;> simp [line,u,dl,Matrix.cons_val] <;> linarith)
    (by intro i; fin_cases i <;> simp [line,u,dl,dh,Matrix.cons_val] <;> linarith)
    (by intro i; fin_cases i <;> simp [line,u,dh,Matrix.cons_val] <;> linarith)
    (by intro i; fin_cases i <;> simp [F,incoming,outflow,r,u,line,dl,Matrix.cons_val] <;>
        linarith [sq_nonneg k])
    (by intro i; fin_cases i <;> simp [F,incoming,outflow,r,u,line,dh,Matrix.cons_val] <;>
        linarith [sq_nonneg k])
  have h : mass x ≤ mass (line dh k) := by
    unfold mass
    linarith only [hx.2 0,hx.2 1,hx.2 2,hx.2 3]
  refine ⟨x,ex,h.trans_lt ?_⟩
  simp [mass,line,dh,Matrix.cons_val]
  linarith

set_option maxHeartbeats 800000 in
lemma symmetric (hk : 0 < k) (kb : k ≤ 1/1000) :
    ∃ x, Eqm k k x ∧ mass u < mass x := by
  have hh : k^2 ≤ k/1000 := by nlinarith
  obtain ⟨x,hx,ex⟩ := box hk.le hk.le (by linarith) (by linarith)
    (line sl k) (line sh k)
    (by intro i; fin_cases i <;> simp [line,u,sl,Matrix.cons_val] <;> linarith)
    (by intro i; fin_cases i <;> simp [line,u,sl,sh,Matrix.cons_val] <;> linarith)
    (by intro i; fin_cases i <;> simp [line,u,sh,Matrix.cons_val] <;> linarith)
    (by intro i; fin_cases i <;> simp [F,incoming,outflow,r,u,line,sl,Matrix.cons_val] <;>
        linarith [sq_nonneg k])
    (by intro i; fin_cases i <;> simp [F,incoming,outflow,r,u,line,sh,Matrix.cons_val] <;>
        linarith [sq_nonneg k])
  have h : mass (line sl k) ≤ mass x := by
    unfold mass
    linarith only [hx.1 0,hx.1 1,hx.1 2,hx.1 3]
  refine ⟨x,ex,lt_of_lt_of_le ?_ h⟩
  simp [mass,line,sl,Matrix.cons_val]
  linarith

theorem reversal (hk : 0 < k) (kb : k ≤ 1/1000) :
    (∀ i, 0 < r i) ∧ r 3 < r 2 ∧ 1 < u 2 ∧ u 2 < u 3 ∧
    Eqm 0 0 u ∧ (∀ z, Eqm 0 0 z → z = u) ∧
    ∃ x y, Eqm k 0 x ∧ Eqm k k y ∧ (∀ z, Eqm k 0 z → z = x) ∧
      (∀ z, Eqm k k z → z = y) ∧ mass x < mass u ∧ mass u < mass y := by
  obtain ⟨a,b,c,d,e⟩ := data_ok
  obtain ⟨x,hx,mx⟩ := directed hk kb
  obtain ⟨y,hy,my⟩ := symmetric hk kb
  exact ⟨a,b,c,d,e,fun _ hz => unique le_rfl le_rfl hz e,x,y,hx,hy,
    fun _ hz => unique hk.le le_rfl hz hx,fun _ hz => unique hk.le hk.le hz hy,mx,my⟩


def Lk (k w : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := !![-8,0,3,3; 0,-4,0,3; 4,0,-3-k,w; 4,4,k,-6-w]
/-- referee: F is exactly the matrix model Lx + r x (1-x), with zero column sums -/
theorem F_is_model (k w : ℝ) (x : V) (i : Fin 4) :
    F k w x i = (Lk k w).mulVec x i + r i * x i * (1 - x i) := by
  fin_cases i <;> simp [F,incoming,outflow,Lk,Matrix.mulVec,dotProduct,Fin.sum_univ_four,Matrix.cons_val] <;> ring
theorem cols (k w : ℝ) (j : Fin 4) : ∑ i, Lk k w i j = 0 := by
  fin_cases j <;> simp [Lk,Fin.sum_univ_four,Matrix.cons_val] <;> ring
#print axioms F_is_model
#print axioms cols

end
end Biomass
