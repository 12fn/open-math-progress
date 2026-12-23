import MatrixBound
import Mathlib.Data.Fintype.Prod

/- The positive-part comparison for pseudoultrametrics, directly by
   increasing the lower truncation radius through the finite distance set. -/
open Finset
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false

namespace InversionBound
namespace Table
variable {X : Type} [Fintype X] [LinearOrder X] (c : Table X)

def floorD (r : ℝ) (i k : X) := max r (c.d i k)

def weightAt (j : X) (u : X → ℝ) (r : ℝ) (i : X) :=
  let f := app (c.floorD r) u i
  if 0 < f then c.floorD r i j * u i - (if i = j then f else 0) else 0

lemma blockWeight (j : X) (u : X → ℝ) (r : ℝ) (S : Finset X) (a : X)
    (hs : ∀ i ∈ S, c.floorD r i = c.floorD r a) :
    ∑ i ∈ S, c.weightAt j u r i =
      if 0 < app (c.floorD r) u a then
        c.floorD r a j * (∑ i ∈ S, u i) -
          (if j ∈ S then app (c.floorD r) u a else 0)
      else 0 := by
  have hh (i : X) (hi : i ∈ S) :
      c.weightAt j u r i =
        if 0 < app (c.floorD r) u a then
          c.floorD r a j * u i - (if i = j then app (c.floorD r) u a else 0)
        else 0 := by
    simp only [weightAt,app,hs i hi]
    rfl
  rw [sum_congr rfl hh, sum_ite_irrel]
  simp only [sum_sub_distrib, ←mul_sum,sum_ite_eq',sum_const_zero]

lemma stepRows (ul : ∀ i j k, c.d i k ≤ max (c.d i j) (c.d j k))
    {r : ℝ} (hr : 0 ≤ r) (i a : X) :
    c.floorD r i = c.floorD r a ↔ c.d a i ≤ r := by
  constructor
  · intro h
    have he := congrFun h i
    simp only [floorD,c.diag,max_eq_left hr] at he
    exact (le_max_right _ _).trans he.ge
  intro h
  funext k
  unfold floorD
  apply le_antisymm
  · apply max_le (le_max_left _ _)
    exact (ul i a k).trans (max_le_max ((c.sym i a).le.trans h) le_rfl)
  · exact max_le (le_max_left _ _) ((ul a i k).trans (max_le_max h le_rfl))

lemma stepScalar (f w b a t : ℝ) (hw : 0 ≤ w) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    (if 0 < f then w*a-b*f else 0) ≤
      (if 0 < f+t*a then (w+t*b)*a-b*(f+t*a) else 0) := by
  split <;> split
  · exact le_of_eq (by ring)
  · have ha : a ≤ 0 := le_of_not_gt fun h => by linarith [mul_nonneg ht h.le]
    exact sub_nonpos.2 ((mul_nonpos_of_nonneg_of_nonpos hw ha).trans
      (mul_nonneg hb (by linarith)))
  · have ha : 0 ≤ a := le_of_not_gt fun h => by
      linarith [mul_nonpos_of_nonneg_of_nonpos ht h.le]
    linarith [mul_nonneg hw ha,mul_nonpos_of_nonneg_of_nonpos hb (show f ≤ 0 by linarith)]
  exact le_rfl

lemma floorStep (ul : ∀ i j k, c.d i k ≤ max (c.d i j) (c.d j k))
    (j : X) (u : X → ℝ) {r t : ℝ} (hr : 0 ≤ r) (rt : r ≤ t)
    (hgap : ∀ i k, r < c.d i k → t ≤ c.d i k) :
    ∑ i, c.weightAt j u r i ≤ ∑ i, c.weightAt j u t i := by
  have hm : ∀ i ∈ (univ : Finset X), c.floorD r i ∈ univ.image (c.floorD r) :=
    fun _ hi => mem_image_of_mem _ hi
  rw [←sum_fiberwise_of_maps_to hm,←sum_fiberwise_of_maps_to hm (c.weightAt j u t)]
  apply sum_le_sum
  intro f hf
  obtain ⟨a,_,rfl⟩ := mem_image.1 hf
  let S := univ.filter fun i => c.floorD r i = c.floorD r a
  have hs : ∀ i ∈ S, c.floorD r i = c.floorD r a := fun i hi => (mem_filter.1 hi).2
  have ht : ∀ i ∈ S, c.floorD t i = c.floorD t a := fun i hi =>
    (c.stepRows ul (hr.trans rt) i a).2 (((c.stepRows ul hr i a).1 (hs i hi)).trans rt)
  rw [c.blockWeight j u r S a hs,c.blockWeight j u t S a ht]
  have hstep (k : X) :
      c.floorD t a k = c.floorD r a k + (t-r) * (if k ∈ S then (1:ℝ) else 0) := by
    have he : k ∈ S ↔ c.d a k ≤ r := by
      simp only [S,mem_filter,mem_univ,true_and,c.stepRows ul hr]
    unfold floorD
    by_cases hk : k ∈ S
    · rw [if_pos hk,max_eq_left (he.mp hk),max_eq_left ((he.mp hk).trans rt)]
      ring
    have hn := lt_of_not_ge (mt he.mpr hk)
    rw [if_neg hk,max_eq_right (hgap a k hn),max_eq_right hn.le,mul_zero,add_zero]
  have he : app (c.floorD t) u a = app (c.floorD r) u a + (t-r)*(∑ i ∈ S, u i) := by
    simp only [app,hstep,add_mul,mul_assoc,ite_mul,one_mul,zero_mul,
      sum_add_distrib,←mul_sum,←sum_filter,filter_mem_eq_inter,univ_inter]
  rw [he,hstep j]
  have h := stepScalar (app (c.floorD r) u a) (c.floorD r a j)
    (if j ∈ S then 1 else 0) (∑ i ∈ S, u i) (t-r)
    (hr.trans (le_max_left _ _)) (by split <;> norm_num) (sub_nonneg.mpr rt)
  by_cases hj : j ∈ S <;> simpa only [hj,if_true,if_false,one_mul,zero_mul] using h

lemma above (j : X) (u : X → ℝ) {r : ℝ} (h : ∀ i k, c.d i k ≤ r) :
    ∑ i, c.weightAt j u r i = 0 := by
  have he (i k : X) : c.floorD r i k = r := max_eq_left (h i k)
  rw [c.blockWeight j u r univ j (fun i _ => funext fun k => (he i k).trans (he j k).symm)]
  simp [app,he,←mul_sum]

lemma climb (ul : ∀ i j k, c.d i k ≤ max (c.d i j) (c.d j k))
    (j : X) (u : X → ℝ) (S : Finset ℝ) (r : ℝ) (hr : 0 ≤ r)
    (hh : ∀ i k, r < c.d i k → c.d i k ∈ S) :
    ∑ i, c.weightAt j u r i ≤ 0 := by
  induction S using Finset.induction_on_min generalizing r with
  | empty =>
    exact (c.above j u (fun i k => le_of_not_gt fun h => notMem_empty _ (hh i k h))).le
  | insert t S hmin ih =>
    rcases le_total r t with ht|ht
    · refine le_trans (c.floorStep ul j u hr ht ?_) (ih t (hr.trans ht) ?_)
      · intro i k h
        rcases mem_insert.1 (hh i k h) with he|he
        · exact he.ge
        exact (hmin _ he).le
      · intro i k h
        exact (mem_insert.1 (hh i k (ht.trans_lt h))).resolve_left h.ne'
    · exact ih r hr fun i k h => (mem_insert.1 (hh i k h)).resolve_left (ht.trans_lt h).ne'

theorem ultraPrinciple (ul : ∀ i j k, c.d i k ≤ max (c.d i j) (c.d j k)) :
    c.Principle := by
  intro j u hz
  have he : c.floorD 0 = c.d := funext fun i => funext fun k => max_eq_right (c.nn i k)
  have ht := c.climb ul j u (univ.image fun p : X × X => c.d p.1 p.2) 0 le_rfl
    (fun i k _ => mem_image.2 ⟨(i,k),mem_univ _,rfl⟩)
  apply le_trans _ ht
  apply sum_le_sum
  intro i _
  simp only [weightAt,he]
  by_cases h : i=j
  · simp [h,hz]
  simp [h,c.sym i j]

theorem ultraBound (s : X ≃ X) (ul : ∀ i j k, c.d i k ≤ max (c.d i j) (c.d j k)) :
    2 * Kendall s c.d ≤ 3 * Footrule s c.d :=
  c.byPrinciple s (c.ultraPrinciple ul)


def weighted (a : X → ℝ) (ha : ∀ i, 0 ≤ a i) : Table X where
  d i j := a i * a j * c.d i j
  nn i j := mul_nonneg (mul_nonneg (ha i) (ha j)) (c.nn i j)
  sym i j := by rw [mul_comm (a i),c.sym]
  diag i := by rw [c.diag,mul_zero]

lemma scaled (p : c.Principle) (a : X → ℝ) (ha : ∀ i, 0 ≤ a i) :
    (c.weighted a ha).Principle := by
  intro j u hz
  let v := fun k => a k * u k
  have he (i : X) : app (c.weighted a ha).d u i = a i * app c.d v i := by
    unfold app
    rw [mul_sum]
    apply sum_congr rfl
    intro k _
    change a i * a k * c.d i k * u k = a i * (c.d i k * (a k * u k))
    ring
  rcases (ha j).eq_or_lt with hj|hj
  · simp [weighted,←hj]
  rw [he] at hz
  have ht := mul_nonpos_of_nonneg_of_nonpos hj.le (p j v ((mul_eq_zero.1 hz).resolve_left hj.ne'))
  rw [mul_sum] at ht
  apply le_trans _ ht
  apply sum_le_sum
  intro i _
  rw [he]
  rcases (ha i).eq_or_lt with hi|hi
  · simp [v,←hi]
  simp only [mul_pos_iff_of_pos_left hi,weighted,mul_ite,mul_zero,v]
  split <;> exact le_of_eq (by ring)

theorem weightedUltraBound (s : X ≃ X)
    (ul : ∀ i j k, c.d i k ≤ max (c.d i j) (c.d j k))
    (a : X → ℝ) (ha : ∀ i, 0 ≤ a i) :
    2 * Kendall s (fun i j => a i*a j*c.d i j) ≤
    3 * Footrule s (fun i j => a i*a j*c.d i j) :=
  (c.weighted a ha).byPrinciple s (c.scaled (c.ultraPrinciple ul) a ha)

#print axioms ultraBound
#print axioms weightedUltraBound
end Table
end InversionBound
