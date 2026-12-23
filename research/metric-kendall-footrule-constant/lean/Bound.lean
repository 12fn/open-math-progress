import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Data.Finset.Max

/- An inversion order is any transitive irreflexive relation.
Only the two short-side triangle inequalities are needed. -/
open Finset
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false

namespace InversionBound
variable {V : Type} [Fintype V]

structure Model (V : Type) where
  r : V → V → Prop
  irr : ∀ i, ¬r i i
  tr : ∀ {i j k}, r i j → r j k → r i k
  d : V → V → ℝ
  nn : ∀ {i j}, r i j → 0 ≤ d i j
  left : ∀ {i j k}, r i j → r j k → d i j ≤ d i k + d j k
  right : ∀ {i j k}, r i j → r j k → d j k ≤ d i j + d i k

namespace Model
variable (m : Model V)

def rev : Model V where
  r i j := m.r j i
  d i j := m.d j i
  irr := m.irr
  tr h k := m.tr k h
  nn h := m.nn h
  left h k := (m.right k h).trans_eq (add_comm _ _)
  right h k := (m.left k h).trans_eq (add_comm _ _)

def pred (A : Finset V) (y : V) := A.filter (fun x => m.r x y)
def succ (A : Finset V) (x : V) := A.filter (fun y => m.r x y)
def total (A B : Finset V) (f : V → V → ℝ) :=
  ∑ x ∈ A, ∑ y ∈ m.succ B x, f x y

def K := m.total univ univ m.d
def inc (A : Finset V) (y : V) := ∑ x ∈ m.pred A y, m.d x y
def out (B : Finset V) (x : V) := ∑ y ∈ m.succ B x, m.d x y
def bal (x : V) := m.out univ x - m.inc univ x
def R := ∑ x, |m.bal x|

variable {A B C : Finset V} {x y : V}

@[simp] lemma mp : x ∈ m.pred A y ↔ x ∈ A ∧ m.r x y := mem_filter
@[simp] lemma ms : y ∈ m.succ A x ↔ y ∈ A ∧ m.r x y := mem_filter

lemma flip (A B : Finset V) (f : V → V → ℝ) :
    m.total A B f = ∑ y ∈ B, ∑ x ∈ m.pred A y, f x y := by
  simp only [total, pred, succ, sum_filter]
  exact sum_comm

lemma unionL (hd : Disjoint A B) (C : Finset V) :
    m.total (A ∪ B) C m.d = m.total A C m.d + m.total B C m.d :=
  sum_union hd

lemma unionR (hd : Disjoint A B) (C : Finset V) :
    m.total C (A ∪ B) m.d = m.total C A m.d + m.total C B m.d := by
  rw [flip, flip, flip, sum_union hd]

lemma psub (A : Finset V) (h : m.r x y) : m.pred A x ⊆ m.pred A y := by
  intro z hz
  exact (m.mp).2 ⟨(m.mp.1 hz).1, m.tr (m.mp.1 hz).2 h⟩

lemma ssub (A : Finset V) (h : m.r x y) : m.succ A y ⊆ m.succ A x := by
  intro z hz
  exact (m.ms).2 ⟨(m.ms.1 hz).1, m.tr h (m.ms.1 hz).2⟩

lemma pstrict (hx : x ∈ A) (h : m.r x y) :
    (m.pred A x).card < (m.pred A y).card := by
  apply card_lt_card
  refine ⟨m.psub A h, fun he => m.irr x ?_⟩
  exact (m.mp.1 (he (m.mp.2 ⟨hx,h⟩))).2

lemma extend (hx : x ∈ A) :
    ∃ y ∈ A, (x = y ∨ m.r x y) ∧ ∀ z ∈ A, ¬m.r y z := by
  let S := A.filter fun z => x = z ∨ m.r x z
  obtain ⟨y,hy,hm⟩ := S.exists_max_image (fun v => (m.pred A v).card)
    ⟨x, mem_filter.2 ⟨hx, Or.inl rfl⟩⟩
  obtain ⟨hyA, hp⟩ := mem_filter.1 hy
  refine ⟨y,hyA,hp, fun z hz he => ?_⟩
  have hr : m.r x z := hp.elim (fun e => e.symm ▸ he) (fun r => m.tr r he)
  exact (m.pstrict hyA he).not_ge (hm z (mem_filter.2 ⟨hz,Or.inr hr⟩))

lemma outNN (A : Finset V) (x : V) : 0 ≤ m.out A x :=
  sum_nonneg fun _ hy => m.nn (m.ms.1 hy).2

lemma outLe (h : m.r x y) (A : Finset V) :
    (m.succ A y).card * m.d x y ≤ m.out A x + m.out A y := by
  calc
    _ = ∑ _z ∈ m.succ A y, m.d x y := by simp
    _ ≤ ∑ z ∈ m.succ A y, (m.d x z + m.d y z) :=
      sum_le_sum fun z hz => m.left h (m.ms.1 hz).2
    _ ≤ _ := by
      rw [sum_add_distrib]
      exact add_le_add (sum_le_sum_of_subset_of_nonneg (m.ssub A h)
        (fun _ hz _ => m.nn (m.ms.1 hz).2)) le_rfl

lemma block (A : Finset V) (z : V) :
    m.total (m.pred A z) (m.pred A z) m.d ≤
      (m.pred A z).card * m.inc A z := by
  let B := m.pred A z
  have h : m.total B B m.d ≤ m.total B B (fun i _ => m.d i z) +
      m.total B B (fun _ j => m.d j z) := by
    simp only [total, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j hj
    exact m.left (m.ms.1 hj).2 (m.mp.1 (m.ms.1 hj).1).2
  apply h.trans
  rw [m.flip B B (fun _ j => m.d j z)]
  change _ ≤ (B.card : ℝ) * ∑ i ∈ B, m.d i z
  rw [mul_sum]
  unfold total
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  simp only [sum_const, nsmul_eq_mul, ← add_mul]
  apply mul_le_mul_of_nonneg_right _ (m.nn (m.mp.1 hi).2)
  have hd : Disjoint (m.succ B i) (m.pred B i) := disjoint_left.mpr fun j hs hp =>
    m.irr i (m.tr (m.ms.1 hs).2 (m.mp.1 hp).2)
  have hsub : m.succ B i ∪ m.pred B i ⊆ B :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have hk := card_le_card hsub
  rw [card_union_of_disjoint hd] at hk
  exact_mod_cast hk

def cnt (U : Finset V) (z : V) : ℝ := (m.succ U z).card
def wt (U : Finset V) (z : V) : ℝ := (m.cnt U z)⁻¹
lemma weightNN (U : Finset V) (z : V) : 0 ≤ m.wt U z := by
  unfold wt cnt
  positivity

lemma sum_ite_irrel_of_zero_right (p : Prop) [Decidable p] (s : Finset V) (f : V → ℝ) :
    (∑ x ∈ s, if p then f x else 0) = if p then ∑ x ∈ s, f x else 0 := by
  by_cases h : p <;> simp [h]

lemma collect (H T U : Finset V) (hh : ∀ y ∈ H, 1 ≤ ∑ z ∈ m.succ T y, m.wt U z) :
    m.total H H m.d ≤ ∑ z ∈ T, (m.pred H z).card * m.wt U z * m.inc H z := by
  calc
    _ ≤ ∑ i ∈ H, ∑ j ∈ m.succ H i, ∑ z ∈ m.succ T j, m.wt U z * m.d i j := by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j hj
      rw [← sum_mul]
      exact le_mul_of_one_le_left (m.nn (m.ms.1 hj).2) (hh j (m.ms.1 hj).1)
    _ = ∑ z ∈ T, m.wt U z * m.total (m.pred H z) (m.pred H z) m.d := by
      simp only [succ, sum_filter]
      simp_rw [← sum_ite_irrel_of_zero_right]
      simp_rw [sum_comm (s := H) (t := T)]
      apply sum_congr rfl
      intro z _
      simp only [total, pred, succ, filter_filter, sum_filter, mul_sum, mul_ite, mul_zero]
      apply sum_congr rfl
      intro i _
      by_cases hi : m.r i z
      · simp only [if_pos hi, ← ite_and]
        apply sum_congr rfl
        intro j _
        simp only [and_comm]
      · rw [if_neg hi]
        apply sum_eq_zero
        intro j _
        simp only [← ite_and, if_neg (show ¬ (m.r i j ∧ m.r j z) from
          fun he => hi (m.tr he.1 he.2))]
    _ ≤ _ := by
      apply sum_le_sum
      intro z _
      rw [mul_comm _ (m.wt U z), mul_assoc]
      exact mul_le_mul_of_nonneg_left (m.block H z) (m.weightNN U z)

def Ideal (L : Finset V) : Prop := ∀ ⦃i j⦄, j ∈ L → m.r i j → i ∈ L
def Good (L U : Finset V) : Prop :=
  ∀ z ∈ L, (m.pred L z).card ≤ (m.succ U z).card

lemma pieces {L U : Finset V} (hl : m.Ideal L) :
    ∃ H T, Disjoint H T ∧ H ∪ T = L ∧ m.Ideal H ∧
    (∀ y ∈ H, 1 ≤ ∑ z ∈ m.succ T y, m.wt U z) ∧
    (∀ y ∈ T, (∑ z ∈ m.succ T y, m.wt U z) ≤ 1) := by
  let q := fun v => ∑ z ∈ m.succ L v, m.wt U z
  let H := L.filter fun v => 1 ≤ q v
  let T := L \ H
  have hsub : H ⊆ L := filter_subset _ _
  have tsub : T ⊆ L := sdiff_subset
  have mono : ∀ {i j}, m.r i j → q j ≤ q i := fun {i j} e =>
    sum_le_sum_of_subset_of_nonneg (m.ssub L e) (fun z _ _ => m.weightNN U z)
  refine ⟨H,T,disjoint_sdiff_self_right,union_sdiff_of_subset hsub,?_,?_,?_⟩
  · intro i j hj e
    obtain ⟨hj',he⟩ := mem_filter.1 hj
    exact mem_filter.2 ⟨hl hj' e, he.trans (mono e)⟩
  · intro y hy
    obtain ⟨v,hv,hyv,hm⟩ := m.extend hy
    apply (mem_filter.1 hv).2.trans
    apply sum_le_sum_of_subset_of_nonneg _ (fun z _ _ => m.weightNN U z)
    intro z hz
    obtain ⟨hz',e⟩ := m.ms.1 hz
    exact m.ms.2 ⟨mem_sdiff.2 ⟨hz',fun hzH => hm z hzH e⟩,
      hyv.elim (fun eq => eq.symm ▸ e) (fun r => m.tr r e)⟩
  · intro y hy
    have hq : q y < 1 := lt_of_not_ge fun h => (mem_sdiff.1 hy).2
      (mem_filter.2 ⟨tsub hy,h⟩)
    apply le_trans _ hq.le
    apply sum_le_sum_of_subset_of_nonneg _ (fun z _ _ => m.weightNN U z)
    exact fun z hz => m.ms.2 ⟨tsub (m.ms.1 hz).1,(m.ms.1 hz).2⟩

def price (H U : Finset V) (z : V) := 1 + (m.pred H z).card * m.wt U z

lemma cBound {L U : Finset V} (g : m.Good L U) (hy : y ∈ L) :
    (m.pred L y).card * m.wt U y ≤ 1 := by
  unfold wt cnt
  by_cases h : (m.succ U y).card = 0
  · simp [h]
  rw [← div_eq_mul_inv]
  exact (div_le_one (by positivity)).2 (by exact_mod_cast g y hy)

lemma priceB {H T U : Finset V} (g : m.Good (H ∪ T) U) (hy : y ∈ T) :
    0 ≤ m.price H U y ∧ m.price H U y ≤ 2 := by
  have hy' := mem_union_right H hy
  have hs : m.pred H y ⊆ m.pred (H ∪ T) y :=
    fun z hz => m.mp.2 ⟨mem_union_left _ (m.mp.1 hz).1,(m.mp.1 hz).2⟩
  have hf := m.weightNN U y
  unfold price
  have hm := (mul_le_mul_of_nonneg_right
    (Nat.cast_le (α := ℝ) |>.mpr (card_le_card hs)) hf).trans (m.cBound g hy')
  constructor
  · positivity
  · linarith

lemma priceMono {H T U : Finset V} (g : m.Good (H ∪ T) U) (hx : x ∈ T)
    (hy : y ∈ T) (e : m.r x y) : m.price H U x ≤ m.price H U y := by
  have hc : 0 < (m.succ U y).card :=
    lt_of_lt_of_le (Nat.zero_le _ |>.trans_lt (m.pstrict (mem_union_right H hx) e))
      (g y (mem_union_right H hy))
  unfold price wt cnt
  rw [← div_eq_mul_inv, ← div_eq_mul_inv]
  exact add_le_add le_rfl (div_le_div₀ (by positivity)
    (by exact_mod_cast card_le_card (m.psub H e)) (by positivity)
    (by exact_mod_cast card_le_card (m.ssub U e)))

lemma unitBound {L U : Finset V} (g : m.Good L U) (hx : x ∈ L)
    (hy : y ∈ L) (e : m.r x y) :
    m.d x y ≤ m.wt U y * m.out U x + m.wt U y * m.out U y := by
  have hc : 0 < (m.succ U y).card :=
    lt_of_lt_of_le (Nat.zero_le _ |>.trans_lt (m.pstrict hx e)) (g y hy)
  unfold wt cnt
  rw [← mul_add, ← div_eq_inv_mul, le_div_iff₀ (by positivity), mul_comm]
  exact m.outLe e U

lemma terminal {H T U : Finset V} (hd : Disjoint H T)
    (g : m.Good (H ∪ T) U)
    (ht : ∀ y ∈ T, (∑ z ∈ m.succ T y, m.wt U z) ≤ 1) :
    (∑ y ∈ T, m.price H U y * m.out U y) + m.total T T m.d ≤
    3 * ∑ y ∈ T, m.out U y := by
  have he : m.total T T m.d ≤
      m.total T T (fun x y => m.wt U y * m.out U x) +
      m.total T T (fun _ y => m.wt U y * m.out U y) := by
    simp only [total, ← sum_add_distrib]
    exact sum_le_sum fun x hx => sum_le_sum fun y hy =>
      m.unitBound g (mem_union_right H hx) (mem_union_right H (m.ms.1 hy).1) (m.ms.1 hy).2
  apply le_trans (add_le_add le_rfl he)
  rw [m.flip T T (fun _ y => m.wt U y * m.out U y)]
  unfold total
  rw [← sum_add_distrib, ← sum_add_distrib, mul_sum]
  apply sum_le_sum
  intro y hy
  have hc := m.cBound g (mem_union_right H hy)
  have hc' : (m.pred (H ∪ T) y).card = (m.pred H y).card + (m.pred T y).card := by
    unfold pred
    rw [filter_union, card_union_of_disjoint]
    exact Disjoint.mono (filter_subset _ _) (filter_subset _ _) hd
  rw [hc', Nat.cast_add] at hc
  rw [sum_const, nsmul_eq_mul, ← sum_mul]
  unfold price
  have hn := m.outNN U y
  linarith only [mul_le_mul_of_nonneg_right hc hn, mul_le_mul_of_nonneg_right (ht y hy) hn]

lemma emptyEdge {A B : Finset V} (h : ∀ i ∈ A, ∀ j ∈ B, ¬m.r i j)
    (f : V → V → ℝ) : m.total A B f = 0 := by
  apply sum_eq_zero
  intro i hi
  apply sum_eq_zero
  intro j hj
  exact False.elim (h i hi j (m.ms.1 hj).1 (m.ms.1 hj).2)

lemma outSplit (hd : Disjoint A B) (x : V) :
    m.out (A ∪ B) x = m.out A x + m.out B x := by
  unfold out succ
  rw [filter_union,sum_union]
  exact Disjoint.mono (filter_subset _ _) (filter_subset _ _) hd

lemma incSplit (hd : Disjoint A B) (x : V) :
    m.inc (A ∪ B) x = m.inc A x + m.inc B x := by
  unfold inc pred
  rw [filter_union,sum_union]
  exact Disjoint.mono (filter_subset _ _) (filter_subset _ _) hd

lemma weighted {H T U : Finset V} (g : m.Good (H ∪ T) U) :
    (∑ y ∈ T, m.price H U y * m.out T y) ≤
    (∑ y ∈ T, m.price H U y * m.inc T y) := by
  have h : m.total T T (fun i j => m.price H U i * m.d i j) ≤
      m.total T T (fun i j => m.price H U j * m.d i j) :=
    sum_le_sum fun x hx => sum_le_sum fun y hy => mul_le_mul_of_nonneg_right
      (m.priceMono g hx (m.ms.1 hy).1 (m.ms.1 hy).2) (m.nn (m.ms.1 hy).2)
  rw [m.flip T T (fun i j => m.price H U j * m.d i j)] at h
  simpa only [total,out,inc,mul_sum] using h

lemma localPrice {H T U : Finset V} (hd : Disjoint H T) (he : Disjoint (H ∪ T) U)
    (hu : H ∪ T ∪ U = univ) (hl : m.Ideal (H ∪ T)) (hi : m.Ideal H)
    (g : m.Good (H ∪ T) U) (hy : y ∈ T) :
    m.price H U y * m.inc H y ≤
      m.price H U y * m.out U y + 2 * max (-m.bal y) 0 +
      (m.price H U y * m.out T y - m.price H U y * m.inc T y) := by
  have hz : m.inc U y = 0 := by
    apply sum_eq_zero
    intro x hx
    exact False.elim (disjoint_left.1 he (hl (mem_union_right H hy) (m.mp.1 hx).2) (m.mp.1 hx).1)
  have ho : m.out H y = 0 := by
    apply sum_eq_zero
    intro z hz'
    exact False.elim (disjoint_left.1 hd (hi (m.ms.1 hz').1 (m.ms.1 hz').2) hy)
  obtain ⟨h1,h2⟩ := m.priceB g hy
  have hb : m.price H U y * (-m.bal y) ≤ 2 * max (-m.bal y) 0 :=
    (mul_le_mul_of_nonneg_left (le_max_left _ _) h1).trans
      (mul_le_mul_of_nonneg_right h2 (le_max_right _ _))
  have eq : m.bal y = m.out T y + m.out U y - (m.inc H y + m.inc T y) := by
    unfold bal
    rw [←hu, outSplit, incSplit, outSplit, incSplit, ho, hz,zero_add,add_zero]
    all_goals assumption
  rw [eq] at hb ⊢
  linarith only [hb]

lemma side {L U : Finset V} (hd : Disjoint L U) (hu : L ∪ U = univ)
    (hl : m.Ideal L) (g : m.Good L U) :
    m.total L L m.d ≤ 3 * m.total L U m.d + 2 * ∑ y ∈ L, max (-m.bal y) 0 := by
  obtain ⟨H,T,hd',rfl,hi,hh,ht⟩ := m.pieces (U := U) hl
  have h0 : m.total T H m.d = 0 := m.emptyEdge
    (fun _ hx _ hy e => disjoint_left.1 hd' (hi hy e) hx) _
  rw [m.unionL hd', m.unionR hd', m.unionR hd', h0,zero_add]
  have hsum : m.total H H m.d + m.total H T m.d ≤ ∑ y ∈ T, m.price H U y * m.inc H y := by
    apply le_trans (add_le_add (m.collect H T U hh) le_rfl)
    rw [flip, ←sum_add_distrib]
    apply sum_le_sum
    intro y _
    unfold price inc
    exact le_of_eq (by ring)
  have hcost := sum_le_sum (s := T) (fun y hy => m.localPrice hd' hd hu hl hi g hy)
  rw [sum_add_distrib,sum_add_distrib,sum_sub_distrib,← mul_sum] at hcost
  have hmoney := m.terminal hd' g ht
  have hineq := m.weighted g
  have hnn : 0 ≤ m.total H U m.d := sum_nonneg fun i _ => m.outNN U i
  have hnn' : 0 ≤ ∑ y ∈ H, max (-m.bal y) 0 := sum_nonneg fun _ _ => le_max_right _ _
  rw [m.unionL hd', sum_union hd']
  change _ ≤ 3 * (m.total H U m.d + ∑ y ∈ T, m.out U y) + _
  linarith only [hsum,hcost,hmoney,hineq,hnn,hnn']

lemma goodOfCount {L U : Finset V} (_hd : Disjoint L U) (hu : L ∪ U = univ)
    (h : ∀ z ∈ L, (m.pred univ z).card ≤ (m.succ univ z).card) :
    m.Good L U := by
  intro z hz
  obtain ⟨y,hy,he,hm⟩ := m.extend hz
  have hs : m.succ univ y ⊆ m.succ U y := by
    intro v hv
    obtain ⟨h1,h2⟩ := m.ms.1 hv
    rw [←hu] at h1
    exact m.ms.2 ⟨(mem_union.1 h1).resolve_left (fun hl => hm v hl h2),h2⟩
  have h1 : m.pred L z ⊆ m.pred univ y :=
    (show m.pred L z ⊆ m.pred univ z from
      fun x hx => m.mp.2 ⟨mem_univ _,(m.mp.1 hx).2⟩).trans
      (he.elim (fun e => e ▸ Subset.rfl) (m.psub univ))
  have h2 : m.succ U y ⊆ m.succ U z :=
    he.elim (fun e => e ▸ Subset.rfl) (m.ssub U)
  exact (card_le_card h1).trans ((h y hy).trans (card_le_card (hs.trans h2)))

lemma revTot (L U : Finset V) : m.rev.total U L m.rev.d = m.total L U m.d := by
  rw [m.flip]
  rfl

lemma revBal (y : V) : m.rev.bal y = - m.bal y := by
  change m.inc univ y - m.out univ y = -(m.out univ y - m.inc univ y)
  ring

lemma net {L U : Finset V} (hd : Disjoint L U) (hu : L ∪ U = univ)
    (hl : m.Ideal L) :
    ∑ y ∈ L, m.bal y = m.total L U m.d := by
  have hn : m.total U L m.d = 0 :=
    m.emptyEdge (fun _ hx _ hy e => disjoint_left.1 hd (hl hy e) hx) _
  unfold bal
  rw [sum_sub_distrib]
  change m.total L univ m.d - (∑ y ∈ L, ∑ x ∈ m.pred univ y, m.d x y) = _
  rw [← m.flip univ L m.d, ← hu, m.unionR hd, m.unionL hd, hn, add_zero]
  ring

lemma absolute (L : Finset V) :
    ∑ x ∈ L, |m.bal x| = (∑ x ∈ L, m.bal x) + 2 * ∑ x ∈ L, max (-m.bal x) 0 := by
  rw [mul_sum, ←sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rcases le_total (m.bal x) 0 with h|h
  · rw [abs_of_nonpos h,max_eq_left (neg_nonneg.2 h)]
    ring
  · rw [abs_of_nonneg h,max_eq_right (neg_nonpos.2 h)]
    ring

theorem bound : 2 * m.K ≤ 7 * m.R := by
  let L := univ.filter fun z => (m.pred univ z).card ≤ (m.succ univ z).card
  let U := Lᶜ
  have hd : Disjoint L U := disjoint_compl_right
  have hu : L ∪ U = univ := union_compl _
  have hu' : U ∪ L = univ := (union_comm _ _).trans hu
  have hl : m.Ideal L := by
    intro x y hy e
    exact mem_filter.2 ⟨mem_univ _,(card_le_card (m.psub univ e)).trans
      (((mem_filter.1 hy).2).trans (card_le_card (m.ssub univ e)))⟩
  have hr : m.rev.Ideal U := by
    intro x y hy e
    exact mem_compl.2 fun hx => mem_compl.1 hy (hl hx e)
  have gl := m.goodOfCount hd hu (fun _ hz => (mem_filter.1 hz).2)
  have gr := m.rev.goodOfCount hd.symm hu' (fun _ hz =>
    (lt_of_not_ge (fun h => mem_compl.1 hz (mem_filter.2 ⟨mem_univ _,h⟩))).le)
  have hR : m.R = m.total L U m.d + 2 * (∑ x ∈ L, max (-m.bal x) 0) +
      (m.total L U m.d + 2 * ∑ x ∈ U, max (-m.rev.bal x) 0) := by
    have eq : ∑ x ∈ U, |m.bal x| = ∑ x ∈ U, |m.rev.bal x| := by
      simp only [m.revBal, abs_neg]
    unfold R
    rw [←hu, sum_union hd, eq, m.absolute L, m.rev.absolute U,
      m.net hd hu hl, m.rev.net hd.symm hu' hr,m.revTot]
  have hn : m.total U L m.d = 0 :=
    m.emptyEdge (fun _ hx _ hy e => disjoint_left.1 hd (hl hy e) hx) _
  have hK : m.K = m.total L L m.d + m.total L U m.d + m.total U U m.d := by
    unfold K
    rw [←hu, m.unionL hd,m.unionR hd,m.unionR hd,hn,zero_add]
  have h1 := m.side hd hu hl gl
  have h2 := m.rev.side hd.symm hu' hr gr
  rw [m.revTot,m.revTot] at h2
  have h3 : 0 ≤ ∑ x ∈ L, max (-m.bal x) 0 := sum_nonneg fun _ _ => le_max_right _ _
  have h4 : 0 ≤ ∑ x ∈ U, max (-m.rev.bal x) 0 := sum_nonneg fun _ _ => le_max_right _ _
  linarith only [h1,h2,h3,h4,hK,hR]
end Model

/- A pair of linear orders, from the reference order and the ranking s. -/
variable {X : Type} [Fintype X] [LinearOrder X]

def inversions (s : X ≃ X) (d : X → X → ℝ)
    (nn : ∀ i j, 0 ≤ d i j) (sym : ∀ i j, d i j = d j i)
    (tri : ∀ i j k, d i j ≤ d i k + d k j) : Model X where
  r i j := i < j ∧ s j < s i
  d := d
  irr i h := lt_irrefl i h.1
  tr h h' := ⟨lt_trans h.1 h'.1,lt_trans h'.2 h.2⟩
  nn _ := nn _ _
  left := by
    intro i j k _ _
    rw [sym j k]
    exact tri i j k
  right := by
    intro i j k _ _
    rw [sym i j]
    exact tri j k i

def Kendall (s : X ≃ X) (d : X → X → ℝ) :=
  ∑ i, ∑ j with i < j ∧ s j < s i, d i j

def Footrule (s : X ≃ X) (d : X → X → ℝ) :=
  ∑ i, |(∑ j with s j ≤ s i, d i j) - (∑ j with j ≤ i, d i j)|

theorem metricFootrule (s : X ≃ X) (d : X → X → ℝ)
    (nn : ∀ i j, 0 ≤ d i j) (sym : ∀ i j, d i j = d j i)
    (tri : ∀ i j k, d i j ≤ d i k + d k j) :
    2 * Kendall s d ≤ 7 * Footrule s d := by
  let m := inversions s d nn sym tri
  have hk : Kendall s d = m.K := by
    simp [Kendall, Model.K, Model.total,Model.succ, m, inversions]
  have hr : Footrule s d = m.R := by
    unfold Footrule Model.R
    apply sum_congr rfl
    intro i _
    congr 1
    simp only [Model.bal, Model.out, Model.inc,Model.pred,Model.succ,
      m, inversions, sum_filter, ←sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    rw [sym j i]
    rcases lt_trichotomy i j with hij|hij|hij
    · rcases le_or_gt (s j) (s i) with hj|hj
      · have hs := lt_of_le_of_ne hj (fun he => hij.ne (s.injective he.symm))
        simp [hij, hij.not_ge,hij.asymm,hj,hs]
      · simp [hij,hij.not_ge,hij.asymm,hj.not_ge,hj.asymm]
    · subst j
      simp
    · rcases le_or_gt (s i) (s j) with hj|hj
      · have hs := lt_of_le_of_ne hj (fun he => hij.ne (s.injective he.symm))
        simp [hij,hij.le,hij.asymm, hs,hs.not_ge]
      · simp [hij,hij.le,hij.asymm,hj.le,hj.asymm]
  rw [hk,hr]
  exact m.bound

#print axioms metricFootrule
end InversionBound
