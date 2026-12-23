import Prefix

open Finset
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace InversionBound
namespace Table

lemma layers {X : Type} (S : Finset X) (x v : X → ℝ)
    (hb : ∀ i ∈ S, 0 ≤ x i ∧ x i ≤ 1)
    (hu : ∀ t : ℝ, 0 ≤ t → t < 1 → ∑ i ∈ S, (if t < x i then v i else 0) ≤ 0) :
    ∑ i ∈ S, x i * v i ≤ 0 := by
  induction S using Finset.strongInductionOn generalizing x with
  | _ S ih =>
    obtain he|he := S.eq_empty_or_nonempty
    · simp [he]
    obtain ⟨j,hj,hm⟩ := S.exists_min_image x he
    have hn := (hb j hj).1
    have hsmall : ∑ i ∈ S.erase j, (x i - x j)*v i ≤ 0 := by
      apply ih _ (erase_ssubset hj) (fun i => x i - x j)
      · intro i hi
        have h := (mem_erase.1 hi).2
        exact ⟨sub_nonneg.2 (hm i h), (sub_le_self _ hn).trans (hb i h).2⟩
      intro t ht _
      simp only [lt_sub_iff_add_lt]
      by_cases h : t+x j < 1
      · have hg := hu (t+x j) (add_nonneg ht hn) h
        rw [←sum_erase_add _ _ hj, if_neg (show ¬t+x j < x j by linarith),add_zero] at hg
        exact hg
      apply sum_nonpos
      intro i hi
      rw [if_neg (by linarith [(hb i (mem_erase.1 hi).2).2])]
    have hx : ∑ i ∈ S, (x i - x j)*v i ≤ 0 := by
      rw [←sum_erase_add _ _ hj,sub_self,zero_mul,add_zero]
      exact hsmall
    have hz : x j * ∑ i ∈ S, v i ≤ 0 := by
      rcases hn.eq_or_lt with h|h
      · rw [←h,zero_mul]
      have h0 := hu 0 le_rfl zero_lt_one
      have heq : ∑ i ∈ S, (if 0 < x i then v i else 0) = ∑ i ∈ S, v i :=
        sum_congr rfl fun i hi => if_pos (h.trans_le (hm i hi))
      rw [heq] at h0
      exact mul_nonpos_of_nonneg_of_nonpos hn h0
    simp only [sub_mul,sum_sub_distrib,←mul_sum] at hx
    linarith only [hx,hz]

variable {X : Type} [Fintype X] [LinearOrder X] (c : Table X) (r s : X ≃ X)

def app (D : X → X → ℝ) (f : X → ℝ) (i : X) := ∑ k, D i k * f k

structure InverseSign (H : X → X → ℝ) : Prop where
  left : ∀ f : X → ℝ, app H (app c.d f) = f
  right : ∀ f : X → ℝ, app c.d (app H f) = f
  off : ∀ i k, i ≠ k → 0 ≤ H i k

lemma maximumPrinciple {H : X → X → ℝ} (h : c.InverseSign H) (j : X)
    (u : X → ℝ) (hj : app c.d u j = 0) :
    ∑ i, (if 0 < app c.d u i then c.d j i * u i else 0) ≤ 0 := by
  let f := app c.d u
  let f' := fun i => max (f i) 0
  have h0 : app c.d (app H f') j = 0 := by
    rw [h.right]
    simp [f',f,hj]
  apply le_trans _ h0.le
  apply sum_le_sum
  intro i _
  split
  · next hi =>
    apply mul_le_mul_of_nonneg_left _ (c.nn j i)
    have he : app H f i = u i := congrFun (h.left u) i
    rw [←he]
    apply sum_le_sum
    intro k _
    by_cases hk : i = k
    · subst k
      exact le_of_eq (by unfold f'; rw [max_eq_left (show 0 ≤ f i from hi.le)])
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (h.off _ _ hk)
  · next hi =>
    apply mul_nonneg (c.nn j i)
    apply sum_nonneg
    intro k _
    by_cases hk : i = k
    · subst k
      unfold f'
      rw [max_eq_right (show f i ≤ 0 from le_of_not_gt hi),mul_zero]
    exact mul_nonneg (h.off _ _ hk) (le_max_right _ _)

def Principle : Prop :=
  ∀ (j : X) (u : X → ℝ), app c.d u j = 0 →
    ∑ i, (if 0 < app c.d u i then c.d j i * u i else 0) ≤ 0

def piece (j : X) (t : ℝ) (i : X) :=
  if r i < r j then (1:ℝ) else if i=j then t else 0

lemma pieceB (j : X) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) (i : X) :
    0 ≤ piece r j t i ∧ piece r j t i ≤ 1 := by
  unfold piece
  split <;> [norm_num; split <;> simp [ht,ht']]

lemma pieceApp (i j : X) (t : ℝ) :
    app c.d (piece r j t) i = c.low r i j + c.d i j*t := by
  have he (k : X) : c.d i k * piece r j t k =
      (if r k < r j then c.d i k else 0) + (if k=j then c.d i k*t else 0) := by
    by_cases hk : k=j
    · simp [piece,hk]
    simp [piece,hk,mul_ite]
  simp only [app,he,sum_add_distrib,low,sum_filter,sum_ite_eq',mem_univ,if_true]

lemma sliceTest (i j : X) (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1) :
    c.part r s i j < t ↔ c.val s i < app c.d (piece r j t) i := by
  rw [c.pieceApp]
  unfold part
  have hn := c.nn i j
  split
  · have hh := mul_le_mul_of_nonneg_left ht' hn
    constructor <;> intro <;> linarith
  split
  · constructor
    · intro hh
      rcases hn.eq_or_lt with he|he
      · linarith [show c.d i j * t = 0 by rw [←he,zero_mul]]
      linarith [mul_pos he hh]
    exact fun _ => ht
  rw [div_lt_iff₀ (by linarith)]
  constructor <;> intro <;> linarith

lemma qUpper (i j : X) (h : c.part s r j i < 1) :
    app c.d (c.part s r j) i ≤ c.val s i := by
  unfold app val low
  rw [sum_filter]
  apply sum_le_sum
  intro k _
  split
  · simpa only [mul_one] using mul_le_mul_of_nonneg_left (c.bounds s r j k).2 (c.nn i k)
  · next hk =>
    rcases (not_lt.mp hk).eq_or_lt with he|he
    · rw [s.injective he,c.diag,zero_mul]
    rw [c.late s r j he h,mul_zero]

lemma qLower (i j : X) (h : 0 < c.part s r j i) :
    c.val s i ≤ app c.d (c.part s r j) i := by
  unfold app val low
  rw [sum_filter]
  apply sum_le_sum
  intro k _
  split
  · next hk => rw [c.early s r j hk h,mul_one]
  exact mul_nonneg (c.nn i k) (c.bounds s r j k).1

lemma localCompare (h : c.Principle) (j : X)
    (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1) :
    ∑ i, (if c.part r s i j < t then
      c.d j i * ((if r i < r j then (1:ℝ) else 0) - c.part s r j i) else 0) ≤ 0 := by
  let p := piece r j t
  let q := c.part s r j
  let u := fun i => p i - q i
  have he (i : X) : app c.d u i = app c.d p i - app c.d q i := by
    simp only [u,app,mul_sub,sum_sub_distrib]
  have hz : app c.d u j = 0 := by
    rw [he]
    unfold p q
    rw [c.pieceApp,c.diag,zero_mul,add_zero]
    exact sub_eq_zero.mpr (c.partTotal s r j).symm
  apply le_trans _ (h j u hz)
  apply sum_le_sum
  intro i _
  by_cases hi : i = j
  · subst i
    simp [c.diag]
  have hx : (if r i < r j then (1:ℝ) else 0) - c.part s r j i = u i := by
    simp [u,p,piece,hi,q]
  simp only [hx,c.sliceTest r s i j t ht ht',he]
  change (if c.val s i < app c.d p i then _ else _) ≤ _
  have hb := pieceB r j t ht.le ht' i
  change 0 ≤ p i ∧ p i ≤ 1 at hb
  by_cases h1 : c.val s i < app c.d p i
  · rw [if_pos h1]
    split
    · exact le_rfl
    · next h2 =>
      apply mul_nonpos_of_nonneg_of_nonpos (c.nn _ _)
      by_contra! hu
      have hq : q i < 1 := by unfold u at hu; linarith
      exact h2 (by linarith [show app c.d q i ≤ c.val s i from c.qUpper r s i j hq])
  rw [if_neg h1]
  split
  · next h2 =>
    apply mul_nonneg (c.nn _ _)
    by_contra! hu
    have hq : 0 < q i := by unfold u at hu; linarith
    exact h1 (by linarith [show c.val s i ≤ app c.d q i from c.qLower r s i j hq])
  exact le_rfl

def cross (i j : X) := c.d i j * (1-c.part r s i j) * (1-c.part s r j i)

lemma column (h : c.Principle) (j : X) :
    ∑ i, c.cross r s i j ≤ ∑ i with r j < r i, c.d i j * (1-c.part r s i j) := by
  have ht : ∑ i, (1-c.part r s i j) *
      (c.d j i * ((if r i < r j then (1:ℝ) else 0) - c.part s r j i)) ≤ 0 := by
    apply layers
    · intro i _
      constructor <;> linarith [(c.bounds r s i j).1,(c.bounds r s i j).2]
    intro u hu hu'
    have heq (i : X) : u < 1 - c.part r s i j ↔ c.part r s i j < 1-u := by constructor <;> intro <;> linarith
    simp only [heq]
    exact c.localCompare r s h j (1-u) (by linarith) (by linarith)
  rw [sum_filter,←sub_nonpos,←sum_sub_distrib]
  apply le_trans _ ht
  apply sum_le_sum
  intro i _
  unfold cross
  rw [c.sym j i]
  rcases lt_trichotomy (r i) (r j) with hi|hi|hi
  · rw [if_pos hi,if_neg hi.asymm]
    exact le_of_eq (by ring)
  · rw [r.injective hi,c.diag]
    simp
  rw [if_pos hi,if_neg hi.asymm]
  exact le_of_eq (by ring)

def loss := ∑ i, max (c.val s i - c.val r i) 0

lemma crossBound (h : c.Principle) :
    ∑ i, ∑ j, c.cross r s i j ≤ c.loss s r := by
  rw [sum_comm]
  apply le_trans (sum_le_sum fun j _ => c.column r s h j)
  simp only [sum_filter]
  rw [sum_comm]
  unfold loss
  apply sum_le_sum
  intro i _
  rw [←sum_filter, c.unpaid]

lemma crossBound' (h : c.Principle) :
    ∑ i, ∑ j, c.cross r s i j ≤ c.loss r s := by
  apply le_trans _ (c.crossBound s r h)
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  unfold cross
  rw [c.sym j i,mul_right_comm]

lemma rowCost :
    (∑ i, ∑ j with r i < r j, c.d i j * c.part r s i j) = c.loss r s :=
  sum_congr rfl fun i _ => c.paid r s i

lemma charge :
    (∑ i, ∑ j with r i < r j ∧ s j < s i, c.d i j)
      ≤ c.loss r s + c.loss s r + ∑ i, ∑ j, c.cross r s i j := by
  rw [←c.rowCost r s,←c.rowCost s r]
  simp only [sum_filter]
  rw [sum_comm (f := fun i j =>
    if s i < s j then c.d i j * c.part s r i j else 0)]
  simp only [←sum_add_distrib]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  unfold cross
  rw [c.sym j i]
  have hp := c.bounds r s i j
  have hq := c.bounds s r j i
  have hd := c.nn i j
  by_cases hij : r i < r j ∧ s j < s i
  · rw [if_pos hij,if_pos hij.1,if_pos hij.2]
    linarith only [mul_nonneg (mul_nonneg hd hp.1) hq.1]
  rw [if_neg hij]
  apply add_nonneg _ (mul_nonneg (mul_nonneg hd (sub_nonneg.2 hp.2)) (sub_nonneg.2 hq.2))
  apply add_nonneg
  · split; exacts [mul_nonneg hd hp.1,le_rfl]
  · split; exacts [mul_nonneg hd hq.1,le_rfl]

lemma absDiff (a b : ℝ) : |a-b| = max (a-b) 0 + max (b-a) 0 := by
  rcases le_total a b with hf|hf
  · rw [abs_of_nonpos (by linarith),max_eq_right (by linarith),max_eq_left (by linarith)]
    ring
  rw [abs_of_nonneg (by linarith),max_eq_left (by linarith),max_eq_right (by linarith)]
  ring

theorem byPrinciple (h : c.Principle) :
    2 * Kendall s c.d ≤ 3 * Footrule s c.d := by
  let e := Equiv.refl X
  have hk : Kendall s c.d ≤ c.loss e s + c.loss s e +
      ∑ i, ∑ j, c.cross e s i j := c.charge e s
  have hr : Footrule s c.d = c.loss e s + c.loss s e := by
    unfold Footrule loss
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [c.valInc s,c.valInc e]
    simp only [e,Equiv.refl_apply]
    exact absDiff _ _
  linarith only [hk,hr,c.crossBound e s h,c.crossBound' e s h]

theorem matrixBound {H : X → X → ℝ} (h : c.InverseSign H) :
    2 * Kendall s c.d ≤ 3 * Footrule s c.d :=
  c.byPrinciple s (c.maximumPrinciple h)

#print axioms matrixBound
end Table
end InversionBound
