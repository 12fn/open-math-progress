import Coefficients

open Finset
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false

namespace InversionBound

namespace Model
variable {V : Type} [Fintype V] (m : Model V)

def frac (L U : Finset V) (x : V) := (m.pred L x).card * m.wt U x
def mass (U B : Finset V) := ∑ z ∈ B, m.wt U z
def qfull (L U : Finset V) (x : V) := m.mass U (m.succ L x)
def Q (L U : Finset V) (x z : V) := m.mass U (m.succ (m.pred L z) x)
def cutQ (L U : Finset V) (x z : V) := min (m.Q L U x z) limit
def D (L U : Finset V) (x : V) :=
  max (1+p*m.frac L U x-p*m.qfull L U x) 0
def charge (L U : Finset V) (x z : V) :=
  (1+m.Q L U x z)*m.D L U x + (∑ i ∈ m.pred L x, m.D L U i) * m.wt U x

variable {L U W : Finset V} {x y z : V}

lemma massNN (U B : Finset V) : 0 ≤ m.mass U B :=
  sum_nonneg fun z _ => m.weightNN U z

lemma massLe {A B : Finset V} (U : Finset V) (h : A ⊆ B) :
    m.mass U A ≤ m.mass U B :=
  sum_le_sum_of_subset_of_nonneg h (fun z _ _ => m.weightNN U z)

lemma subQ (L U : Finset V) (x z : V) : m.Q L U x z ≤ m.qfull L U x := by
  apply m.massLe
  intro i hi
  exact m.ms.2 ⟨(m.mp.1 (m.ms.1 hi).1).1,(m.ms.1 hi).2⟩

lemma fracNN (L U : Finset V) (x : V) : 0 ≤ m.frac L U x := by
  unfold frac
  exact mul_nonneg (by positivity) (m.weightNN U x)

lemma wtMono (U : Finset V) (e : m.r x y) (hy : 0 < (m.succ U y).card) :
    m.wt U x ≤ m.wt U y := by
  unfold wt cnt
  rw [← one_div, ← one_div]
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast card_le_card (m.ssub U e))

lemma cancel (W U : Finset V) :
    ∑ i ∈ W, m.qfull W U i = ∑ i ∈ W, m.frac W U i := by
  change m.total W W (fun _ i => m.wt U i) = _
  rw [m.flip]
  simp only [sum_const,nsmul_eq_mul,frac]

lemma before (hw : W ⊆ m.pred L x) (hy : y ∈ W)
    (hc : 0 < (m.succ U x).card) :
    m.frac L U y - m.frac W U y ≤ m.frac L U x - W.card * m.wt U x := by
  have e := (m.mp.1 (hw hy)).2
  have hs : m.pred W y ⊆ m.pred L y :=
    fun i hi => m.mp.2 ⟨(m.mp.1 (hw (m.mp.1 hi).1)).1,(m.mp.1 hi).2⟩
  have hd : m.pred L y \ m.pred W y ⊆ m.pred L x \ W := by
    intro i hi
    obtain ⟨h1,h2⟩ := mem_sdiff.1 hi
    exact mem_sdiff.2 ⟨m.psub _ e h1,fun h => h2 (m.mp.2 ⟨h,(m.mp.1 h1).2⟩)⟩
  have he : ((m.pred L y).card : ℝ) - (m.pred W y).card ≤
      (m.pred L x).card - (W.card : ℝ) := by
    have h := card_le_card hd
    rw [card_sdiff_of_subset hs,card_sdiff_of_subset hw] at h
    have h' := Nat.cast_le (α:=ℝ) |>.mpr h
    rw [Nat.cast_sub (card_le_card hs),Nat.cast_sub (card_le_card hw)] at h'
    exact h'
  unfold frac
  rw [←sub_mul,←sub_mul]
  exact mul_le_mul he (m.wtMono U e hc) (m.weightNN U y)
    (sub_nonneg.2 (by exact_mod_cast card_le_card hw))

lemma after (hw : W ⊆ m.pred L x) (hy : y ∈ W) (U : Finset V) :
    m.qfull W U y + m.qfull L U x ≤ m.qfull L U y := by
  have e := (m.mp.1 (hw hy)).2
  have hd : Disjoint (m.succ W y) (m.succ L x) := by
    apply disjoint_left.mpr
    intro i h1 h2
    exact m.irr x (m.tr (m.ms.1 h2).2 (m.mp.1 (hw (m.ms.1 h1).1)).2)
  have hs : m.succ W y ∪ m.succ L x ⊆ m.succ L y :=
    union_subset (fun i hi => m.ms.2 ⟨(m.mp.1 (hw (m.ms.1 hi).1)).1,(m.ms.1 hi).2⟩)
      (m.ssub L e)
  simpa only [qfull,mass,sum_union hd] using m.massLe U hs

lemma coeff (g : m.Good L U) (hx : x ∈ L) (hz : z ∈ U) (e : m.r x z) :
    m.charge L U x z ≤ coef (m.frac L U x) (m.cutQ L U x z) := by
  let W := (m.pred L x).filter fun y => 0 < m.D L U y
  have hw : W ⊆ m.pred L x := filter_subset _ _
  have hc : 0 < (m.succ U x).card := card_pos.2 ⟨z,m.ms.2 ⟨hz,e⟩⟩
  let w := W.card * m.wt U x
  have hd : ∑ y ∈ m.pred L x, m.D L U y = ∑ y ∈ W, m.D L U y := by
    symm
    apply sum_subset hw
    intro i hi hni
    exact le_antisymm (le_of_not_gt (fun h => hni (mem_filter.2 ⟨hi,h⟩))) (le_max_right _ _)
  have hf : ∑ y ∈ W, m.D L U y ≤
      ∑ y ∈ W, ((1+p*(m.frac L U x-w)-p*m.Q L U x z)
        + p*m.frac W U y - p*m.qfull W U y) := by
    apply sum_le_sum
    intro y hy
    have hy' : 0 < m.D L U y := (mem_filter.1 hy).2
    unfold D at hy' ⊢
    rw [max_eq_left (by exact le_of_lt (lt_of_not_ge fun h =>
      (ne_of_gt hy') (max_eq_right h)))]
    unfold w
    linarith only [mul_le_mul_of_nonneg_left (m.before hw hy hc) pp.le,
      mul_le_mul_of_nonneg_left (m.after hw hy U) pp.le,
      mul_le_mul_of_nonneg_left (m.subQ L U x z) pp.le]
  rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,← mul_sum,
    m.cancel W U] at hf
  apply scalarOne _ w (m.Q L U x z) (m.D L U x) _ (m.fracNN L U x) (m.cBound g hx)
    (mul_nonneg (by positivity) (m.weightNN U x))
    (mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hw) (m.weightNN U x))
    (m.massNN _ _)
  · unfold D
    exact max_le_max (by linarith only [mul_le_mul_of_nonneg_left (m.subQ L U x z) pp.le]) le_rfl
  · rw [hd]
    apply le_trans (mul_le_mul_of_nonneg_right hf (m.weightNN U x))
    unfold w
    exact le_of_eq (by ring)

def mid (A : Finset V) (x z : V) := m.succ (m.pred A z) x

lemma cardAdd {A B C : Finset V} (ha : A ⊆ C) (hb : B ⊆ C) (hd : Disjoint A B) :
    (A.card : ℝ) + B.card ≤ C.card := by
  have h := card_le_card (union_subset ha hb)
  rw [card_union_of_disjoint hd] at h
  exact_mod_cast h

lemma midCount (L : Finset V) (e : m.r x z) :
    ((m.pred L x).card : ℝ) + (m.mid L x z).card ≤ (m.pred L z).card :=
  cardAdd (m.psub L e) (filter_subset _ _) (disjoint_left.2 fun i hi hj =>
    m.irr i (m.tr (m.mp.1 hi).2 (m.ms.1 hj).2))

lemma basicWt (U : Finset V) (x : V) :
    ((m.succ U x).card : ℝ) * m.wt U x ≤ 1 := by
  unfold wt cnt
  by_cases h0 : (m.succ U x).card = 0
  · simp [h0]
  rw [mul_inv_cancel₀ (by positivity)]

lemma basicQ (g : m.Good L U) (x z : V) :
    (m.pred L x).card * m.Q L U x z ≤ ((m.mid L x z).card : ℝ) := by
  unfold Q mass
  rw [mul_sum]
  apply le_trans (b := ∑ _i ∈ m.mid L x z, (1:ℝ))
  · apply sum_le_sum
    intro i hi
    obtain ⟨h1,h2⟩ := m.ms.1 hi
    apply le_trans _ (m.cBound g (m.mp.1 h1).1)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card (m.psub L h2))
      (m.weightNN _ _)
  · simp

-- Missing comparisons in an interval are counted once in each orientation.
lemma crossQ (g : m.Good L U) (x z : V) :
    let a : ℝ := (m.pred L x).card
    let Y := m.mid L x z
    let W := m.rev.mid U z x
    a*(a+Y.card)*m.rev.Q U L z x ≤ a*W.card + ((m.succ U x).card-a)*Y.card := by
  intro a Y W
  have ha : 0 ≤ a := by unfold a; positivity
  let F (y w : V) : ℝ := if m.r y w then 0 else 1
  have row (y : V) (hy : y ∈ Y) : ∑ w ∈ W, F y w ≤ (m.succ U x).card - a := by
    have he := (m.ms.1 hy).2
    have hh : W.filter (fun w => ¬m.r y w) ⊆ m.succ U x := by
      intro w hw
      exact (m.rev.ms.1 (mem_filter.1 hw).1).1
    have hd : Disjoint (m.succ U y) (W.filter (fun w => ¬m.r y w)) :=
      disjoint_left.2 fun w hw hw' => (mem_filter.1 hw').2 (m.ms.1 hw).2
    have h1 := cardAdd (m.ssub U he) hh hd
    have h2 : a ≤ (m.succ U y).card := by
      unfold a
      exact_mod_cast (card_le_card (m.psub L he)).trans (g y (m.mp.1 (m.ms.1 hy).1).1)
    have h3 : ∑ w ∈ W, F y w = ((W.filter (fun w => ¬m.r y w)).card : ℝ) := by
      rw [← sum_boole]
      exact sum_congr rfl fun w _ => by simp only [F,ite_not]
    linarith only [h1,h2,h3]
  have col (w : V) (hw : w ∈ W) :
      a*(a+Y.card)*m.rev.wt L w ≤ a + ∑ y ∈ Y, F y w := by
    have he : m.r x w := (m.rev.mp.1 (m.rev.ms.1 hw).1).2
    have hh : m.pred L x ⊆ m.pred L w := m.psub L he
    have hd : Disjoint (m.pred L x) (Y.filter (fun y => m.r y w)) :=
      disjoint_left.2 fun y hy hy' => m.irr y (m.tr (m.mp.1 hy).2
        (m.ms.1 (mem_filter.1 hy').1).2)
    have h1 := cardAdd hh (show Y.filter (fun y => m.r y w) ⊆ m.pred L w by
      intro y hy
      exact m.mp.2 ⟨(m.mp.1 (m.ms.1 (mem_filter.1 hy).1).1).1,(mem_filter.1 hy).2⟩) hd
    have h2 : a + Y.card ≤ ((m.pred L w).card : ℝ) + ∑ y ∈ Y, F y w := by
      have heq : (Y.card : ℝ) = ((Y.filter (fun y => m.r y w)).card : ℝ) + ∑ y ∈ Y, F y w := by
        rw [←sum_boole,←sum_add_distrib]
        calc
          _ = ∑ _y ∈ Y, (1:ℝ) := by simp
          _ = _ := sum_congr rfl fun y _ => by unfold F; split <;> simp
      unfold a
      linarith only [h1,heq]
    have h3 : ((m.pred L w).card : ℝ) * m.rev.wt L w ≤ 1 := m.rev.basicWt L w
    have hn := m.rev.weightNN L w
    have h4 : a * m.rev.wt L w ≤ 1 :=
      (mul_le_mul_of_nonneg_right (by unfold a; exact_mod_cast card_le_card hh) hn).trans h3
    have h5 : 0 ≤ ∑ y ∈ Y, F y w :=
      sum_nonneg fun y _ => by unfold F; split <;> norm_num
    linarith only [mul_le_mul_of_nonneg_right h2 (mul_nonneg ha hn),
      mul_le_mul_of_nonneg_left h3 ha,mul_le_mul_of_nonneg_left h4 h5]
  change a*(a+Y.card)*(∑ w ∈ W, m.rev.wt L w) ≤ _
  rw [mul_sum]
  apply le_trans (sum_le_sum col)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_comm]
  have hs := sum_le_sum row
  rw [sum_const,nsmul_eq_mul] at hs
  linarith only [hs]

lemma orderedQ (g : m.Good L U) (hx : x ∈ L) (hz : z ∈ U) (e : m.r x z)
    (ba : (m.succ U z).card ≤ (m.pred L x).card) :
    m.frac L U x + m.rev.frac U L z ≤
      1/(1+m.cutQ L U x z) + 1/(1+m.rev.cutQ U L z x) := by
  have hx' : 0 < ((m.succ U x).card : ℝ) := by
    exact_mod_cast card_pos.2 (show (m.succ U x).Nonempty from ⟨z,m.ms.2 ⟨hz,e⟩⟩)
  have hz' : 0 < ((m.pred L z).card : ℝ) := by
    exact_mod_cast card_pos.2 (show (m.pred L z).Nonempty from ⟨x,m.mp.2 ⟨hx,e⟩⟩)
  unfold frac wt cnt
  rw [←div_eq_mul_inv,←div_eq_mul_inv]
  apply le_trans _ (add_le_add
    (one_div_le_one_div_of_le (show 0 < 1+m.cutQ L U x z by
      linarith [show 0 ≤ m.cutQ L U x z from le_min (m.massNN _ _) limpos])
      (add_le_add le_rfl (min_le_left _ _)))
    (one_div_le_one_div_of_le (show 0 < 1+m.rev.cutQ U L z x by
      linarith [show 0 ≤ m.rev.cutQ U L z x from le_min (m.rev.massNN _ _) limpos])
      (add_le_add le_rfl (min_le_left _ _))))
  exact incidence _ _ _ _ (m.mid L x z).card (m.rev.mid U z x).card _ _
    (by positivity) (by positivity) (by exact_mod_cast ba) (by exact_mod_cast g x hx)
    hx' hz' (by positivity) (m.massNN _ _) (m.rev.massNN _ _)
    (m.midCount L e) (m.rev.midCount U e) (m.basicQ g x z) (m.crossQ g x z)

lemma edgewise (gl : m.Good L U) (gu : m.rev.Good U L)
    (hx : x ∈ L) (hz : z ∈ U) (e : m.r x z) :
    m.charge L U x z + m.rev.charge U L z x ≤ 4+2*p := by
  apply le_trans (add_le_add (m.coeff gl hx hz e) (m.rev.coeff gu hz hx e))
  apply scalarTwo _ _ _ _ (le_min (m.massNN _ _) limpos) (le_min (m.rev.massNN _ _) limpos)
  rcases le_total (m.succ U z).card (m.pred L x).card with h|h
  · exact m.orderedQ gl hx hz e h
  · rw [add_comm, add_comm (1 / _)]
    exact m.rev.orderedQ gu hz hx e h

lemma avg (L U : Finset V) :
    (∑ j ∈ L, m.qfull L U j * m.inc L j) ≤
    (∑ j ∈ L, m.frac L U j * m.inc L j) := by
  calc
    _ = m.total L L (fun i j => m.qfull L U j * m.d i j) := by
      rw [m.flip]
      simp only [inc,mul_sum]
    _ = ∑ i ∈ L, ∑ j ∈ m.succ L i, ∑ z ∈ m.succ L j, m.wt U z * m.d i j := by
      simp only [total,qfull,mass,sum_mul]
    _ = ∑ z ∈ L, m.wt U z * m.total (m.pred L z) (m.pred L z) m.d := by
      simp only [succ, sum_filter]
      simp_rw [← sum_ite_irrel_of_zero_right]
      conv_lhs =>
        arg 2
        ext i
        rw [sum_comm]
      rw [sum_comm]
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
      unfold frac
      rw [mul_comm _ (m.wt U z), mul_assoc]
      exact mul_le_mul_of_nonneg_left (m.block L z) (m.weightNN U z)

lemma first (L U : Finset V) :
    1 * m.total L L m.d ≤ ∑ y ∈ L, m.D L U y * m.inc L y := by
  have hv : ∑ y ∈ L, (1*m.inc L y + p*(m.frac L U y * m.inc L y)
    - p*(m.qfull L U y * m.inc L y)) ≤ ∑ y ∈ L, m.D L U y * m.inc L y := by
    apply sum_le_sum
    intro y _
    have hn : 0 ≤ m.inc L y := sum_nonneg fun i hi => m.nn (m.mp.1 hi).2
    unfold D
    rw [←mul_assoc p, ←mul_assoc p, ←add_mul, ←sub_mul]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hn
  rw [sum_sub_distrib,sum_add_distrib,←mul_sum,← mul_sum,←mul_sum] at hv
  rw [m.flip]
  unfold inc at *
  have hh := m.avg L U
  unfold inc at hh
  linarith only [hv,mul_le_mul_of_nonneg_left hh pp.le]

lemma weightTri (g : m.Good L U) (hx : x ∈ L) (hy : y ∈ L) (e : m.r x y) :
    m.d x y ≤ m.wt U y * (∑ z ∈ m.succ U y, m.d x z) + m.wt U y * m.out U y := by
  have hc : 0 < (m.succ U y).card :=
    lt_of_lt_of_le (Nat.zero_le _ |>.trans_lt (m.pstrict hx e)) (g y hy)
  unfold wt cnt out
  rw [← mul_add, ← div_eq_inv_mul, le_div_iff₀ (by positivity), mul_comm,
    ← sum_add_distrib]
  apply le_trans (b := ∑ _i ∈ m.succ U y, m.d x y)
  · simp
  · exact sum_le_sum fun _ hz => m.left e (m.ms.1 hz).2

lemma interchange (_hx : x ∈ L) (U : Finset V) :
    (∑ y ∈ m.succ L x, m.wt U y * ∑ z ∈ m.succ U y, m.d x z) =
    (∑ z ∈ m.succ U x, m.Q L U x z * m.d x z) := by
  simp only [Q,mass,mul_sum,sum_mul,succ,pred,filter_filter,sum_filter,
    ←sum_ite_irrel_of_zero_right]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro y _
  by_cases h : m.r x y
  · by_cases h' : m.r y z
    · simp [h,h',m.tr h h']
    · simp [h,h']
  · simp [h]

lemma distribute (g : m.Good L U) :
    (∑ x ∈ L, m.D L U x * m.out L x) ≤
    m.total L U (fun x z => m.D L U x * (m.Q L U x z * m.d x z)) +
    (∑ y ∈ L, ((∑ x ∈ m.pred L y, m.D L U x) * m.wt U y) * m.out U y) := by
  have h : (∑ x ∈ L, m.D L U x * m.out L x) ≤
      m.total L L (fun i j => m.D L U i * (m.wt U j * ∑ z ∈ m.succ U j, m.d i z)) +
      m.total L L (fun i j => m.D L U i * (m.wt U j * m.out U j)) := by
    simp only [out,total,mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro x hx
    apply sum_le_sum
    intro y hy
    simp only [← mul_sum,← mul_add]
    rw [sum_add_distrib, mul_add (m.wt U y)]
    exact mul_le_mul_of_nonneg_left (m.weightTri g hx (m.ms.1 hy).1 (m.ms.1 hy).2)
      (le_max_right _ _)
  apply h.trans_eq
  rw [m.flip L L (fun i j => m.D L U i * (m.wt U j * m.out U j))]
  congr 1
  · unfold total
    apply sum_congr rfl
    intro x hx
    rw [←mul_sum,←mul_sum, m.interchange hx U]
  · simp only [mul_assoc,sum_mul]

lemma expanded (L U : Finset V) :
    m.total L U (fun x z => m.charge L U x z * m.d x z) =
    (∑ x ∈ L, m.D L U x * m.out U x) +
    m.total L U (fun x z => m.D L U x * (m.Q L U x z * m.d x z)) +
    ∑ y ∈ L, ((∑ x ∈ m.pred L y, m.D L U x) * m.wt U y) * m.out U y := by
  simp only [total,out,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro z _
  unfold charge
  ring

lemma sideNew (hd : Disjoint L U) (hu : L ∪ U = univ) (hl : m.Ideal L)
    (g : m.Good L U) :
    1 * m.total L L m.d ≤ m.total L U (fun x z => m.charge L U x z * m.d x z) +
      (1+p) * ∑ y ∈ L, max (-m.bal y) 0 := by
  apply (m.first L U).trans
  rw [m.expanded]
  have he : ∑ y ∈ L, m.D L U y * m.inc L y ≤
      ∑ y ∈ L, (m.D L U y * m.out U y + m.D L U y * m.out L y + (1+p) * max (-m.bal y) 0) := by
    apply sum_le_sum
    intro y hy
    have hn : m.inc U y = 0 := by
      apply sum_eq_zero
      intro i hi
      exact False.elim (disjoint_left.1 hd (hl hy (m.mp.1 hi).2) (m.mp.1 hi).1)
    have hb : m.bal y = m.out L y + m.out U y - m.inc L y := by
      unfold bal
      rw [←hu, m.outSplit hd, m.incSplit hd, hn, add_zero]
    have hd' : m.D L U y ≤ 1+p := by
      unfold D
      apply max_le _ (by linarith [pp])
      have hf : m.frac L U y ≤ 1 := m.cBound g hy
      have hq : 0 ≤ m.qfull L U y := m.massNN _ _
      linarith only [mul_le_mul_of_nonneg_left hf pp.le,mul_nonneg pp.le hq]
    have h1 : m.D L U y * (-m.bal y) ≤ (1+p) * max (-m.bal y) 0 :=
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (le_max_right _ _)).trans
      (mul_le_mul_of_nonneg_right hd' (le_max_right _ _))
    rw [hb] at h1 ⊢
    linarith only [h1]
  rw [sum_add_distrib,sum_add_distrib,← mul_sum  _ _ (1+p)] at he
  linarith only [he,m.distribute g]

lemma joint (gl : m.Good L U) (gu : m.rev.Good U L) :
    m.total L U (fun x z => m.charge L U x z * m.d x z) +
    m.rev.total U L (fun z x => m.rev.charge U L z x * m.rev.d z x)
      ≤ (4+2*p) * m.total L U m.d := by
  rw [m.rev.flip]
  change _ + m.total L U (fun x z => m.rev.charge U L z x * m.d x z) ≤ _
  simp only [total,←sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro x hx
  apply sum_le_sum
  intro z hz
  rw [←add_mul]
  exact mul_le_mul_of_nonneg_right (m.edgewise gl gu hx (m.ms.1 hz).1 (m.ms.1 hz).2)
    (m.nn (m.ms.1 hz).2)
theorem refined : 2 * m.K ≤ (5+2*p) * m.R := by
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
  have h1 := m.sideNew hd hu hl gl
  have h2 := m.rev.sideNew hd.symm hu' hr gr
  rw [m.revTot] at h2
  have h3 : 0 ≤ ∑ x ∈ L, max (-m.bal x) 0 := sum_nonneg fun _ _ => le_max_right _ _
  have h4 : 0 ≤ ∑ x ∈ U, max (-m.rev.bal x) 0 := sum_nonneg fun _ _ => le_max_right _ _
  linarith only [h1,h2,h3,h4,hK,hR,m.joint gl gr,
    mul_nonneg pp.le h3,mul_nonneg pp.le h4,congrArg (fun a : ℝ => p*a) hR]
end Model

variable {X : Type} [Fintype X] [LinearOrder X]
theorem metricRefined (s : X ≃ X) (d : X → X → ℝ)
    (nn : ∀ i j, 0 ≤ d i j) (sym : ∀ i j, d i j = d j i)
    (tri : ∀ i j k, d i j ≤ d i k + d k j) :
    2 * Kendall s d ≤ (5+2*p) * Footrule s d := by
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
  exact m.refined

theorem metricImproved (s : X ≃ X) (d : X → X → ℝ)
    (nn : ∀ i j, 0 ≤ d i j) (sym : ∀ i j, d i j = d j i)
    (tri : ∀ i j k, d i j ≤ d i k + d k j) :
    Kendall s d ≤ (2 + Real.sqrt 2 / 2) * Footrule s d := by
  have ht := metricRefined s d nn sym tri
  unfold p at ht
  linarith only [ht]

#print axioms metricImproved
#print axioms metricRefined
end InversionBound
