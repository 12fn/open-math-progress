import Refinement
import Cert2

open Finset
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false

/- The scalar certificate without the bounds on q and r, in the original counts. -/
namespace Scalar

lemma valBox (d : Data) (hq : d.q ≤ 8) (hr : d.r ≤ 8) : d.val ≤ 26/5 := by
  have hz := d.zy.trans d.y1
  have hy := d.z0.trans d.zy
  have h := boxAll d (by push_cast; linarith [d.b0]) (by push_cast; linarith [d.b1])
    (by push_cast; linarith [d.a0]) (by push_cast; linarith [d.a1])
    (by push_cast; linarith) (by push_cast; linarith [d.y1])
    (by push_cast; linarith [d.z0]) (by push_cast; linarith)
    (by push_cast; linarith [d.q0]) (by push_cast; linarith)
    (by push_cast; linarith [d.r0]) (by push_cast; linarith)
  unfold top at h
  push_cast at h
  linarith only [h]

lemma bzNN (d : Data) : 0 ≤ d.b*d.z ∧ d.b*d.z ≤ 1 :=
  ⟨mul_nonneg d.b0 d.z0, mul_le_one₀ d.b1 d.z0 (d.zy.trans d.y1)⟩

lemma valQ (d : Data) (hr : d.r ≤ 8) : d.val ≤ 26/5 := by
  by_cases hq : d.q ≤ 8
  · exact valBox d hq hr
  have hq' := lt_of_not_ge hq
  have hy := d.z0.trans d.zy
  have h8 : 8*d.y ≤ d.q*d.y := mul_le_mul_of_nonneg_right hq'.le hy
  have hy6 : d.y ≤ 1/6 := by linarith only [h8,d.qy,hy]
  have hF : d.F1 = 0 := le_antisymm (d.F1h.trans
    (mul_nonpos_of_nonneg_of_nonpos d.w10 (by linarith [d.a1,d.w10]))) d.F10
  have hm : max (1+7/16*d.a-7/16*d.q) 0 = 0 := max_eq_right (by linarith [d.a1])
  have hm' : max (1+7/16*d.a-7/16*5) 0 = 0 := max_eq_right (by linarith [d.a1])
  let e : Data := { d with
    q := 5, Q1 := 0, F1 := 0, w1 := 0, k1 := 0, y := 1/6, s := 1, t := 1
    zy := d.zy.trans hy6
    y1 := by norm_num
    q0 := by norm_num
    qy := by norm_num
    ra := by
      have h := mul_nonneg (mul_nonneg d.a0 (sub_nonneg.2 d.b1)) (sub_nonneg.2 hy6)
      linarith only [d.ra,h]
    sb := d.b1
    s1 := le_rfl
    sq := by linarith only [d.a1]
    ta := d.a1
    qt := by norm_num
    Q10 := le_rfl
    Q1h := by rw [zero_mul]; exact mul_nonneg (by linarith [(bzNN d).2]) (by norm_num)
    k10 := le_rfl
    k1h := by rw [zero_mul]; linarith [(bzNN d).2]
    F10 := le_rfl
    w10 := le_rfl
    w1a := d.a0
    F1h := by rw [zero_mul] }
  have h := valBox e (show (5:ℝ) ≤ 8 by norm_num) hr
  have he : e.val = d.val := by
    unfold Data.val
    change 1 + max (1+7/16*d.a-7/16*5) 0*(1+0) + 0*0 + _ + _ = _
    rw [hm,hm',hF]
    ring
  exact he ▸ h

lemma valAll (d : Data) : d.val ≤ 26/5 := by
  by_cases hr : d.r ≤ 8
  · exact valQ d hr
  have hr' := lt_of_not_ge hr
  have hz := (bzNN d).2
  have ha : 5*d.a ≤ d.r*d.a := mul_le_mul_of_nonneg_right (by linarith) d.a0
  have hF : d.F2 = 0 := le_antisymm (d.F2h.trans
    (mul_nonpos_of_nonneg_of_nonpos d.w20 (by linarith [d.w20]))) d.F20
  have hm : max (1+7/16*(d.b*d.z)-7/16*d.r) 0 = 0 := max_eq_right (by linarith)
  have hm' : max (1+7/16*(d.b*d.z)-7/16*5) 0 = 0 := max_eq_right (by linarith)
  let e : Data := { d with
    r := 5, Q2 := 0, F2 := 0, w2 := 0
    r0 := by norm_num
    ra := by linarith only [d.ra,ha]
    ru := ha.trans d.ru
    Q20 := le_rfl
    Q2h := by rw [zero_mul]; exact mul_nonneg (by linarith [d.a1]) (by norm_num)
    F20 := le_rfl
    w20 := le_rfl
    w2b := (bzNN d).1
    F2h := by rw [zero_mul] }
  have h := valQ e (show (5:ℝ) ≤ 8 by norm_num)
  have he : e.val = d.val := by
    unfold Data.val
    change _ + max (1+7/16*(d.b*d.z)-7/16*5) 0*(1+0) + d.k2*0 = _
    rw [hm,hm',hF]
    ring
  exact he ▸ h

lemma counts {A B X Z Y W q r t Q1 Q2 k1 k2 F1 F2 w1 w2 : ℝ}
    (hB : 0 ≤ B) (hBA : B ≤ A) (hX : 0 < X) (hZ : 0 < Z) (hAX : A ≤ X)
    (hY : 0 ≤ Y) (hW : 0 ≤ W) (hXW : B+W ≤ X) (hZY : A+Y ≤ Z) (hqY : A*q ≤ Y)
    (hr : A*(A+Y)*r ≤ A*W+(X-A)*Y) (q0 : 0 ≤ q) (r0 : 0 ≤ r)
    (hqX : Y ≤ X*q) (hrZ : W ≤ Z*r) (tB : B ≤ t) (tA : t ≤ A) (tq : Y ≤ q*(X-A+t))
    (hqz : Y = 0 → q = 0) (hrz : W = 0 → r = 0)
    (Q10 : 0 ≤ Q1) (Q20 : 0 ≤ Q2) (k10 : 0 ≤ k1) (k20 : 0 ≤ k2)
    (F10 : 0 ≤ F1) (F20 : 0 ≤ F2) (w10 : 0 ≤ w1) (w20 : 0 ≤ w2)
    (Q1h : Q1*(7+9*(B*(1-B/Z/2)+(A-B)^2/(2*A)+Y/(A*(A+Y))*((t^2-B^2)/2))*(q/Y)) ≤ (16-9*(B/Z))*q)
    (Q2h : Q2*(7+9*(A*(1-A/X/2))*(r/W)) ≤ (16-9*(A/X))*r)
    (k1h : k1*(7+9*(B*(1-B/Z/2)+(A-B)^2/(2*A)+Y/(A*(A+Y))*((t^2-B^2)/2))/X) ≤ 16-9*(B/Z))
    (k2h : k2*(7+9*(A*(1-A/X/2))/Z) ≤ 16-9*(A/X))
    (w1a : w1 ≤ A/X) (w2b : w2 ≤ B/Z)
    (F1h : F1 ≤ w1*(1+7/16*(A/X)-7/16*q-7/16*w1)) (F2h : F2 ≤ w2*(1+7/16*(B/Z)-7/16*r-7/16*w2)) :
    1 + max (1+7/16*(A/X)-7/16*q) 0*(1+Q1) + k1*F1 + max (1+7/16*(B/Z)-7/16*r) 0*(1+Q2) + k2*F2 ≤ 26/5 := by
  rcases (hB.trans hBA).eq_or_lt with hA | hA
  · subst hA
    obtain rfl : B = 0 := le_antisymm hBA hB
    obtain rfl : t = 0 := le_antisymm tA tB
    simp only [zero_div,mul_zero,zero_mul,sub_zero,add_zero] at *
    let d : Data := {
      b := 0, a := 0, y := 0, z := 0, q := q, r := r, s := 0, t := 0, u := 0
      Q1 := Q1, Q2 := Q2, k1 := k1, k2 := k2, F1 := F1, F2 := F2, w1 := w1, w2 := w2
      b0 := le_rfl, b1 := zero_le_one, a0 := le_rfl, a1 := zero_le_one
      z0 := le_rfl, zy := le_rfl, y1 := zero_le_one, q0 := q0
      qy := by norm_num
      r0 := r0
      ra := by norm_num
      sb := le_rfl
      s1 := zero_le_one
      sq := by norm_num
      ta := le_rfl
      qt := by norm_num
      uz := le_rfl
      ru := by norm_num
      Q10 := Q10
      Q1h := by norm_num at Q1h ⊢; exact Q1h
      Q20 := Q20
      Q2h := by norm_num at Q2h ⊢; exact Q2h
      k10 := k10
      k1h := by norm_num at k1h ⊢; exact k1h
      k20 := k20
      k2h := by norm_num at k2h ⊢; exact k2h
      F10 := F10, w10 := w10, w1a := w1a
      F1h := by norm_num at F1h ⊢; exact F1h
      F20 := F20, w20 := w20
      w2b := by norm_num at w2b ⊢; exact w2b
      F2h := by norm_num at F2h ⊢; exact F2h }
    have h := valAll d
    unfold Data.val at h
    norm_num [d] at h ⊢
    exact h
  have hAY : 0 < A+Y := by linarith
  have hbz : B/A*(A/Z) = B/Z := by field_simp
  have hba : B/A*(A/X) = B/X := by field_simp
  have hG : B*(1-B/Z/2)+(A-B)^2/(2*A)+Y/(A*(A+Y))*((t^2-B^2)/2) =
      (1+(B/A)^2*(A/(A+Y)-A/Z)+(1-A/(A+Y))*(t/A)^2)/2*A := by field_simp; ring
  have hQ1 : Y = 0 → Q1 = 0 := by
    intro h
    rw [hqz h,h,div_zero,mul_zero,mul_zero,add_zero] at Q1h
    linarith only [Q1h,Q10]
  have hQ2 : W = 0 → Q2 = 0 := by
    intro h
    rw [hrz h,h,div_zero,mul_zero,mul_zero,add_zero] at Q2h
    linarith only [Q2h,Q20]
  have Y1 : 1 - A/(A+Y) = Y/(A+Y) := by field_simp; ring
  have hy1 : 1-A/(A+Y) = Y/(A+Y) := by field_simp; ring
  let d : Data := {
    b := B/A, a := A/X, y := A/(A+Y), z := A/Z, q := q, r := r, s := t/A
    t := if Y = 0 then A/X else A*(q/Y), u := if W = 0 then A/Z else A*(r/W)
    Q1 := Q1, Q2 := Q2, k1 := k1, k2 := k2, F1 := F1, F2 := F2, w1 := w1, w2 := w2
    b0 := by positivity
    b1 := (div_le_one hA).2 hBA
    a0 := by positivity
    a1 := (div_le_one hX).2 hAX
    z0 := by positivity
    zy := div_le_div_of_nonneg_left hA.le hAY hZY
    y1 := (div_le_one hAY).2 (by linarith)
    q0 := q0
    qy := by
      rw [hy1,← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) hAY.le
    r0 := r0
    ra := by
      have h1 : A/X*(1+r-(1-B/A)*(A/(A+Y))) = (A*(A+Y)*r+A*(A+Y)-A*(A-B))/(X*(A+Y)) := by
        field_simp
        ring
      rw [h1]
      apply (div_le_one (by positivity)).2
      linarith only [hr,mul_le_mul_of_nonneg_left hXW hA.le]
    sb := div_le_div_of_nonneg_right tB hA.le
    s1 := (div_le_one hA).2 tA
    sq := by
      have h1 : q*(A/(A+Y))*(1-A/X+A/X*(t/A)) - (1-A/(A+Y))*(A/X) =
          (q*(X-A+t)-Y)*(A/((A+Y)*X)) := by field_simp; ring
      have h2 : 0 ≤ (q*(X-A+t)-Y)*(A/((A+Y)*X)) := mul_nonneg (sub_nonneg.2 tq) (by positivity)
      linarith only [h1,h2]
    ta := by
      split_ifs with h
      · exact le_rfl
      · have hp := lt_of_le_of_ne hY (Ne.symm h)
        rw [div_le_iff₀ hX]
        have h1 : A*(q/Y)*X = A*(X*q)/Y := by ring
        rw [h1,le_div_iff₀ hp]
        exact mul_le_mul_of_nonneg_left hqX hA.le
    qt := by
      rw [hy1]
      split_ifs with h
      · rw [hqz h,h]; simp
      · exact le_of_eq (by field_simp)
    uz := by
      split_ifs with h
      · exact le_rfl
      · have hp := lt_of_le_of_ne hW (Ne.symm h)
        rw [div_le_iff₀ hZ]
        have h1 : A*(r/W)*Z = A*(Z*r)/W := by ring
        rw [h1,le_div_iff₀ hp]
        exact mul_le_mul_of_nonneg_left hrZ hA.le
    ru := by
      rw [hba]
      split_ifs with h
      · rw [hrz h,zero_mul]
        exact mul_nonneg (by positivity) (sub_nonneg.2 ((div_le_one hX).2 (by linarith)))
      · have h1 : r*(A/X) = A*(r/W)*(W/X) := by field_simp
        have h2 : 1-B/X = (X-B)/X := by field_simp
        rw [h1,h2]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) hX.le)
          (by positivity)
    Q10 := Q10
    Q1h := by
      split_ifs with h
      · rw [hQ1 h,hqz h]; simp
      rw [hbz]
      apply le_trans (le_of_eq _) Q1h
      rw [hG]; ring
    Q20 := Q20
    Q2h := by
      split_ifs with h
      · rw [hQ2 h,hrz h]; simp
      apply le_trans (le_of_eq _) Q2h
      ring
    k10 := k10
    k1h := by
      rw [hbz]
      apply le_trans (le_of_eq _) k1h
      rw [hG]; ring
    k20 := k20
    k2h := by
      apply le_trans (le_of_eq _) k2h
      ring
    F10 := F10, w10 := w10, w1a := w1a, F1h := F1h
    F20 := F20, w20 := w20
    w2b := by rw [hbz]; exact w2b
    F2h := by rw [hbz]; exact F2h }
  have h := valAll d
  unfold Data.val at h
  change 1 + max (1+7/16*(A/X)-7/16*q) 0*(1+Q1) + k1*F1 +
    max (1+7/16*(B/A*(A/Z))-7/16*r) 0*(1+Q2) + k2*F2 ≤ 26/5 at h
  rwa [hbz] at h

/-- The tangent line of t/(7+gt), which gives Jensen's inequality. -/
lemma tangent {g t s : ℝ} (hg : 0 ≤ g) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    t/(7+g*t)*(7+g*s) ≤ s+7/(7+g*s)*(t-s) := by
  have h1 : 0 < 7+g*t := by positivity
  have h2 : 0 < 7+g*s := by positivity
  have h : s+7/(7+g*s)*(t-s)-t/(7+g*t)*(7+g*s) = 7*g*(t-s)^2/((7+g*t)*(7+g*s)) := by
    field_simp
    ring
  have : 0 ≤ 7*g*(t-s)^2/((7+g*t)*(7+g*s)) := by positivity
  linarith only [h,this]

end Scalar

namespace InversionBound
namespace Model
variable {V : Type} [Fintype V] (m : Model V)
variable {L U W : Finset V} {x y z v : V}

/-- 16 times the weight of a vertex of U -/
def rho (L U : Finset V) (z : V) := 16-9*m.rev.frac U L z
def crho (L U : Finset V) (v : V) := ∑ z ∈ m.succ U v, m.rho L U z
def irho (L U : Finset V) (v : V) := (m.crho L U v)⁻¹
def DD (L U : Finset V) (x : V) := max (1+7/16*m.frac L U x-7/16*m.qfull L U x) 0
def QQ (L U : Finset V) (x z : V) := ∑ y ∈ m.mid L x z, m.rho L U z*m.irho L U y
def load (L U : Finset V) (x z : V) :=
  (1+m.QQ L U x z)*m.DD L U x + (∑ i ∈ m.pred L x, m.DD L U i)*(m.rho L U z*m.irho L U x)

lemma DDNN (L U : Finset V) (x : V) : 0 ≤ m.DD L U x := le_max_right _ _

lemma rhoPos (gu : m.rev.Good U L) (hz : z ∈ U) : 7 ≤ m.rho L U z := by
  have h : m.rev.frac U L z ≤ 1 := m.rev.cBound gu hz
  unfold rho
  linarith only [h]

lemma crhoNN (gu : m.rev.Good U L) (v : V) : 0 ≤ m.crho L U v :=
  sum_nonneg fun z hz => by linarith [m.rhoPos gu (m.ms.1 hz).1]

lemma irhoNN (gu : m.rev.Good U L) (v : V) : 0 ≤ m.irho L U v :=
  inv_nonneg.2 (m.crhoNN gu v)

lemma crhoPos (gu : m.rev.Good U L) (hz : z ∈ U) (e : m.r v z) : 0 < m.crho L U v := by
  have h := single_le_sum (f := fun z => m.rho L U z)
    (fun w hw => by linarith [m.rhoPos gu (m.ms.1 hw).1]) (m.ms.2 ⟨hz,e⟩)
  have h' := m.rhoPos gu hz
  unfold crho
  linarith only [h,h']

/-! ### The average of beta -/

lemma pairs (E : Finset V) : (∑ w ∈ E, ((m.succ E w).card:ℝ)) ≤ (E.card:ℝ)^2/2 := by
  have h1 : (∑ w ∈ E, ((m.succ E w).card:ℝ)) = ∑ w ∈ E, ((m.pred E w).card:ℝ) := by
    have := m.flip E E (fun _ _ => 1)
    simpa only [total,sum_const,nsmul_eq_mul,mul_one] using this
  have h2 : (∑ w ∈ E, (((m.succ E w).card:ℝ)+(m.pred E w).card)) ≤ ∑ _w ∈ E, (E.card:ℝ) := by
    apply sum_le_sum
    intro i _
    exact cardAdd (filter_subset _ _) (filter_subset _ _) (disjoint_left.mpr fun j hs hp =>
      m.irr i (m.tr (m.ms.1 hs).2 (m.mp.1 hp).2))
  rw [sum_add_distrib,← h1,sum_const,nsmul_eq_mul] at h2
  linarith only [h2]

lemma betaSet {E F : Finset V} {n : ℝ} (hn : 0 < n) (hs : ∀ w ∈ E, m.succ U w ⊆ E ∪ F)
    (hp : ∀ w ∈ E, n ≤ (m.pred L w).card) :
    (∑ w ∈ E, m.rev.frac U L w) ≤ ((E.card:ℝ)^2/2+E.card*F.card)/n := by
  have h : ∀ w ∈ E, m.rev.frac U L w ≤ (((m.succ E w).card:ℝ)+F.card)/n := by
    intro w hw
    have h1 : ((m.succ U w).card:ℝ) ≤ (m.succ E w).card+F.card := by
      have h2 : m.succ U w ⊆ m.succ E w ∪ F := by
        intro i hi
        rcases mem_union.1 (hs w hw hi) with h | h
        · exact mem_union_left _ (m.ms.2 ⟨h,(m.ms.1 hi).2⟩)
        · exact mem_union_right _ h
      exact_mod_cast (card_le_card h2).trans (card_union_le _ _)
    change ((m.succ U w).card:ℝ)*((m.pred L w).card:ℝ)⁻¹ ≤ _
    rw [← div_eq_mul_inv]
    exact div_le_div₀ (by positivity) h1 hn (hp w hw)
  apply (sum_le_sum h).trans
  rw [← sum_div,sum_add_distrib,sum_const,nsmul_eq_mul]
  exact div_le_div_of_nonneg_right (add_le_add (m.pairs E) le_rfl) hn.le

lemma between {B S : Finset V} (hBS : B ⊆ S) (hB : ∀ w ∈ B, ∀ i ∈ S, m.r w i → i ∈ B)
    (n : ℕ) (h1 : B.card ≤ n) : n ≤ S.card →
    ∃ T, B ⊆ T ∧ T ⊆ S ∧ T.card = n ∧ ∀ w ∈ T, ∀ i ∈ S, m.r w i → i ∈ T := by
  induction n, h1 using Nat.le_induction with
  | base => exact fun _ => ⟨B,subset_rfl,hBS,rfl,hB⟩
  | succ n _ ih =>
    intro hn
    obtain ⟨T,h1,h2,h3,h4⟩ := ih (by omega)
    have hne : (S \ T).Nonempty := by
      rw [← card_pos,card_sdiff_of_subset h2]
      omega
    obtain ⟨i,hi⟩ := hne
    obtain ⟨y,hy,_,hm⟩ := m.extend hi
    obtain ⟨hyS,hyT⟩ := mem_sdiff.1 hy
    refine ⟨insert y T,h1.trans (subset_insert _ _),insert_subset hyS h2,?_,?_⟩
    · rw [card_insert_of_notMem hyT,h3]
    · intro w hw j hj e
      rcases mem_insert.1 hw with rfl | hw
      · by_contra hjT
        exact hm j (mem_sdiff.2 ⟨hj,fun h => hjT (mem_insert_of_mem h)⟩) e
      · exact mem_insert_of_mem (h4 w hw j hj e)

lemma crhoSub (gu : m.rev.Good U L) {T : Finset V} (hT : T ⊆ m.succ U v) :
    7*((m.succ U v).card:ℝ)+9*(T.card-∑ w ∈ T, m.rev.frac U L w) ≤ m.crho L U v := by
  have h : (∑ w ∈ T, (1-m.rev.frac U L w)) ≤ ∑ w ∈ m.succ U v, (1-m.rev.frac U L w) :=
    sum_le_sum_of_subset_of_nonneg hT fun w hw _ => by
      have h : m.rev.frac U L w ≤ 1 := m.rev.cBound gu (m.ms.1 hw).1
      linarith only [h]
  unfold crho rho
  rw [sum_sub_distrib,sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at h
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  linarith only [h]

lemma above (hx : x ∈ L) (e : m.r x z) :
    (∑ w ∈ m.succ U z, m.rev.frac U L w) ≤
      (m.succ U z).card*((m.succ U z).card/(m.pred L z).card/2) := by
  have hc : (0:ℝ) < (m.pred L z).card := by
    exact_mod_cast card_pos.2 (show (m.pred L z).Nonempty from ⟨x,m.mp.2 ⟨hx,e⟩⟩)
  apply (m.betaSet (F := ∅) hc
    (fun w hw => (m.ssub U (m.ms.1 hw).2).trans subset_union_left)
    (fun w hw => by exact_mod_cast card_le_card (m.psub L (m.ms.1 hw).2))).trans
  exact le_of_eq (by simp; ring)

lemma lowG (gu : m.rev.Good U L) (hx : x ∈ L) (e : m.r x z) (hv : m.r v z) :
    7*((m.succ U v).card:ℝ)+
      9*((m.succ U z).card*(1-(m.succ U z).card/(m.pred L z).card/2)) ≤ m.crho L U v := by
  linarith only [m.crhoSub gu (m.ssub U hv),m.above (U := U) hx e]

lemma highG (gl : m.Good L U) (gu : m.rev.Good U L) (hx : x ∈ L) (e : m.r x z)
    (ba : (m.succ U z).card ≤ (m.pred L x).card)
    (hvL : v ∈ L) (hxv : x = v ∨ m.r x v) (hv : m.r v z) :
    let a : ℝ := (m.pred L x).card
    let b : ℝ := (m.succ U z).card
    7*((m.succ U v).card:ℝ)+9*(b*(1-b/(m.pred L z).card/2)+(a-b)^2/(2*a)) ≤ m.crho L U v := by
  intro a b
  rcases (Nat.zero_le (m.pred L x).card).eq_or_lt with h0 | h0
  · have ha : a = 0 := by unfold a; exact_mod_cast h0.symm
    rw [ha,mul_zero,div_zero,add_zero]
    exact m.lowG gu hx e hv
  have ha : 0 < a := by unfold a; exact_mod_cast h0
  have hp : m.pred L x ⊆ m.pred L v := hxv.elim (fun h => h ▸ subset_rfl) (m.psub L)
  obtain ⟨T,h1,h2,h3,h4⟩ := m.between (S := m.succ U v) (m.ssub U hv)
    (fun w hw i hi hr => m.ms.2 ⟨(m.ms.1 hi).1,m.tr (m.ms.1 hw).2 hr⟩)
    (m.pred L x).card ba ((card_le_card hp).trans (gl v hvL))
  have h5 : (∑ w ∈ T \ m.succ U z, m.rev.frac U L w) ≤
      (((T \ m.succ U z).card:ℝ)^2/2+(T \ m.succ U z).card*(m.succ U z).card)/a := by
    apply m.betaSet ha
    · intro w hw i hi
      rw [sdiff_union_of_subset h1]
      have hw' := (mem_sdiff.1 hw).1
      exact h4 w hw' i (m.ms.2 ⟨(m.ms.1 hi).1,m.tr (m.ms.1 (h2 hw')).2 (m.ms.1 hi).2⟩)
        (m.ms.1 hi).2
    · intro w hw
      have hw' := m.ms.1 (h2 (mem_sdiff.1 hw).1)
      unfold a
      exact_mod_cast card_le_card (hp.trans (m.psub L hw'.2))
  have h6 : ((T \ m.succ U z).card:ℝ) = a-b := by
    rw [card_sdiff_of_subset h1,h3,Nat.cast_sub ba]
  have h7 := m.crhoSub gu h2
  rw [← sum_sdiff h1,h3] at h7
  rw [h6] at h5
  have h8 : ((a-b)^2/2+(a-b)*b)/a = (a-b)-(a-b)^2/(2*a) := by field_simp; ring
  change _ ≤ ((a-b)^2/2+(a-b)*b)/a at h5
  rw [h8] at h5
  have h9 := m.above (U := U) hx e
  change _ ≤ b*(b/(m.pred L z).card/2) at h9
  change _ + 9*(a-_) ≤ _ at h7
  linarith only [h5,h7,h9]

/-! ### Double counting between x and z -/

lemma midQ (L : Finset V) (x : V) (hz : z ∈ U) :
    ((m.mid L x z).card:ℝ) ≤ (m.succ U x).card*m.Q L U x z := by
  unfold Q mass
  rw [mul_sum]
  change _ ≤ ∑ y ∈ m.mid L x z, _
  rw [card_eq_sum_ones,Nat.cast_sum]
  apply sum_le_sum
  intro y hy
  have h1 : 0 < (m.succ U y).card := card_pos.2 ⟨z,m.ms.2 ⟨hz,(m.mp.1 (m.ms.1 hy).1).2⟩⟩
  have h2 := card_le_card (m.ssub U (m.ms.1 hy).2)
  unfold wt cnt
  rw [← div_eq_mul_inv,Nat.cast_one,le_div_iff₀ (by exact_mod_cast h1),one_mul]
  exact_mod_cast h2

lemma pairsIn {H T : Finset V} (h : H ⊆ T) :
    (∑ w ∈ H, ((m.succ T w).card:ℝ)) ≤ (H.card:ℝ)^2/2+H.card*(T.card-H.card) := by
  have h1 : ∀ w ∈ H, ((m.succ T w).card:ℝ) ≤ (m.succ H w).card+((T.card:ℝ)-H.card) := by
    intro w _
    have h2 : m.succ T w ⊆ m.succ H w ∪ (T \ H) := by
      intro i hi
      by_cases hh : i ∈ H
      · exact mem_union_left _ (m.ms.2 ⟨hh,(m.ms.1 hi).2⟩)
      · exact mem_union_right _ (mem_sdiff.2 ⟨(m.ms.1 hi).1,hh⟩)
    have h3 := (card_le_card h2).trans (card_union_le _ _)
    rw [card_sdiff_of_subset h] at h3
    rw [← Nat.cast_sub (card_le_card h)]
    exact_mod_cast h3
  apply (sum_le_sum h1).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  linarith only [m.pairs H]

lemma bathtub {E T : Finset V} (h : E ⊆ T) {g : V → ℝ} (g0 : ∀ w ∈ E, 0 ≤ g w)
    (g1 : ∀ w ∈ E, g w ≤ 1) {t : ℝ} (t0 : 0 ≤ t) (hg : ∑ w ∈ E, g w ≤ T.card-t) :
    (∑ w ∈ E, (m.succ T w).card*g w) ≤ ((T.card:ℝ)^2-t^2)/2 := by
  let H := E.filter fun w => t < (m.succ T w).card
  have h1 : (∑ w ∈ E, (m.succ T w).card*g w) ≤
      ∑ w ∈ E, (t*g w+if t < (m.succ T w).card then ((m.succ T w).card:ℝ)-t else 0) := by
    apply sum_le_sum
    intro w hw
    split_ifs with hc
    · linarith only [mul_nonneg (sub_nonneg.2 (g1 w hw)) (sub_nonneg.2 hc.le)]
    · linarith only [mul_nonneg (g0 w hw) (sub_nonneg.2 (not_lt.1 hc))]
  rw [sum_add_distrib,← mul_sum,← sum_filter] at h1
  change _ ≤ _ + ∑ w ∈ H, _ at h1
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at h1
  have h2 := m.pairsIn ((filter_subset _ _).trans h : H ⊆ T)
  linarith only [h1,h2,mul_le_mul_of_nonneg_left hg t0,sq_nonneg ((T.card:ℝ)-t-H.card)]

lemma invCS {c l : ℝ} (hc : 0 < c) : 2*l-l^2*c⁻¹ ≤ c := by
  have h : c-(2*l-l^2*c⁻¹) = (c-l)^2*c⁻¹ := by field_simp; ring
  have := mul_nonneg (sq_nonneg (c-l)) (inv_nonneg.2 hc.le)
  linarith only [h,this]

/-- The elements of S(x) miss few of the elements between x and z on average. -/
lemma miss (hz : z ∈ U) {t A : ℝ} (hY : 0 < (m.mid L x z).card)
    (hq : m.Q L U x z*((m.succ U x).card-A+t) ≤ (m.mid L x z).card) :
    (∑ w ∈ m.succ U x, (1-((m.pred (m.mid L x z) w).card:ℝ)/(m.mid L x z).card)) ≤ A-t := by
  set M := m.mid L x z with hM
  set q := m.Q L U x z with hQ
  have hY' : (0:ℝ) < M.card := by exact_mod_cast hY
  have q0 : 0 < q := by
    apply lt_of_le_of_ne (m.massNN _ _)
    intro h
    have h' := m.midQ (U := U) L x hz
    change (M.card:ℝ) ≤ _*q at h'
    rw [show q = 0 from h.symm,mul_zero] at h'
    linarith only [h',hY']
  have h1 : (∑ w ∈ m.succ U x, ((m.pred M w).card:ℝ)) = ∑ y ∈ M, ((m.succ U y).card:ℝ) := by
    have h := m.flip M (m.succ U x) (fun _ _ => 1)
    simp only [total,sum_const,nsmul_eq_mul,mul_one] at h
    rw [← h]
    apply sum_congr rfl
    intro y hy
    congr 2
    ext i
    simp only [m.ms]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,m.tr (m.ms.1 hy).2 h.2⟩,h.2⟩⟩
  have h2 : (∑ y ∈ M, (2*((M.card:ℝ)/q)-((M.card:ℝ)/q)^2*m.wt U y)) ≤
      ∑ y ∈ M, ((m.succ U y).card:ℝ) := by
    apply sum_le_sum
    intro y hy
    refine invCS (Nat.cast_pos.2 (card_pos.2 ⟨z,m.ms.2 ⟨hz,(m.mp.1 (m.ms.1 hy).1).2⟩⟩))
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum] at h2
  change _-_*q ≤ _ at h2
  have h3 : M.card*(2*((M.card:ℝ)/q))-((M.card:ℝ)/q)^2*q = M.card*((M.card:ℝ)/q) := by
    field_simp; ring
  rw [h3] at h2
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,← sum_div,h1]
  have h4 : (M.card:ℝ)/q ≤ (∑ y ∈ M, ((m.succ U y).card:ℝ))/M.card := by
    rw [le_div_iff₀ hY']; linarith only [h2]
  have h5 : (m.succ U x).card-A+t ≤ (M.card:ℝ)/q := by
    rw [le_div_iff₀ q0]; linarith only [hq]
  linarith only [h4,h5]

lemma highG2 (gl : m.Good L U) (gu : m.rev.Good U L) (hx : x ∈ L) (hz : z ∈ U) (e : m.r x z)
    (ba : (m.succ U z).card ≤ (m.pred L x).card)
    (hvL : v ∈ L) (hxv : x = v ∨ m.r x v) (hv : m.r v z) {t : ℝ} (t0 : 0 ≤ t)
    (hq : t = (m.succ U z).card ∨
      m.Q L U x z*((m.succ U x).card-(m.pred L x).card+t) ≤ (m.mid L x z).card) :
    let a : ℝ := (m.pred L x).card
    let b : ℝ := (m.succ U z).card
    let Y : ℝ := (m.mid L x z).card
    7*((m.succ U v).card:ℝ)+9*(b*(1-b/(m.pred L z).card/2)+(a-b)^2/(2*a)+
      Y/(a*(a+Y))*((t^2-b^2)/2)) ≤ m.crho L U v := by
  intro a b Y
  have old := m.highG gl gu hx e ba hvL hxv hv
  change _ + 9*(b*(1-b/(m.pred L z).card/2)+(a-b)^2/(2*a)) ≤ _ at old
  have a0 : 0 ≤ a := Nat.cast_nonneg _
  have Y0 : 0 ≤ Y := Nat.cast_nonneg _
  rcases hq with hq | hq
  · have : t = b := hq
    rw [this,sub_self,zero_div,mul_zero,add_zero]
    exact old
  rcases Nat.eq_zero_or_pos (m.mid L x z).card with hM | hM
  · have : Y = 0 := by unfold Y; exact_mod_cast hM
    rw [this,zero_div,zero_mul,add_zero]
    exact old
  rcases a0.eq_or_lt with ha | ha
  · rw [← ha,zero_mul,div_zero,zero_mul,add_zero]
    rw [← ha] at old
    exact old
  have hY : 0 < Y := by unfold Y; exact_mod_cast hM
  have hp : m.pred L x ⊆ m.pred L v := hxv.elim (fun h => h ▸ subset_rfl) (m.psub L)
  obtain ⟨T,h1,h2,h3,h4⟩ := m.between (S := m.succ U v) (m.ssub U hv)
    (fun w hw i hi hr => m.ms.2 ⟨(m.ms.1 hi).1,m.tr (m.ms.1 hw).2 hr⟩)
    (m.pred L x).card ba ((card_le_card hp).trans (gl v hvL))
  have hT : (T.card:ℝ) = a := by rw [h3]
  let E := T \ m.succ U z
  have hE : E ⊆ T := sdiff_subset
  have hEc : (E.card:ℝ) = a-b := by
    unfold E
    rw [card_sdiff_of_subset h1,h3,Nat.cast_sub ba]
  let g : V → ℝ := fun w => 1-((m.pred (m.mid L x z) w).card:ℝ)/(m.mid L x z).card
  have g1 : ∀ w, g w ≤ 1 := fun w => sub_le_self _ (by positivity)
  have g0 : ∀ w, 0 ≤ g w := fun w => sub_nonneg.2 ((div_le_one (by exact_mod_cast hM)).2
    (by exact_mod_cast card_le_card (filter_subset _ _)))
  have hEx : E ⊆ m.succ U x := (hE.trans h2).trans
    (hxv.elim (fun h => h ▸ subset_rfl) (m.ssub U))
  have hg : ∑ w ∈ E, g w ≤ T.card-t := by
    rw [hT]
    exact (sum_le_sum_of_subset_of_nonneg hEx fun w _ _ => g0 w).trans (m.miss hz hM hq)
  have hb := m.bathtub hE (fun w _ => g0 w) (fun w _ => g1 w) t0 hg
  have hs := m.pairsIn hE
  rw [hEc,hT] at hs
  rw [hT] at hb
  have hf : ∀ w ∈ E, m.rev.frac U L w ≤
      1/(a+Y)*(m.succ T w).card+Y/(a*(a+Y))*((m.succ T w).card*g w) := by
    intro w hw
    have hw' := m.ms.1 (hEx hw)
    have e1 : m.succ U w ⊆ m.succ T w := fun i hi => m.ms.2
      ⟨h4 w (hE hw) i (m.ms.2 ⟨(m.ms.1 hi).1,m.tr (m.ms.1 (h2 (hE hw))).2 (m.ms.1 hi).2⟩)
        (m.ms.1 hi).2,(m.ms.1 hi).2⟩
    have e2 : a+((m.pred (m.mid L x z) w).card:ℝ) ≤ (m.pred L w).card :=
      cardAdd (m.psub L hw'.2) (fun i hi => m.mp.2 ⟨(m.mp.1 (m.ms.1 (m.mp.1 hi).1).1).1,
        (m.mp.1 hi).2⟩) (disjoint_left.2 fun i hi hj =>
          m.irr i (m.tr (m.mp.1 hi).2 (m.ms.1 (m.mp.1 hj).1).2))
    have e3 : ((m.pred (m.mid L x z) w).card:ℝ) ≤ Y := by
      unfold Y; exact_mod_cast card_le_card (filter_subset _ _)
    have e4 : g w = 1-((m.pred (m.mid L x z) w).card:ℝ)/Y := rfl
    rw [e4]
    have n0 : (0:ℝ) ≤ (m.pred (m.mid L x z) w).card := Nat.cast_nonneg _
    generalize ((m.pred (m.mid L x z) w).card:ℝ) = n at *
    change ((m.succ U w).card:ℝ)*((m.pred L w).card:ℝ)⁻¹ ≤ _
    have e5 : ((m.pred L w).card:ℝ)⁻¹ ≤ (a+n)⁻¹ := inv_anti₀ (by positivity) e2
    have e6 : (a+n)⁻¹ ≤ 1/(a+Y)+Y/(a*(a+Y))*(1-n/Y) := by
      have e7 : 1/(a+Y)+Y/(a*(a+Y))*(1-n/Y)-(a+n)⁻¹ = n*(Y-n)/(a*(a+Y)*(a+n)) := by
        field_simp; ring
      have e8 : 0 ≤ n*(Y-n)/(a*(a+Y)*(a+n)) :=
        div_nonneg (mul_nonneg n0 (sub_nonneg.2 e3)) (by positivity)
      linarith only [e7,e8]
    have e9 : ((m.succ U w).card:ℝ) ≤ (m.succ T w).card := by exact_mod_cast card_le_card e1
    have e10 := mul_le_mul e9 (e5.trans e6) (by positivity) (Nat.cast_nonneg _)
    linarith only [e10]
  have h5 := sum_le_sum hf
  rw [sum_add_distrib,← mul_sum,← mul_sum] at h5
  have h6 := mul_le_mul_of_nonneg_left hs (show 0 ≤ 1/(a+Y) by positivity)
  have h6' := mul_le_mul_of_nonneg_left hb (show 0 ≤ Y/(a*(a+Y)) by positivity)
  have h7 := m.crhoSub gu h2
  rw [← sum_sdiff h1,hT] at h7
  change _ + 9*(a-(∑ w ∈ E, _ + _)) ≤ _ at h7
  have h8 : 1/(a+Y)*((a-b)^2/2+(a-b)*(a-(a-b)))+Y/(a*(a+Y))*((a^2-t^2)/2) =
      (a-b)-(a-b)^2/(2*a)-Y/(a*(a+Y))*((t^2-b^2)/2) := by field_simp; ring
  have h9 := m.above (U := U) hx e
  change _ ≤ b*(b/(m.pred L z).card/2) at h9
  linarith only [h5,h6,h6',h7,h8,h9]

/-! ### The load from one side -/

lemma wtDiv {G : ℝ} (hG : 0 ≤ G) (hc : 0 < (m.succ U v).card)
    (h : 7*((m.succ U v).card:ℝ)+9*G ≤ m.crho L U v) :
    m.irho L U v ≤ m.wt U v/(7+9*G*m.wt U v) := by
  have hc' : (0:ℝ) < (m.succ U v).card := by exact_mod_cast hc
  have he : m.wt U v/(7+9*G*m.wt U v) = (7*((m.succ U v).card:ℝ)+9*G)⁻¹ := by
    unfold wt cnt
    field_simp
  rw [he]
  exact inv_anti₀ (by positivity) h

lemma jensen (gu : m.rev.Good U L) (hz : z ∈ U) {G : ℝ} (hG : 0 ≤ G)
    (h : ∀ v ∈ m.mid L x z, 7*((m.succ U v).card:ℝ)+9*G ≤ m.crho L U v) :
    m.QQ L U x z*(7+9*G*(m.Q L U x z/(m.mid L x z).card)) ≤
      m.rho L U z*m.Q L U x z := by
  let s := m.Q L U x z/(m.mid L x z).card
  have hs : 0 ≤ s := div_nonneg (m.massNN _ _) (by positivity)
  have hr := m.rhoPos gu hz
  have hq : (m.mid L x z).card*s = m.Q L U x z := by
    unfold s
    rcases (m.mid L x z).eq_empty_or_nonempty with h0 | h0
    · have : m.Q L U x z = 0 := by
        change ∑ i ∈ m.mid L x z, m.wt U i = 0
        rw [h0,sum_empty]
      rw [this]; simp
    · have : (0:ℝ) < (m.mid L x z).card := by exact_mod_cast card_pos.2 h0
      field_simp
  have h1 : (∑ v ∈ m.mid L x z, m.irho L U v*(7+9*G*s)) ≤
      ∑ v ∈ m.mid L x z, (s+7/(7+9*G*s)*(m.wt U v-s)) := by
    apply sum_le_sum
    intro v hv
    have hvz := (m.mp.1 (m.ms.1 hv).1).2
    have hw := m.weightNN U v
    exact (mul_le_mul_of_nonneg_right (m.wtDiv hG (card_pos.2 ⟨z,m.ms.2 ⟨hz,hvz⟩⟩) (h v hv))
      (by positivity)).trans (Scalar.tangent (by positivity) hw hs)
  rw [← sum_mul,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,sum_sub_distrib,
    sum_const,nsmul_eq_mul,hq] at h1
  change _ ≤ _ + _*(m.Q L U x z-m.Q L U x z) at h1
  rw [sub_self,mul_zero,add_zero] at h1
  unfold QQ
  rw [← mul_sum]
  change m.rho L U z*_*(7+9*G*s) ≤ _
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h1 (by linarith)

lemma firstLoad (gu : m.rev.Good U L) (hz : z ∈ U) (e : m.r x z) {G : ℝ} (hG : 0 ≤ G)
    (h : 7*((m.succ U x).card:ℝ)+9*G ≤ m.crho L U x) :
    m.rho L U z*(m.succ U x).card*m.irho L U x*(7+9*G/(m.succ U x).card) ≤ m.rho L U z := by
  have hc : (0:ℝ) < (m.succ U x).card := by
    exact_mod_cast card_pos.2 (show (m.succ U x).Nonempty from ⟨z,m.ms.2 ⟨hz,e⟩⟩)
  have hp := m.crhoPos (L := L) gu hz e
  have h1 : m.rho L U z*(m.succ U x).card*m.irho L U x*(7+9*G/(m.succ U x).card) =
      m.rho L U z*((7*((m.succ U x).card:ℝ)+9*G)/m.crho L U x) := by
    unfold irho
    field_simp
  rw [h1]
  exact mul_le_of_le_one_right (by linarith [m.rhoPos gu hz]) ((div_le_one hp).2 h)

lemma lower (hz : z ∈ U) (e : m.r x z) :
    ∃ w : ℝ, 0 ≤ w ∧ w ≤ m.frac L U x ∧
      (∑ i ∈ m.pred L x, m.DD L U i)*m.wt U x ≤
        w*(1+7/16*m.frac L U x-7/16*m.Q L U x z-7/16*w) := by
  let W := (m.pred L x).filter fun y => 0 < m.DD L U y
  have hw : W ⊆ m.pred L x := filter_subset _ _
  have hc : 0 < (m.succ U x).card := card_pos.2 ⟨z,m.ms.2 ⟨hz,e⟩⟩
  let w := W.card * m.wt U x
  have hd : ∑ y ∈ m.pred L x, m.DD L U y = ∑ y ∈ W, m.DD L U y := by
    symm
    apply sum_subset hw
    intro i hi hni
    exact le_antisymm (le_of_not_gt (fun h => hni (mem_filter.2 ⟨hi,h⟩))) (le_max_right _ _)
  have hf : ∑ y ∈ W, m.DD L U y ≤
      ∑ y ∈ W, ((1+7/16*(m.frac L U x-w)-7/16*m.Q L U x z)
        + 7/16*m.frac W U y - 7/16*m.qfull W U y) := by
    apply sum_le_sum
    intro y hy
    have hy' : 0 < m.DD L U y := (mem_filter.1 hy).2
    unfold DD at hy' ⊢
    rw [max_eq_left (by exact le_of_lt (lt_of_not_ge fun h =>
      (ne_of_gt hy') (max_eq_right h)))]
    unfold w
    linarith only [m.before hw hy hc,m.after hw hy U,m.subQ L U x z]
  rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,← mul_sum,
    m.cancel W U] at hf
  refine ⟨w,mul_nonneg (by positivity) (m.weightNN U x),
    mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hw) (m.weightNN U x),?_⟩
  rw [hd]
  apply le_trans (mul_le_mul_of_nonneg_right hf (m.weightNN U x))
  unfold w
  exact le_of_eq (by ring)

lemma loadLe (gu : m.rev.Good U L) (hz : z ∈ U) (e : m.r x z) :
    m.load L U x z ≤ max (1+7/16*m.frac L U x-7/16*m.Q L U x z) 0*(1+m.QQ L U x z) +
      m.rho L U z*(m.succ U x).card*m.irho L U x*
        ((∑ i ∈ m.pred L x, m.DD L U i)*m.wt U x) := by
  have hc : (0:ℝ) < (m.succ U x).card := by
    exact_mod_cast card_pos.2 (show (m.succ U x).Nonempty from ⟨z,m.ms.2 ⟨hz,e⟩⟩)
  have hD : m.DD L U x ≤ max (1+7/16*m.frac L U x-7/16*m.Q L U x z) 0 :=
    max_le_max (by linarith only [m.subQ L U x z]) le_rfl
  have hQ : 0 ≤ m.QQ L U x z := sum_nonneg fun y _ =>
    mul_nonneg (by linarith [m.rhoPos gu hz]) (m.irhoNN gu y)
  have h1 : m.rho L U z*(m.succ U x).card*m.irho L U x*
      ((∑ i ∈ m.pred L x, m.DD L U i)*m.wt U x) =
      (∑ i ∈ m.pred L x, m.DD L U i)*(m.rho L U z*m.irho L U x) := by
    unfold wt cnt
    field_simp
  rw [h1]
  unfold load
  linarith only [mul_le_mul_of_nonneg_right hD (by linarith : 0 ≤ 1+m.QQ L U x z)]

lemma QZero (h : ((m.mid L x z).card:ℝ) = 0) : m.Q L U x z = 0 := by
  have h0 : m.mid L x z = ∅ := card_eq_zero.1 (by exact_mod_cast h)
  change ∑ i ∈ m.mid L x z, m.wt U i = 0
  rw [h0,sum_empty]

lemma ordered (gl : m.Good L U) (gu : m.rev.Good U L) (hx : x ∈ L) (hz : z ∈ U) (e : m.r x z)
    (ba : (m.succ U z).card ≤ (m.pred L x).card) :
    m.load L U x z + m.rev.load U L z x ≤ 21/5 := by
  have hX : (0:ℝ) < (m.succ U x).card := by
    exact_mod_cast card_pos.2 (show (m.succ U x).Nonempty from ⟨z,m.ms.2 ⟨hz,e⟩⟩)
  have hZ : (0:ℝ) < (m.pred L z).card := by
    exact_mod_cast card_pos.2 (show (m.pred L z).Nonempty from ⟨x,m.mp.2 ⟨hx,e⟩⟩)
  have gl' : m.rev.rev.Good L U := gl
  have hb1 : ((m.succ U z).card:ℝ)/(m.pred L z).card ≤ 1 :=
    (div_le_one hZ).2 (by exact_mod_cast gu z hz)
  have ha1 : ((m.pred L x).card:ℝ)/(m.succ U x).card ≤ 1 :=
    (div_le_one hX).2 (by exact_mod_cast gl x hx)
  have fx : m.frac L U x = (m.pred L x).card/(m.succ U x).card := (div_eq_mul_inv _ _).symm
  have fz : m.rev.frac U L z = (m.succ U z).card/(m.pred L z).card := (div_eq_mul_inv _ _).symm
  have rz : m.rho L U z = 16-9*((m.succ U z).card/(m.pred L z).card) := by rw [rho,fz]
  have rx : m.rev.rho U L x = 16-9*((m.pred L x).card/(m.succ U x).card) := by
    rw [← fx]; rfl
  have q0 : 0 ≤ m.Q L U x z := m.massNN _ _
  obtain ⟨t,tB,tA,tq,tq'⟩ : ∃ t : ℝ, ((m.succ U z).card:ℝ) ≤ t ∧ t ≤ (m.pred L x).card ∧
      ((m.mid L x z).card:ℝ) ≤ m.Q L U x z*((m.succ U x).card-(m.pred L x).card+t) ∧
      (t = (m.succ U z).card ∨
        m.Q L U x z*((m.succ U x).card-(m.pred L x).card+t) ≤ (m.mid L x z).card) := by
    have h1 := m.midQ (U := U) L x hz
    have h3 : ((m.succ U z).card:ℝ) ≤ (m.pred L x).card := by exact_mod_cast ba
    rcases q0.eq_or_lt with h0 | h0
    · refine ⟨(m.succ U z).card,le_rfl,h3,?_,Or.inl rfl⟩
      rw [← h0] at h1 ⊢
      linarith only [h1]
    · have h5 : m.Q L U x z*((m.mid L x z).card/m.Q L U x z) = (m.mid L x z).card := by
        field_simp
      refine ⟨max (m.succ U z).card ((m.pred L x).card-(m.succ U x).card+
        (m.mid L x z).card/m.Q L U x z),le_max_left _ _,max_le h3 ?_,?_,?_⟩
      · have : ((m.mid L x z).card:ℝ)/m.Q L U x z ≤ (m.succ U x).card := (div_le_iff₀ h0).2 h1
        linarith only [this]
      · have h4 := mul_le_mul_of_nonneg_left (le_max_right ((m.succ U z).card:ℝ)
          ((m.pred L x).card-(m.succ U x).card+(m.mid L x z).card/m.Q L U x z)) h0.le
        linarith only [h4,h5]
      · rcases max_choice ((m.succ U z).card:ℝ)
          ((m.pred L x).card-(m.succ U x).card+(m.mid L x z).card/m.Q L U x z) with h | h
        · exact Or.inl h
        · right; rw [h]; linarith only [h5]
  let G1 : ℝ := (m.succ U z).card*(1-(m.succ U z).card/(m.pred L z).card/2)+
    ((m.pred L x).card-(m.succ U z).card)^2/(2*(m.pred L x).card)+
    (m.mid L x z).card/((m.pred L x).card*((m.pred L x).card+(m.mid L x z).card))*
      ((t^2-(m.succ U z).card^2)/2)
  let G2 : ℝ := (m.pred L x).card*(1-(m.pred L x).card/(m.succ U x).card/2)
  have ht : (0:ℝ) ≤ t^2-(m.succ U z).card^2 :=
    sub_nonneg.2 (pow_le_pow_left₀ (Nat.cast_nonneg _) tB 2)
  have hG1 : 0 ≤ G1 := add_nonneg (add_nonneg (mul_nonneg (by positivity) (by linarith))
    (by positivity)) (mul_nonneg (by positivity) (by linarith))
  have hG2 : 0 ≤ G2 := mul_nonneg (by positivity) (by linarith)
  have g1 : ∀ v ∈ L, (x = v ∨ m.r x v) → m.r v z →
      7*((m.succ U v).card:ℝ)+9*G1 ≤ m.crho L U v :=
    fun v h1 h2 h3 => m.highG2 gl gu hx hz e ba h1 h2 h3 ((Nat.cast_nonneg _).trans tB) tq'
  have g2 : ∀ v, m.r x v → 7*((m.pred L v).card:ℝ)+9*G2 ≤ m.rev.crho U L v :=
    fun v h => m.rev.lowG (v := v) gl' hz e h
  have j1 := m.jensen (x := x) gu hz hG1 (fun v hv =>
    g1 v (m.mp.1 (m.ms.1 hv).1).1 (Or.inr (m.ms.1 hv).2) (m.mp.1 (m.ms.1 hv).1).2)
  have j2 := m.rev.jensen (x := z) gl' hx hG2 (fun v hv =>
    g2 v (m.rev.mp.1 (m.rev.ms.1 hv).1).2)
  have l1 := m.firstLoad gu hz e hG1 (g1 x hx (Or.inl rfl) e)
  have l2 := m.rev.firstLoad (z := x) (x := z) gl' hx e hG2 (g2 z e)
  obtain ⟨w1,w10,w1a,F1h⟩ := m.lower (L := L) hz e
  obtain ⟨w2,w20,w2b,F2h⟩ := m.rev.lower (L := U) (z := x) (x := z) hx e
  have r1 := m.rhoPos gu hz
  have r2 := m.rev.rhoPos gl' hx
  rw [rz] at j1
  rw [rx] at j2
  rw [fx] at w1a F1h
  rw [fz] at w2b F2h
  have hd : ∀ (n : Model V) (A B : Finset V) (i : V), 0 ≤ (∑ j ∈ n.pred A i, n.DD A B j)*n.wt B i :=
    fun n A B i => mul_nonneg (sum_nonneg fun j _ => n.DDNN A B j) (n.weightNN B i)
  have key := Scalar.counts (A := (m.pred L x).card) (B := (m.succ U z).card)
    (X := (m.succ U x).card) (Z := (m.pred L z).card) (Y := (m.mid L x z).card)
    (W := (m.rev.mid U z x).card) (q := m.Q L U x z) (r := m.rev.Q U L z x)
    (Q1 := m.QQ L U x z) (Q2 := m.rev.QQ U L z x)
    (k1 := m.rho L U z*(m.succ U x).card*m.irho L U x)
    (k2 := m.rev.rho U L x*(m.pred L z).card*m.rev.irho U L z)
    (by positivity) (by exact_mod_cast ba) hX hZ (by exact_mod_cast gl x hx)
    (by positivity) (by positivity) (m.rev.midCount U e) (m.midCount L e) (m.basicQ gl x z)
    (m.crossQ gl x z) (m.massNN _ _) (m.rev.massNN _ _)
    (m.midQ L x hz) (m.rev.midQ (U := L) U z hx) tB tA tq m.QZero m.rev.QZero
    (sum_nonneg fun y _ => mul_nonneg (by linarith) (m.irhoNN gu y))
    (sum_nonneg fun y _ => mul_nonneg (by linarith) (m.rev.irhoNN gl' y))
    (mul_nonneg (mul_nonneg (by linarith) hX.le) (m.irhoNN gu x))
    (mul_nonneg (mul_nonneg (by linarith) hZ.le) (m.rev.irhoNN gl' z))
    (hd m L U x) (hd m.rev U L z) w10 w20 j1 j2 (l1.trans rz.le) (l2.trans rx.le)
    w1a w2b F1h F2h
  have h1 := m.loadLe gu hz e
  have h2 := m.rev.loadLe (z := x) (x := z) gl' hx e
  rw [fx] at h1
  rw [fz] at h2
  change m.rev.load U L z x ≤ _ + m.rev.rho U L x*(m.pred L z).card*_*_ at h2
  linarith only [key,h1,h2]

lemma edge (gl : m.Good L U) (gu : m.rev.Good U L) (hx : x ∈ L) (hz : z ∈ U) (e : m.r x z) :
    m.load L U x z + m.rev.load U L z x ≤ 21/5 := by
  rcases le_total (m.succ U z).card (m.pred L x).card with h|h
  · exact m.ordered gl gu hx hz e h
  · rw [add_comm]
    exact m.rev.ordered (x := z) (z := x) gu gl hz hx e h

/-! ### Summation -/

lemma firstD (L U : Finset V) :
    m.total L L m.d ≤ ∑ y ∈ L, m.DD L U y * m.inc L y := by
  have hv : ∑ y ∈ L, (m.inc L y + 7/16*(m.frac L U y * m.inc L y)
    - 7/16*(m.qfull L U y * m.inc L y)) ≤ ∑ y ∈ L, m.DD L U y * m.inc L y := by
    apply sum_le_sum
    intro y _
    have hn : 0 ≤ m.inc L y := sum_nonneg fun i hi => m.nn (m.mp.1 hi).2
    unfold DD
    linarith only [mul_le_mul_of_nonneg_right
      (le_max_left (1+7/16*m.frac L U y-7/16*m.qfull L U y) 0) hn]
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,←mul_sum] at hv
  rw [m.flip]
  have hh := m.avg L U
  unfold inc at *
  linarith only [hv,hh]

lemma triR (gl : m.Good L U) (gu : m.rev.Good U L) (hx : x ∈ L) (hy : y ∈ L) (e : m.r x y) :
    m.d x y ≤ (∑ z ∈ m.succ U y, m.rho L U z*m.irho L U y*m.d x z) +
      ∑ z ∈ m.succ U y, m.rho L U z*m.irho L U y*m.d y z := by
  have hc : 0 < (m.succ U y).card :=
    lt_of_lt_of_le (Nat.zero_le _ |>.trans_lt (m.pstrict hx e)) (gl y hy)
  obtain ⟨z,hz⟩ := card_pos.1 hc
  have hp := m.crhoPos (L := L) gu (m.ms.1 hz).1 (m.ms.1 hz).2
  have h1 : m.d x y = ∑ z ∈ m.succ U y, m.rho L U z*m.irho L U y*m.d x y := by
    rw [← sum_mul,← sum_mul]
    change _ = m.crho L U y*(m.crho L U y)⁻¹*_
    rw [mul_inv_cancel₀ hp.ne',one_mul]
  rw [← sum_add_distrib]
  apply h1.le.trans
  apply sum_le_sum
  intro w hw
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (m.left e (m.ms.1 hw).2)
    (mul_nonneg (by linarith [m.rhoPos gu (m.ms.1 hw).1]) (m.irhoNN gu y))

lemma swapR (L U : Finset V) (x : V) :
    (∑ y ∈ m.succ L x, ∑ z ∈ m.succ U y, m.rho L U z*m.irho L U y*m.d x z) =
    (∑ z ∈ m.succ U x, m.QQ L U x z * m.d x z) := by
  simp only [QQ,mid,sum_mul,succ,pred,filter_filter,sum_filter,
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

lemma spread (gl : m.Good L U) (gu : m.rev.Good U L) :
    (∑ x ∈ L, m.DD L U x * m.out L x) + (∑ x ∈ L, m.DD L U x * m.out U x) ≤
    m.total L U (fun x z => m.load L U x z * m.d x z) := by
  have h : (∑ x ∈ L, m.DD L U x * m.out L x) ≤
      m.total L L (fun i j => m.DD L U i * ∑ z ∈ m.succ U j, m.rho L U z*m.irho L U j*m.d i z) +
      m.total L L (fun i j => m.DD L U i * ∑ z ∈ m.succ U j, m.rho L U z*m.irho L U j*m.d j z) := by
    simp only [out,total,← sum_add_distrib]
    apply sum_le_sum
    intro x hx
    rw [mul_sum]
    apply sum_le_sum
    intro y hy
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (m.triR gl gu hx (m.ms.1 hy).1 (m.ms.1 hy).2)
      (m.DDNN L U x)
  rw [m.flip L L (fun i j => m.DD L U i *
    ∑ z ∈ m.succ U j, m.rho L U z*m.irho L U j*m.d j z)] at h
  have h1 : m.total L L (fun i j => m.DD L U i *
      ∑ z ∈ m.succ U j, m.rho L U z*m.irho L U j*m.d i z) =
      ∑ x ∈ L, ∑ z ∈ m.succ U x, m.DD L U x*(m.QQ L U x z*m.d x z) := by
    apply sum_congr rfl
    intro x _
    rw [← mul_sum,← mul_sum,m.swapR L U x]
  have h2 : (∑ y ∈ L, ∑ x ∈ m.pred L y, m.DD L U x *
      ∑ z ∈ m.succ U y, m.rho L U z*m.irho L U y*m.d y z) =
      ∑ y ∈ L, ∑ z ∈ m.succ U y,
        (∑ i ∈ m.pred L y, m.DD L U i)*(m.rho L U z*m.irho L U y*m.d y z) := by
    apply sum_congr rfl
    intro y _
    rw [← sum_mul,← mul_sum]
  rw [h1,h2] at h
  apply (add_le_add h le_rfl).trans_eq
  simp only [total,out,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro z _
  unfold load
  ring

lemma sideR (hd : Disjoint L U) (hu : L ∪ U = univ) (hl : m.Ideal L)
    (gl : m.Good L U) (gu : m.rev.Good U L) :
    m.total L L m.d ≤ m.total L U (fun x z => m.load L U x z * m.d x z) +
      23/16 * ∑ y ∈ L, max (-m.bal y) 0 := by
  apply (m.firstD L U).trans
  have he : ∑ y ∈ L, m.DD L U y * m.inc L y ≤
      ∑ y ∈ L, (m.DD L U y * m.out L y + m.DD L U y * m.out U y + 23/16 * max (-m.bal y) 0) := by
    apply sum_le_sum
    intro y hy
    have hn : m.inc U y = 0 := by
      apply sum_eq_zero
      intro i hi
      exact False.elim (disjoint_left.1 hd (hl hy (m.mp.1 hi).2) (m.mp.1 hi).1)
    have hb : m.bal y = m.out L y + m.out U y - m.inc L y := by
      unfold bal
      rw [←hu, m.outSplit hd, m.incSplit hd, hn, add_zero]
    have hd' : m.DD L U y ≤ 23/16 := by
      unfold DD
      apply max_le _ (by norm_num)
      have hf : m.frac L U y ≤ 1 := m.cBound gl hy
      have hq : 0 ≤ m.qfull L U y := m.massNN _ _
      linarith only [hf,hq]
    have h1 : m.DD L U y * (-m.bal y) ≤ 23/16 * max (-m.bal y) 0 :=
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (le_max_right _ _)).trans
      (mul_le_mul_of_nonneg_right hd' (le_max_right _ _))
    rw [hb] at h1 ⊢
    linarith only [h1]
  rw [sum_add_distrib,sum_add_distrib,← mul_sum _ _ (23/16:ℝ)] at he
  linarith only [he,m.spread gl gu]

lemma jointR (gl : m.Good L U) (gu : m.rev.Good U L) :
    m.total L U (fun x z => m.load L U x z * m.d x z) +
    m.rev.total U L (fun z x => m.rev.load U L z x * m.rev.d z x)
      ≤ 21/5 * m.total L U m.d := by
  rw [m.rev.flip]
  change _ + m.total L U (fun x z => m.rev.load U L z x * m.d x z) ≤ _
  simp only [total,←sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro x hx
  apply sum_le_sum
  intro z hz
  rw [←add_mul]
  exact mul_le_mul_of_nonneg_right (m.edge gl gu hx (m.ms.1 hz).1 (m.ms.1 hz).2)
    (m.nn (m.ms.1 hz).2)

theorem thirteenFifths : m.K ≤ 13/5 * m.R := by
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
  have h1 := m.sideR hd hu hl gl gr
  have h2 := m.rev.sideR hd.symm hu' hr gr gl
  rw [m.revTot] at h2
  have h3 : 0 ≤ ∑ x ∈ L, max (-m.bal x) 0 := sum_nonneg fun _ _ => le_max_right _ _
  have h4 : 0 ≤ ∑ x ∈ U, max (-m.rev.bal x) 0 := sum_nonneg fun _ _ => le_max_right _ _
  linarith only [h1,h2,h3,h4,hK,hR,m.jointR gl gr]
end Model

variable {X : Type} [Fintype X] [LinearOrder X]

lemma kendallModel (s : X ≃ X) (d : X → X → ℝ)
    (nn : ∀ i j, 0 ≤ d i j) (sym : ∀ i j, d i j = d j i)
    (tri : ∀ i j k, d i j ≤ d i k + d k j) :
    Kendall s d = (inversions s d nn sym tri).K := by
  let m := inversions s d nn sym tri
  change _ = m.K
  simp [Kendall, Model.K, Model.total,Model.succ, m, inversions]

lemma footruleModel (s : X ≃ X) (d : X → X → ℝ)
    (nn : ∀ i j, 0 ≤ d i j) (sym : ∀ i j, d i j = d j i)
    (tri : ∀ i j k, d i j ≤ d i k + d k j) :
    Footrule s d = (inversions s d nn sym tri).R := by
    let m := inversions s d nn sym tri
    change _ = m.R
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

/-- K ≤ 13/5 R for every finite metric (or pseudometric) and every permutation. -/
theorem metricThirteenFifths (s : X ≃ X) (d : X → X → ℝ)
    (nn : ∀ i j, 0 ≤ d i j) (sym : ∀ i j, d i j = d j i)
    (tri : ∀ i j k, d i j ≤ d i k + d k j) :
    Kendall s d ≤ 13/5 * Footrule s d := by
  have h := (inversions s d nn sym tri).thirteenFifths
  rwa [← kendallModel s d nn sym tri,← footruleModel s d nn sym tri] at h

#print axioms metricThirteenFifths
end InversionBound
