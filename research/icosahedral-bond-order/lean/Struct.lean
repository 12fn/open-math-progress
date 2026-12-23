import Geom
set_option linter.unusedSectionVars false
open Finset

namespace Ico
noncomputable section
open Classical

lemma no_three' {r c c' : ℝ} {x y : V} (hx : inner ℝ x x = r) (hy : inner ℝ y y = r)
    (h1 : x ≠ y) (h2 : x ≠ -y) {a b d : V}
    (ha : inner ℝ a a = r) (hb : inner ℝ b b = r) (hd : inner ℝ d d = r)
    (ax : inner ℝ x a = c) (bx : inner ℝ x b = c) (dx : inner ℝ x d = c)
    (ay : inner ℝ y a = c') (by' : inner ℝ y b = c') (dy : inner ℝ y d = c')
    (hab : a ≠ b) (had : a ≠ d) : b = d := by
  have hp := nn_pos hx hy h1 h2
  obtain ⟨s, s0, s1, s2⟩ := perp (w := a - b) hp
    (by rw [inner_sub_left, real_inner_comm x a, real_inner_comm x b, ax, bx, sub_self])
    (by rw [inner_sub_left, real_inner_comm y a, real_inner_comm y b, ay, by', sub_self])
  obtain ⟨t, t0, t1, t2⟩ := perp (w := a - d) hp
    (by rw [inner_sub_left, real_inner_comm x a, real_inner_comm x d, ax, dx, sub_self])
    (by rw [inner_sub_left, real_inner_comm y a, real_inner_comm y d, ay, dy, sub_self])
  simp only [PiLp.sub_apply] at s0 s1 s2 t0 t1 t2
  have hs0 : s ≠ 0 := by
    rintro rfl; exact hab (ext3 (by linarith) (by linarith) (by linarith))
  have ht0 : t ≠ 0 := by
    rintro rfl; exact had (ext3 (by linarith) (by linarith) (by linarith))
  rw [inner_eq] at ha hb hd
  have q1 : s * (2 * (a 0 * crs x y 0 + a 1 * crs x y 1 + a 2 * crs x y 2) - s * nn x y) = 0 := by
    have b0 : b 0 = a 0 - s * crs x y 0 := by linarith
    have b1 : b 1 = a 1 - s * crs x y 1 := by linarith
    have b2 : b 2 = a 2 - s * crs x y 2 := by linarith
    rw [b0, b1, b2] at hb
    simp only [nn]; linear_combination ha - hb
  have q2 : t * (2 * (a 0 * crs x y 0 + a 1 * crs x y 1 + a 2 * crs x y 2) - t * nn x y) = 0 := by
    have b0 : d 0 = a 0 - t * crs x y 0 := by linarith
    have b1 : d 1 = a 1 - t * crs x y 1 := by linarith
    have b2 : d 2 = a 2 - t * crs x y 2 := by linarith
    rw [b0, b1, b2] at hd
    simp only [nn]; linear_combination ha - hd
  have r1 := (mul_eq_zero.1 q1).resolve_left hs0
  have r2 := (mul_eq_zero.1 q2).resolve_left ht0
  have hst : s = t := by
    have : (s - t) * nn x y = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact absurd h hp.ne'
  subst hst
  exact ext3 (by linarith) (by linarith) (by linarith)

lemma eq_of_inner {r : ℝ} {x z : V} (hx : inner ℝ x x = r) (hz : inner ℝ z z = r)
    (h : inner ℝ x z = r) : z = x := by
  have : inner ℝ (z - x) (z - x) = (0:ℝ) := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, hx, hz, real_inner_comm x z, h]; ring
  exact sub_eq_zero.1 (inner_self_eq_zero.1 this)

lemma eq_neg_of_inner {r : ℝ} {x z : V} (hx : inner ℝ x x = r) (hz : inner ℝ z z = r)
    (h : inner ℝ x z = -r) : z = -x :=
  eq_of_inner (by rw [inner_neg_neg, hx]) hz (by rw [inner_neg_left, h, neg_neg])

/-- common points of prescribed inner products -/
def P (X : Finset V) (v w : ℝ) (x y : V) : Finset V := {z ∈ X | inner ℝ x z = v ∧ inner ℝ y z = w}
/-- the third class around `x` -/
def R (X : Finset V) (a b : ℝ) (x : V) : Finset V :=
  {z ∈ X | z ≠ x ∧ inner ℝ x z ≠ a ∧ inner ℝ x z ≠ b}

section
variable {r : ℝ} (X : Finset V) (hr : 0 < r) (hX : ∀ x ∈ X, inner ℝ x x = r)
include hr hX

lemma P_le (v w : ℝ) {x y : V} (hx : x ∈ X) (hy : y ∈ X) (h1 : x ≠ y) (h2 : x ≠ -y) :
    #(P X v w x y) ≤ 2 := by
  by_contra hcon
  obtain ⟨a, ha, b, hb, d, hd, hab, had, hbd⟩ := two_lt_card.1 (not_le.1 hcon)
  simp only [P, mem_filter] at ha hb hd
  exact hbd (no_three' (hX x hx) (hX y hy) h1 h2 (hX a ha.1) (hX b hb.1) (hX d hd.1)
    ha.2.1 hb.2.1 hd.2.1 ha.2.2 hb.2.2 hd.2.2 hab had)

lemma cover {a b : ℝ} {x y : V} (hx : x ∈ X) (hy : y ∈ X) (hne : x ≠ y) :
    #X ≤ #(({x, y} : Finset V) ∪ (R X a b x ∪ R X a b y)) + #(P X a a x y) + #(P X a b x y)
      + #(P X b a x y) + #(P X b b x y) := by
  have : X ⊆ ((((({x, y} : Finset V) ∪ (R X a b x ∪ R X a b y)) ∪ P X a a x y) ∪ P X a b x y)
      ∪ P X b a x y) ∪ P X b b x y := by
    intro z hz
    simp only [mem_union, mem_insert, mem_singleton, R, P, mem_filter, hz, true_and]
    by_cases p : z = x
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl p)))))
    by_cases q : z = y
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr q)))))
    by_cases a1 : inner ℝ x z = a
    · by_cases a3 : inner ℝ y z = a
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨a1, a3⟩)))
      by_cases a4 : inner ℝ y z = b
      · exact Or.inl (Or.inl (Or.inr ⟨a1, a4⟩))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr ⟨q, a3, a4⟩)))))
    by_cases a2 : inner ℝ x z = b
    · by_cases a3 : inner ℝ y z = a
      · exact Or.inl (Or.inr ⟨a2, a3⟩)
      by_cases a4 : inner ℝ y z = b
      · exact Or.inr ⟨a2, a4⟩
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr ⟨q, a3, a4⟩)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl ⟨p, a1, a2⟩)))))
  refine (card_le_card this).trans ?_
  refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
  refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
  refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
  exact card_union_le _ _

variable (h12 : #X = 12) {a b : ℝ} (hab : a ≠ b) (hR : ∑ x ∈ X, #(R X a b x) = 12)
include h12 hR

lemma R_pos {x : V} (hx : x ∈ X) : 1 ≤ #(R X a b x) := by
  by_contra h0
  have h0 : R X a b x = ∅ := by rw [← card_eq_zero]; omega
  have h2 : ∀ y ∈ (X.erase x).erase (-x), 2 ≤ #(R X a b y) := by
    intro y hy
    simp only [mem_erase] at hy
    have hne : x ≠ y := hy.2.1.symm
    have hnn : x ≠ -y := fun e => hy.1 (by rw [e, neg_neg])
    have h := cover X hr hX (a := a) (b := b) hx hy.2.2 hne
    have q1 := P_le X hr hX a a hx hy.2.2 hne hnn
    have q2 := P_le X hr hX a b hx hy.2.2 hne hnn
    have q3 := P_le X hr hX b a hx hy.2.2 hne hnn
    have q4 := P_le X hr hX b b hx hy.2.2 hne hnn
    have q5 := card_union_le ({x, y} : Finset V) (R X a b x ∪ R X a b y)
    rw [h0, empty_union, card_pair hne] at q5
    rw [h0, empty_union] at h
    omega
  have hc : 10 ≤ #((X.erase x).erase (-x)) := by
    have := pred_card_le_card_erase (s := X.erase x) (a := -x)
    have := card_erase_of_mem hx
    omega
  have hs : ∑ y ∈ (X.erase x).erase (-x), 2 ≤ ∑ y ∈ X, #(R X a b y) :=
    (sum_le_sum h2).trans (sum_le_sum_of_subset ((erase_subset _ _).trans (erase_subset _ _)))
  rw [sum_const, smul_eq_mul] at hs
  omega

lemma R_one {x : V} (hx : x ∈ X) : #(R X a b x) = 1 := by
  have h1 : ∑ x ∈ X, 1 = ∑ x ∈ X, #(R X a b x) := by rw [hR, sum_const, h12]; rfl
  exact ((sum_eq_sum_iff_of_le fun x hx => R_pos X hr hX h12 hR hx).1 h1 x hx).symm

lemma R_neg {x : V} (hx : x ∈ X) : R X a b x = {-x} := by
  obtain ⟨p, hp⟩ := card_eq_one.1 (R_one X hr hX h12 hR hx)
  have hpm : p ∈ R X a b x := by rw [hp]; exact mem_singleton_self _
  simp only [R, mem_filter] at hpm
  by_cases hneg : p = -x
  · rw [hp, hneg]
  exfalso
  have hxp : x ∈ R X a b p := by
    simp only [R, mem_filter]
    rw [real_inner_comm]
    exact ⟨hx, hpm.2.1.symm, hpm.2.2⟩
  obtain ⟨q, hq⟩ := card_eq_one.1 (R_one X hr hX h12 hR hpm.1)
  have hqx : x = q := by rw [hq] at hxp; exact mem_singleton.1 hxp
  have hne : x ≠ p := hpm.2.1.symm
  have hnn : x ≠ -p := fun e => hneg (by rw [e, neg_neg])
  have h := cover X hr hX (a := a) (b := b) hx hpm.1 hne
  have q1 := P_le X hr hX a a hx hpm.1 hne hnn
  have q2 := P_le X hr hX a b hx hpm.1 hne hnn
  have q3 := P_le X hr hX b a hx hpm.1 hne hnn
  have q4 := P_le X hr hX b b hx hpm.1 hne hnn
  have : (({x, p} : Finset V) ∪ (R X a b x ∪ R X a b p)) = {x, p} := by
    rw [hp, hq, ← hqx]; ext z; simp; tauto
  rw [this, card_pair hne] at h
  omega

lemma neg_mem {x : V} (hx : x ∈ X) : -x ∈ X := by
  have : -x ∈ R X a b x := by rw [R_neg X hr hX h12 hR hx]; exact mem_singleton_self _
  exact (mem_filter.1 this).1

lemma two_vals {x z : V} (hx : x ∈ X) (hz : z ∈ X) (h1 : z ≠ x) (h2 : z ≠ -x) :
    inner ℝ x z = a ∨ inner ℝ x z = b := by
  by_contra h
  push Not at h
  have : z ∈ R X a b x := mem_filter.2 ⟨hz, h1, h⟩
  rw [R_neg X hr hX h12 hR hx] at this
  exact h2 (mem_singleton.1 this)

lemma P_eq {x y : V} (hx : x ∈ X) (hy : y ∈ X) (hne : x ≠ y) (hnn : x ≠ -y) :
    #(P X a a x y) = 2 ∧ #(P X b b x y) = 2 := by
  have h := cover X hr hX (a := a) (b := b) hx hy hne
  have q1 := P_le X hr hX a a hx hy hne hnn
  have q2 := P_le X hr hX a b hx hy hne hnn
  have q3 := P_le X hr hX b a hx hy hne hnn
  have q4 := P_le X hr hX b b hx hy hne hnn
  have q5 := card_union_le ({x, y} : Finset V) (R X a b x ∪ R X a b y)
  have q6 := card_union_le (R X a b x) (R X a b y)
  rw [R_one X hr hX h12 hR hx, R_one X hr hX h12 hR hy] at q6
  rw [card_pair hne] at q5
  omega

include hab in
/-- there is `s > 0` such that all inner products off the diagonal and the antipodes are `±s` -/
lemma sign_form : ∃ s : ℝ, 0 < s ∧ (∀ x ∈ X, -x ∈ X) ∧
    (∀ x ∈ X, ∀ z ∈ X, z ≠ x → z ≠ -x → inner ℝ x z = s ∨ inner ℝ x z = -s) ∧
    (∀ x ∈ X, ∀ y ∈ X, x ≠ y → x ≠ -y → #(P X s s x y) = 2) := by
  have hn := fun x hx => neg_mem X hr hX h12 hR (x := x) hx
  have hv := fun x hx z hz => two_vals X hr hX h12 hR (x := x) (z := z) hx hz
  obtain ⟨x, hx⟩ : X.Nonempty := card_pos.1 (by omega)
  obtain ⟨y, hy⟩ : ((X.erase x).erase (-x)).Nonempty := by
    apply card_pos.1
    have := pred_card_le_card_erase (s := X.erase x) (a := -x)
    have := card_erase_of_mem hx
    omega
  simp only [mem_erase] at hy
  have hne : x ≠ y := hy.2.1.symm
  have hnn : x ≠ -y := fun e => hy.1 (by rw [e, neg_neg])
  -- a value v at (x,y) forces -v to be a value
  have key : ∀ v, v = a ∨ v = b → #(P X v v x y) = 2 → -v = a ∨ -v = b := by
    intro v hv' hc
    obtain ⟨z, hz⟩ : (P X v v x y).Nonempty := card_pos.1 (by omega)
    simp only [P, mem_filter] at hz
    have hzx : z ≠ x := by
      rintro rfl
      have e : v = r := by rw [← hz.2.1, hX z hx]
      exact hne (eq_of_inner (hX y hy.2.2) (hX z hx) (by rw [hz.2.2, e]))
    have hzx' : z ≠ -x := by
      rintro rfl
      have e : -v = r := by rw [← hz.2.1, inner_neg_right, hX x hx, neg_neg]
      refine hne (eq_of_inner (hX y hy.2.2) (hX x hx) ?_)
      have := hz.2.2
      rw [inner_neg_right] at this
      linarith
    have := hv x hx (-z) (hn z hz.1) (fun e => hzx' (by rw [← e, neg_neg]))
      (fun e => hzx (neg_injective e))
    rwa [inner_neg_right, hz.2.1] at this
  obtain ⟨ca, cb⟩ := P_eq X hr hX h12 hR hx hy.2.2 hne hnn
  have hba : b = -a := by
    rcases key a (Or.inl rfl) ca with h | h
    · rcases key b (Or.inr rfl) cb with h' | h'
      · linarith
      · exact absurd (by linarith) hab
    · exact h.symm
  subst hba
  have hPe := fun x hx y hy => P_eq X hr hX h12 hR (x := x) (y := y) hx hy
  rcases lt_trichotomy a 0 with h | h | h
  · refine ⟨-a, by linarith, hn, fun x hx z hz h1 h2 => ?_, fun x hx y hy h1 h2 =>
      (hPe x hx y hy h1 h2).2⟩
    rw [neg_neg]; exact (hv x hx z hz h1 h2).symm
  · exact absurd (by rw [h]; simp) hab
  · exact ⟨a, h, hn, hv, fun x hx y hy h1 h2 => (hPe x hx y hy h1 h2).1⟩
end

/-- the inner product table of six vertices, one from each axis -/
structure Frame (r s : ℝ) (x y z w w' w'' : V) : Prop where
  xx : inner ℝ x x = r
  yy : inner ℝ y y = r
  zz : inner ℝ z z = r
  xy : inner ℝ x y = s
  xz : inner ℝ x z = s
  yz : inner ℝ y z = s
  ww : inner ℝ w w = r
  xw : inner ℝ x w = s
  yw : inner ℝ y w = s
  zw : inner ℝ z w = -s
  xw' : inner ℝ x w' = s
  yw' : inner ℝ y w' = -s
  zw' : inner ℝ z w' = s
  xw'' : inner ℝ x w'' = -s
  yw'' : inner ℝ y w'' = s
  zw'' : inner ℝ z w'' = s
  n1 : inner ℝ w' w' = r
  n2 : inner ℝ w'' w'' = r

lemma exists_frame {r s : ℝ} (X : Finset V) (hr : 0 < r) (hX : ∀ x ∈ X, inner ℝ x x = r)
    (h12 : #X = 12) (hs : 0 < s) (hn : ∀ x ∈ X, -x ∈ X)
    (hv : ∀ x ∈ X, ∀ z ∈ X, z ≠ x → z ≠ -x → inner ℝ x z = s ∨ inner ℝ x z = -s)
    (hP : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → x ≠ -y → #(P X s s x y) = 2) :
    ∃ x y z w w' w'' : V, Frame r s x y z w w' w'' ∧
      ∀ u, u ∈ X ↔ (u = x ∨ u = y ∨ u = z ∨ u = w ∨ u = w' ∨ u = w'') ∨
        (-u = x ∨ -u = y ∨ -u = z ∨ -u = w ∨ -u = w' ∨ -u = w'') := by
  obtain ⟨x, hx⟩ : X.Nonempty := card_pos.1 (by omega)
  obtain ⟨y0, hy0⟩ : ((X.erase x).erase (-x)).Nonempty := by
    apply card_pos.1
    have := pred_card_le_card_erase (s := X.erase x) (a := -x)
    have := card_erase_of_mem hx
    omega
  simp only [mem_erase] at hy0
  -- `s ≠ ±r`
  have hsr : s ≠ r ∧ -s ≠ r := by
    have hne : x ≠ y0 := hy0.2.1.symm
    have hnn : x ≠ -y0 := fun e => hy0.1 (by rw [e, neg_neg])
    refine ⟨?_, by linarith⟩
    rintro rfl
    obtain ⟨z, hz⟩ : (P X s s x y0).Nonempty := card_pos.1 (by rw [hP x hx y0 hy0.2.2 hne hnn]; omega)
    simp only [P, mem_filter] at hz
    have e1 := eq_of_inner (hX x hx) (hX z hz.1) hz.2.1
    have e2 := eq_of_inner (hX y0 hy0.2.2) (hX z hz.1) hz.2.2
    exact hne (e1.symm.trans e2)
  -- inner product `±s` implies distinct from `±`
  have dist : ∀ p ∈ X, ∀ q ∈ X, inner ℝ p q = s → p ≠ q ∧ p ≠ -q := by
    intro p hp q hq h
    refine ⟨?_, ?_⟩
    · rintro rfl; exact hsr.1 (by rw [← h, hX p hp])
    · rintro rfl; rw [inner_neg_left, hX q hq] at h; exact hsr.2 (by linarith)
  obtain ⟨y, hy, hxy⟩ : ∃ y ∈ X, inner ℝ x y = s := by
    obtain ⟨z, hz⟩ : (P X s s x y0).Nonempty := card_pos.1 (by
      rw [hP x hx y0 hy0.2.2 hy0.2.1.symm fun e => hy0.1 (by rw [e, neg_neg])]; omega)
    simp only [P, mem_filter] at hz
    exact ⟨z, hz.1, hz.2.1⟩
  -- partner: the second common neighbour
  have partner : ∀ p ∈ X, ∀ q ∈ X, ∀ t ∈ X, inner ℝ p q = s → inner ℝ p t = s →
      inner ℝ q t = s → ∃ w ∈ X, w ≠ t ∧ P X s s p q = {t, w} ∧ inner ℝ p w = s ∧
        inner ℝ q w = s := by
    intro p hp q hq t ht h1 h2 h3
    obtain ⟨d1, d2⟩ := dist p hp q hq h1
    have hc := hP p hp q hq d1 d2
    have htm : t ∈ P X s s p q := mem_filter.2 ⟨ht, h2, h3⟩
    obtain ⟨w, hw⟩ : ((P X s s p q).erase t).Nonempty :=
      card_pos.1 (by rw [card_erase_of_mem htm]; omega)
    have hw' := mem_erase.1 hw
    have hwm := mem_filter.1 hw'.2
    refine ⟨w, hwm.1, hw'.1, ?_, hwm.2.1, hwm.2.2⟩
    refine (eq_of_subset_of_card_le ?_ ?_).symm
    · intro k hk
      rcases mem_insert.1 hk with rfl | hk
      · exact htm
      · rw [mem_singleton.1 hk]; exact hw'.2
    · rw [hc, card_pair hw'.1.symm]
  obtain ⟨d1, d2⟩ := dist x hx y hy hxy
  obtain ⟨z, hzm⟩ : (P X s s x y).Nonempty := card_pos.1 (by rw [hP x hx y hy d1 d2]; omega)
  obtain ⟨hz, hxz, hyz⟩ := mem_filter.1 hzm
  have hyx : inner ℝ y x = s := by rw [real_inner_comm]; exact hxy
  have hzx : inner ℝ z x = s := by rw [real_inner_comm]; exact hxz
  have hzy : inner ℝ z y = s := by rw [real_inner_comm]; exact hyz
  obtain ⟨w, hw, hwz, Pw, xw, yw⟩ := partner x hx y hy z hz hxy hxz hyz
  obtain ⟨w', hw', hwy, Pw', xw', zw'⟩ := partner x hx z hz y hy hxz hxy hzy
  obtain ⟨w'', hw'', hwx, Pw'', yw'', zw''⟩ := partner y hy z hz x hx hyz hyx hzx
  have ddxz := dist x hx z hz hxz
  have ddyz := dist y hy z hz hyz
  -- every other point is, up to sign, one of the partners
  have cl : ∀ u ∈ X, u ≠ x → u ≠ -x → u ≠ y → u ≠ -y → u ≠ z → u ≠ -z →
      (u = w ∨ u = w' ∨ u = w'') ∨ (-u = w ∨ -u = w' ∨ -u = w'') := by
    have aux : ∀ u ∈ X, u ≠ x → u ≠ y → u ≠ z → 
        ((inner ℝ x u = s ∧ inner ℝ y u = s) ∨ (inner ℝ x u = s ∧ inner ℝ z u = s) ∨
          (inner ℝ y u = s ∧ inner ℝ z u = s)) → u = w ∨ u = w' ∨ u = w'' := by
      intro u hu h1 h2 h3 h
      rcases h with h | h | h
      · have : u ∈ P X s s x y := mem_filter.2 ⟨hu, h⟩
        rw [Pw, mem_insert, mem_singleton] at this
        exact Or.inl (this.resolve_left h3)
      · have : u ∈ P X s s x z := mem_filter.2 ⟨hu, h⟩
        rw [Pw', mem_insert, mem_singleton] at this
        exact Or.inr (Or.inl (this.resolve_left h2))
      · have : u ∈ P X s s y z := mem_filter.2 ⟨hu, h⟩
        rw [Pw'', mem_insert, mem_singleton] at this
        exact Or.inr (Or.inr (this.resolve_left h1))
    intro u hu h1 h1' h2 h2' h3 h3'
    have n1 : -u ≠ x := fun e => h1' (by rw [← e, neg_neg])
    have n2 : -u ≠ y := fun e => h2' (by rw [← e, neg_neg])
    have n3 : -u ≠ z := fun e => h3' (by rw [← e, neg_neg])
    have A1 := aux u hu h1 h2 h3
    have A2 := aux (-u) (hn u hu) n1 n2 n3
    simp only [inner_neg_right, neg_eq_iff_eq_neg] at A2
    have c1 := hv x hx u hu h1 h1'
    have c2 := hv y hy u hu h2 h2'
    have c3 := hv z hz u hu h3 h3'
    simp only [neg_eq_iff_eq_neg]
    rcases c1 with c1 | c1 <;> rcases c2 with c2 | c2 <;> rcases c3 with c3 | c3 <;>
      first
        | exact Or.inl (A1 (Or.inl ⟨c1, c2⟩))
        | exact Or.inl (A1 (Or.inr (Or.inl ⟨c1, c3⟩)))
        | exact Or.inl (A1 (Or.inr (Or.inr ⟨c2, c3⟩)))
        | exact Or.inr (A2 (Or.inl ⟨c1, c2⟩))
        | exact Or.inr (A2 (Or.inr (Or.inl ⟨c1, c3⟩)))
        | exact Or.inr (A2 (Or.inr (Or.inr ⟨c2, c3⟩)))
  -- the partner is not adjacent to the third vertex
  have hzw : inner ℝ z w = -s := by
    have hne1 := dist x hx w hw xw
    have hne2 := dist y hy w hw yw
    have hwnz : w ≠ -z := by
      rintro rfl; rw [inner_neg_right, hxz] at xw; linarith
    refine (hv z hz w hw hwz hwnz).resolve_left fun hzw => ?_
    -- then all three partners coincide
    have e1 : w = w' := by
      have : w ∈ P X s s x z := mem_filter.2 ⟨hw, xw, hzw⟩
      rw [Pw', mem_insert, mem_singleton] at this
      exact this.resolve_left hne2.1.symm
    have e2 : w = w'' := by
      have : w ∈ P X s s y z := mem_filter.2 ⟨hw, yw, hzw⟩
      rw [Pw'', mem_insert, mem_singleton] at this
      exact this.resolve_left hne1.1.symm
    subst e1; subst e2
    have hsub : X ⊆ {x, -x, y, -y, z, -z, w, -w} := by
      intro u hu
      simp only [mem_insert, mem_singleton]
      by_contra hcon
      push Not at hcon
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hcon
      have a9 : -u ≠ w := fun e => a8 (by rw [← e, neg_neg])
      have := cl u hu a1 a2 a3 a4 a5 a6
      tauto
    have := card_le_card hsub
    have := card_insert_le x {-x, y, -y, z, -z, w, -w}
    have := card_insert_le (-x) {y, -y, z, -z, w, -w}
    have := card_le_six (a := y) (b := -y) (c := z) (d := -z) (e := w) (f := -w)
    omega
  have hyw' : inner ℝ y w' = -s := by
    have hwny : w' ≠ -y := by
      rintro rfl; rw [inner_neg_right, hxy] at xw'; linarith
    refine (hv y hy w' hw' hwy hwny).resolve_left fun h => ?_
    have : w' ∈ P X s s x y := mem_filter.2 ⟨hw', xw', h⟩
    rw [Pw, mem_insert, mem_singleton] at this
    rcases this with e | e
    · exact (dist z hz w' hw' zw').1 e.symm
    · rw [e, hzw] at zw'; linarith
  have hxw'' : inner ℝ x w'' = -s := by
    have hwnx : w'' ≠ -x := by
      rintro rfl; rw [inner_neg_right, hyx] at yw''; linarith
    refine (hv x hx w'' hw'' hwx hwnx).resolve_left fun h => ?_
    have : w'' ∈ P X s s x y := mem_filter.2 ⟨hw'', h, yw''⟩
    rw [Pw, mem_insert, mem_singleton] at this
    rcases this with e | e
    · exact (dist z hz w'' hw'' zw'').1 e.symm
    · rw [e, hzw] at zw''; linarith
  refine ⟨x, y, z, w, w', w'', ⟨hX x hx, hX y hy, hX z hz, hxy, hxz, hyz, hX w hw, xw, yw, hzw,
    xw', hyw', zw', hxw'', yw'', zw'', hX w' hw', hX w'' hw''⟩, fun u => ⟨fun hu => ?_, ?_⟩⟩
  · by_cases a1 : u = x; · tauto
    by_cases a2 : u = -x; · right; left; rw [a2, neg_neg]
    by_cases a3 : u = y; · tauto
    by_cases a4 : u = -y; · right; right; left; rw [a4, neg_neg]
    by_cases a5 : u = z; · tauto
    by_cases a6 : u = -z; · right; right; right; left; rw [a6, neg_neg]
    have := cl u hu a1 a2 a3 a4 a5 a6
    tauto
  · have back : ∀ v ∈ X, -u = v → u ∈ X := fun v hv e => by
      have := hn v hv; rwa [← e, neg_neg] at this
    rintro ((rfl | rfl | rfl | rfl | rfl | rfl) | (h | h | h | h | h | h))
    all_goals first | assumption | skip
    · exact back _ hx h
    · exact back _ hy h
    · exact back _ hz h
    · exact back _ hw h
    · exact back _ hw' h
    · exact back _ hw'' h
end
end Ico
