import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Chores

abbrev Bundle := ℝ × ℝ

/-- Demand at nonnegative prices p,q for costs (r,1), with realized cost d. -/
structure Buy (p q r d : ℝ) (z : Bundle) : Prop where
  x : 0 ≤ z.1
  y : 0 ≤ z.2
  cost : d = r*z.1 + z.2
  budget : 1 ≤ p*z.1 + q*z.2
  opt : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 1 ≤ p*a + q*b → d ≤ r*a + b

/-- Necessary conditions. w is the amount earned on chore one. -/
structure Info (p q r d w : ℝ) : Prop where
  bot : 0 ≤ w
  top : w ≤ 1
  left : r*q < p → w = 1
  right : p < r*q → w = 0
  pos : 0 < d
  first : d*p ≤ r
  second : d*q ≤ 1
  tight : d*p = r ∨ d*q = 1

variable {p q r d : ℝ} {z : Bundle}

lemma Buy.freeX (h : Buy p q r d z) (hr : 0 < r) (hp : p = 0) : z.1 = 0 := by
  have b := h.budget
  rw [hp, zero_mul] at b
  have h' := h.opt 0 z.2 le_rfl h.y (by simpa using b)
  by_contra hn
  have hx := mul_pos hr (lt_of_le_of_ne h.x (Ne.symm hn))
  linarith [h.cost]

lemma Buy.freeY (h : Buy p q r d z) (hq : q = 0) : z.2 = 0 := by
  have b := h.budget
  rw [hq, zero_mul] at b
  have h' := h.opt z.1 0 h.x le_rfl (by simpa using b)
  linarith [h.cost, h.y]

lemma Buy.info (h : Buy p q r d z) (hr : 0 < r) (hp : 0 < p) (hq : 0 < q) :
    Info p q r d (p*z.1) := by
  have a : d*p ≤ r := by
    have u := h.opt (1/p) 0 (div_nonneg zero_le_one hp.le) le_rfl
      (by simp [mul_inv_cancel₀ hp.ne'])
    apply (le_div_iff₀ hp).mp
    simpa [div_eq_mul_inv] using u
  have b : d*q ≤ 1 := by
    have u := h.opt 0 (1/q) le_rfl (div_nonneg zero_le_one hq.le)
      (by simp [mul_inv_cancel₀ hq.ne'])
    apply (le_div_iff₀ hq).mp
    simpa using u
  have nonempty : 0 < z.1 ∨ 0 < z.2 := by
    rcases h.x.eq_or_lt with hx | hx
    · right
      rcases h.y.eq_or_lt with hy | hy
      · have := h.budget
        rw [← hx, ← hy] at this
        linarith
      · exact hy
    · exact Or.inl hx
  have hd : 0 < d := by
    rcases nonempty with u | u
    · linarith [h.cost, mul_pos hr u, h.y]
    · linarith [h.cost, mul_nonneg hr.le h.x]
  have ax := mul_le_mul_of_nonneg_right a h.x
  have by' := mul_le_mul_of_nonneg_right b h.y
  have eq : p*z.1 + q*z.2 = 1 := by
    apply le_antisymm _ h.budget
    apply le_of_mul_le_mul_left _ hd
    linarith only [ax, by', h.cost]
  have ax' : 0 < z.1 → d*p = r := by
    intro u
    apply le_antisymm a
    apply le_of_mul_le_mul_right _ u
    linarith only [by', h.cost, congrArg (fun s => d*s) eq]
  have by'' : 0 < z.2 → d*q = 1 := by
    intro u
    apply le_antisymm b
    apply le_of_mul_le_mul_right _ u
    linarith only [ax, h.cost, congrArg (fun s => d*s) eq]
  refine ⟨mul_nonneg hp.le h.x, by linarith [mul_nonneg hq.le h.y], ?_, ?_,
          hd, a, b, nonempty.imp ax' by''⟩
  · intro l
    rcases h.y.eq_or_lt with u | u
    · rw [← u] at eq
      linarith
    · have lo := mul_lt_mul_of_pos_left l hd
      linarith only [lo, a, congrArg (fun s => r*s) (by'' u)]
  · intro l
    rcases h.x.eq_or_lt with u | u
    · rw [← u, mul_zero]
    · have lo := mul_lt_mul_of_pos_left l hd
      linarith only [lo, mul_le_mul_of_nonneg_left b hr.le, ax' u]


/-- One agent with costs (7/13,1) and two with (12/13,1), two unit chores, equal incomes. -/
def CE3 (b c d : ℝ) : Prop :=
  ∃ (t u : ℝ) (zb zc zd : Bundle), 0 ≤ t ∧ 0 ≤ u ∧ t+u = 3 ∧
    zb.1 + zc.1 + zd.1 = 1 ∧ zb.2 + zc.2 + zd.2 = 1 ∧
    Buy t u (7/13) b zb ∧ Buy t u (12/13) c zc ∧ Buy t u (12/13) d zd

/-- The same three agents and one more with costs (7/13,1). -/
def CE4 (a b c d : ℝ) : Prop :=
  ∃ (t u : ℝ) (za zb zc zd : Bundle), 0 ≤ t ∧ 0 ≤ u ∧ t+u = 4 ∧
    za.1 + zb.1 + zc.1 + zd.1 = 1 ∧ za.2 + zb.2 + zc.2 + zd.2 = 1 ∧
    Buy t u (7/13) a za ∧ Buy t u (7/13) b zb ∧ Buy t u (12/13) c zc ∧ Buy t u (12/13) d zd

lemma small {b c d : ℝ} (h : CE3 b c d) : b ≤ 175/468 := by
  obtain ⟨t,u,zb,zc,zd,ht,hu,tot,sx,sy,hb,hc,hd⟩ := h
  have pt : 0 < t := by
    rcases ht.eq_or_lt with l | l
    · rw [hb.freeX (by norm_num) l.symm, hc.freeX (by norm_num) l.symm, hd.freeX (by norm_num) l.symm] at sx
      norm_num at sx
    · exact l
  have pu : 0 < u := by
    rcases hu.eq_or_lt with l | l
    · rw [hb.freeY l.symm, hc.freeY l.symm, hd.freeY l.symm] at sy
      norm_num at sy
    · exact l
  have B := hb.info (by norm_num) pt pu
  have C := hc.info (by norm_num) pt pu
  have D := hd.info (by norm_num) pt pu
  have s : t*zb.1 + t*zc.1 + t*zd.1 = t := by
    simpa only [mul_add, mul_one] using congrArg (fun s => t*s) sx
  have lower : 36/25 ≤ t := by
    by_contra! l
    have c0 := C.right (by linarith)
    have d0 := D.right (by linarith)
    have b0 := B.right (by linarith [B.top])
    linarith
  linarith [B.first, mul_le_mul_of_nonneg_left lower B.pos.le]

lemma large {a b c d : ℝ} (h : CE4 a b c d) : 5/13 ≤ b := by
  obtain ⟨t,u,za,zb,zc,zd,ht,hu,tot,sx,sy,ha,hb,hc,hd⟩ := h
  have pt : 0 < t := by
    rcases ht.eq_or_lt with l | l
    · rw [ha.freeX (by norm_num) l.symm, hb.freeX (by norm_num) l.symm, hc.freeX (by norm_num) l.symm, hd.freeX (by norm_num) l.symm] at sx
      norm_num at sx
    · exact l
  have pu : 0 < u := by
    rcases hu.eq_or_lt with l | l
    · rw [ha.freeY l.symm, hb.freeY l.symm, hc.freeY l.symm, hd.freeY l.symm] at sy
      norm_num at sy
    · exact l
  have A := ha.info (by norm_num) pt pu
  have B := hb.info (by norm_num) pt pu
  have C := hc.info (by norm_num) pt pu
  have D := hd.info (by norm_num) pt pu
  have s : t*za.1 + t*zb.1 + t*zc.1 + t*zd.1 = t := by
    simpa only [mul_add, mul_one] using congrArg (fun s => t*s) sx
  have upper : t ≤ 7/5 := by
    by_contra! l
    have a1 := A.left (by linarith)
    have b1 := B.left (by linarith)
    have c1 := C.left (by linarith [C.bot, D.bot])
    have d1 := D.left (by linarith [C.bot, D.bot])
    linarith
  have lower : 7/5 ≤ t := by
    by_contra! l
    linarith [A.right (by linarith), B.right (by linarith), C.right (by linarith), D.right (by linarith)]
  rcases B.tight with h1 | h2
  · linarith [mul_le_mul_of_nonneg_left upper B.pos.le]
  · linarith [mul_le_mul_of_nonneg_left (show u ≤ 13/5 by linarith) B.pos.le]

/-- In every competitive outcome before and after the entry, incumbent B is strictly worse off after. -/
theorem harmed {b c d a' b' c' d' : ℝ} (h : CE3 b c d) (h' : CE4 a' b' c' d') : b < b' := by
  linarith [small h, large h']

#print axioms harmed

/-- Non-vacuity: both markets do have competitive outcomes. -/
lemma mk {p q r d : ℝ} {z : Bundle} (hx : 0 ≤ z.1) (hy : 0 ≤ z.2) (hc : d = r*z.1+z.2)
    (hb : 1 ≤ p*z.1+q*z.2) (hd : 0 ≤ d) (h1 : d*p ≤ r) (h2 : d*q ≤ 1) : Buy p q r d z :=
  ⟨hx, hy, hc, hb, fun a b ha hb' e => by
    nlinarith [mul_le_mul_of_nonneg_right h1 ha, mul_le_mul_of_nonneg_right h2 hb', mul_le_mul_of_nonneg_left e hd]⟩

theorem exists3 : CE3 (175/468) (25/39) (25/39) := by
  refine ⟨36/25, 39/25, (25/36,0), (11/72,1/2), (11/72,1/2), ?_, ?_, ?_, ?_, ?_, mk ?_ ?_ ?_ ?_ ?_ ?_ ?_, mk ?_ ?_ ?_ ?_ ?_ ?_ ?_, mk ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> norm_num

theorem exists4 : CE4 (5/13) (5/13) (5/13) (5/13) := by
  refine ⟨7/5, 13/5, (1/2,3/26), (1/2,3/26), (0,5/13), (0,5/13), ?_, ?_, ?_, ?_, ?_, mk ?_ ?_ ?_ ?_ ?_ ?_ ?_, mk ?_ ?_ ?_ ?_ ?_ ?_ ?_, mk ?_ ?_ ?_ ?_ ?_ ?_ ?_, mk ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> norm_num

#print axioms exists3
#print axioms exists4
end Chores
