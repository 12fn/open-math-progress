import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset
noncomputable section
namespace Moran

structure Game where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  ha : 0 < a
  hb : 0 < b
  hac : a ≤ c
  hbd : b ≤ d

def x (m j : ℕ) : ℝ := j / (m : ℝ)
def mix (u v z : ℝ) := u*z + v*(1-z)

namespace Game
variable (g : Game)
def A (m j : ℕ) := mix g.a g.b (x m j)
def B (m j : ℕ) := mix g.c g.d (x m j)
def R (m j : ℕ) := g.B m j / g.A m j
def P (m j : ℕ) := ∏ i ∈ range j, g.R m (i+1)
def T (m j : ℕ) := g.A m j * g.P m j
def S (m : ℕ) := ∑ j ∈ range (m+1), g.T m j

variable {m j : ℕ}
lemma xpos (m j : ℕ) : 0 ≤ x m j := by unfold x; positivity

lemma xle (hm : 0 < m) (hj : j ≤ m) : x m j ≤ 1 := by
  have h : 0 < (m : ℝ) := by exact_mod_cast hm
  rw [x, div_le_iff₀ h, one_mul]
  exact_mod_cast hj

lemma left (hm : 0 < m) (j : ℕ) : x (m+1) j ≤ x m j := by
  unfold x
  push_cast
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

lemma right (hm : 0 < m) (hj : j ≤ m) : x m j ≤ x (m+1) (j+1) := by
  have h : (j : ℝ) ≤ m := by exact_mod_cast hj
  unfold x
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

lemma apos (hm : 0 < m) (hj : j ≤ m) : 0 < g.A m j := by
  have u := xpos m j
  have v := sub_nonneg.mpr (xle hm hj)
  unfold A mix
  rcases u.eq_or_lt with e | e
  · rw [← e]; simpa using g.hb
  exact add_pos_of_pos_of_nonneg (mul_pos g.ha e) (mul_nonneg g.hb.le v)

lemma rone (hm : 0 < m) (hj : j ≤ m) : 1 ≤ g.R m j := by
  rw [R, le_div_iff₀ (g.apos hm hj), one_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right g.hac (xpos _ _))
    (mul_le_mul_of_nonneg_right g.hbd (sub_nonneg.mpr (xle hm hj)))

lemma psucc (m j : ℕ) : g.P m (j+1) = g.P m j * g.R m (j+1) := prod_range_succ _ _
@[simp] lemma pzero (m : ℕ) : g.P m 0 = 1 := by simp [P]
@[simp] lemma azero (m : ℕ) : g.A m 0 = g.b := by simp [A, mix, x]

lemma pone (hm : 0 < m) (hj : j ≤ m) : 1 ≤ g.P m j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [psucc]
    exact one_le_mul_of_one_le_of_one_le (ih (by omega)) (g.rone hm hj)

lemma ppos (hm : 0 < m) (hj : j ≤ m) : 0 < g.P m j :=
  lt_of_lt_of_le zero_lt_one (g.pone hm hj)

lemma pmono (hm : 0 < m) {k : ℕ} (hjk : j ≤ k) (hk : k ≤ m) : g.P m j ≤ g.P m k := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    rw [psucc]
    exact (ih (by omega)).trans (le_mul_of_one_le_right
      (g.ppos hm (by omega : k ≤ m)).le (g.rone hm hk))

def delta := g.b*g.c - g.a*g.d

lemma rcmp {n i : ℕ} (hm : 0 < m) (hj : j ≤ m) (hn : 0 < n) (hi : i ≤ n)
    (h : 0 ≤ g.delta * (x n i - x m j)) : g.R m j ≤ g.R n i := by
  rw [R, R, div_le_div_iff₀ (g.apos hm hj) (g.apos hn hi)]
  unfold A B mix
  unfold delta at h
  linarith only [h]

lemma pleft (hd : g.delta ≤ 0) (hm : 0 < m) (hj : j ≤ m) :
    g.P m j ≤ g.P (m+1) j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [psucc, psucc]
    exact mul_le_mul (ih (by omega)) (g.rcmp hm hj (by omega) (by omega)
      (mul_nonneg_of_nonpos_of_nonpos hd (sub_nonpos.mpr (left hm _))))
      (zero_le_one.trans (g.rone hm hj)) (g.ppos (by omega) (by omega)).le

lemma pright (hd : 0 ≤ g.delta) (hm : 0 < m) (hj : j ≤ m) :
    g.P m j ≤ g.P (m+1) (j+1) := by
  induction j with
  | zero => rw [pzero]; exact g.pone (by omega) (by omega)
  | succ j ih =>
    rw [psucc, psucc (m := m+1)]
    exact mul_le_mul (ih (by omega)) (g.rcmp hm hj (by omega) (by omega)
      (mul_nonneg hd (sub_nonneg.mpr (right hm hj))))
      (zero_le_one.trans (g.rone hm hj)) (g.ppos (by omega) (by omega)).le


lemma weight (hm : 0 < m) (hj : j ≤ m) :
    g.A m j < g.A (m+1) j + g.a / ((m:ℝ)+1) := by
  have h : 0 < mix g.b g.a (x m j) := by
    have u := xpos m j
    have v := sub_nonneg.mpr (xle hm hj)
    unfold mix
    rcases u.eq_or_lt with e | e
    · rw [← e]; simpa using g.ha
    exact add_pos_of_pos_of_nonneg (mul_pos g.hb e) (mul_nonneg g.ha.le v)
  have e : g.A (m+1) j + g.a / ((m:ℝ)+1) - g.A m j =
      mix g.b g.a (x m j) / ((m:ℝ)+1) := by
    unfold A mix x
    push_cast
    field_simp
    ring
  rw [← sub_pos, e]
  exact div_pos h (by positivity)

lemma leftSum (hd : g.delta ≤ 0) (hm : 0 < m) : g.S m < g.S (m+1) := by
  let C := g.a / ((m:ℝ)+1) * g.P (m+1) (m+1)
  have h : ∑ j ∈ range (m+1), g.T m j <
      ∑ j ∈ range (m+1), (g.T (m+1) j + C) := by
    apply sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (by omega))
    intro j hj
    have hj' : j ≤ m := Nat.le_of_lt_succ (mem_range.mp hj)
    have hp := g.pleft hd hm hj'
    unfold T
    refine (mul_lt_mul_of_pos_right (g.weight hm hj') (g.ppos hm hj')).trans_le ?_
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hp (g.apos (by omega) (by omega)).le)
      (mul_le_mul_of_nonneg_left (hp.trans (g.pmono (by omega) (by omega) le_rfl))
        (div_nonneg g.ha.le (by positivity)))
  have e : ∑ _j ∈ range (m+1), C = g.T (m+1) (m+1) := by
    have he : g.A (m+1) (m+1) = g.a := by
      simp [A, mix, x, div_self (show ((m:ℝ)+1) ≠ 0 by positivity)]
    rw [sum_const, card_range, nsmul_eq_mul, T, he]
    unfold C
    push_cast
    field_simp
  rw [sum_add_distrib, e] at h
  unfold S
  rw [sum_range_succ (g.T (m+1))]
  exact h

lemma rightSum (hd : 0 ≤ g.delta) (hab : g.b ≤ g.a) (hm : 0 < m) :
    g.S m < g.S (m+1) := by
  unfold S
  rw [sum_range_succ' (g.T (m+1))]
  apply lt_add_of_le_of_pos
  · apply sum_le_sum
    intro j hj
    have hj' : j ≤ m := Nat.le_of_lt_succ (mem_range.mp hj)
    have h : g.A m j ≤ g.A (m+1) (j+1) := by
      unfold A mix
      linarith only [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr (right hm hj'))]
    exact mul_le_mul h (g.pright hd hm hj') (g.ppos hm hj').le
      (g.apos (by omega) (by omega)).le
  · simpa [T] using g.hb


def r := g.d / g.b
def s := g.delta / g.b
def base (m j : ℕ) := g.A m j * g.r^j
def V (m j : ℕ) := g.T m j - g.base m j
def step (m j : ℕ) := g.r * (g.A m (j+1) / g.A m j)

lemma rpos : 0 < g.r := div_pos (g.hb.trans_le g.hbd) g.hb
lemma snonneg (hd : 0 ≤ g.delta) : 0 ≤ g.s := div_nonneg hd g.hb.le

lemma stepPos (hm : 0 < m) (hj : j+1 ≤ m) : 0 < g.step m j :=
  mul_pos g.rpos (div_pos (g.apos hm hj) (g.apos hm (by omega)))

lemma stepCmp (hab : g.a ≤ g.b) (hm : 0 < m) (hj : j+1 ≤ m) :
    g.step m j ≤ g.step (m+1) (j+1) := by
  apply mul_le_mul_of_nonneg_left _ g.rpos.le
  rw [div_le_div_iff₀ (g.apos hm (by omega)) (g.apos (by omega) (by omega))]
  have e : g.A (m+1) (j+1+1) * g.A m j - g.A m (j+1) * g.A (m+1) (j+1) =
      g.a * (g.b - g.a) / ((m:ℝ) * (m+1:ℝ)) := by
    unfold A mix x
    push_cast
    field_simp
    ring
  rw [← sub_nonneg, e]
  exact div_nonneg (mul_nonneg g.ha.le (sub_nonneg.mpr hab)) (by positivity)

lemma expandB (m j : ℕ) : g.B m j = g.r * g.A m j + g.s * x m j := by
  have hb := g.hb
  unfold B r A s delta mix
  field_simp
  ring

lemma vsucc (hm : 0 < m) (hj : j+1 ≤ m) :
    g.V m (j+1) = g.step m j * g.V m j + g.s * x m (j+1) * g.P m j := by
  have h := g.apos hm hj
  have h' := g.apos hm (show j ≤ m by omega)
  unfold V T base step
  rw [psucc, R, expandB, pow_succ]
  field_simp
  ring

@[simp] lemma vzero (m : ℕ) : g.V m 0 = 0 := by simp [V, base, T]

lemma vnonneg (hd : 0 ≤ g.delta) (hm : 0 < m) (hj : j ≤ m) : 0 ≤ g.V m j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [vsucc _ hm hj]
    exact add_nonneg (mul_nonneg (g.stepPos hm hj).le (ih (by omega)))
      (mul_nonneg (mul_nonneg (g.snonneg hd) (xpos _ _)) (g.ppos hm (by omega)).le)

lemma vright (hd : 0 ≤ g.delta) (hab : g.a ≤ g.b) (hm : 0 < m) (hj : j ≤ m) :
    g.V m j ≤ g.V (m+1) (j+1) := by
  induction j with
  | zero =>
    rw [vzero]
    exact g.vnonneg hd (by omega) (by omega)
  | succ j ih =>
    rw [g.vsucc hm hj, g.vsucc (show 0 < m+1 by omega) (by omega)]
    have hj' : j ≤ m := by omega
    exact add_le_add (mul_le_mul (g.stepCmp hab hm hj) (ih hj') (g.vnonneg hd hm hj')
      (g.stepPos (by omega) (by omega)).le)
      (mul_le_mul (mul_le_mul_of_nonneg_left (right hm hj) (g.snonneg hd))
        (g.pright hd hm hj') (g.ppos hm hj').le (mul_nonneg (g.snonneg hd) (xpos _ _)))


lemma splitSum (m : ℕ) : g.S m = (∑ j ∈ range (m+1), g.base m j) +
    ∑ j ∈ range (m+1), g.V m j := by
  rw [← sum_add_distrib]
  exact sum_congr rfl fun j _ => (add_sub_cancel _ _).symm

lemma mixedSum (hd : 0 ≤ g.delta) (hab : g.a ≤ g.b) (hm : 0 < m) :
    g.S m < g.S (m+1) := by
  rw [splitSum, splitSum, sum_range_succ (g.base (m+1)), sum_range_succ' (g.V (m+1)), vzero,
    add_zero]
  apply add_lt_add_of_lt_of_le
  · apply lt_add_of_le_of_pos
    · apply sum_le_sum
      intro j _
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg g.rpos.le j)
      unfold A mix
      linarith only [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr (left hm j))]
    · exact mul_pos (g.apos (by omega) le_rfl) (pow_pos g.rpos _)
  · exact sum_le_sum fun j hj => g.vright hd hab hm (Nat.le_of_lt_succ (mem_range.mp hj))

theorem increase (hm : 0 < m) : g.S m < g.S (m+1) := by
  rcases le_total g.delta 0 with hd | hd
  · exact g.leftSum hd hm
  rcases le_total g.b g.a with hab | hab
  · exact g.rightSum hd hab hm
  exact g.mixedSum hd hab hm

lemma spos (hm : 0 < m) : 0 < g.S m :=
  sum_pos (fun j hj => by
    have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
    exact mul_pos (g.apos hm hj') (g.ppos hm hj')) (nonempty_range_iff.mpr (by omega))

end Game

-- The independent variable of fit is the number of A players among
-- the m other individuals. At state i+1, these counts are i and i+1.
def fit (u v w : ℝ) (m k : ℕ) :=
  1 - w + w * ((u * k + v * ((m:ℝ) - k)) / m)

def rho (a b c d w : ℝ) (N : ℕ) : ℝ :=
  1 / ∑ j ∈ range N, ∏ i ∈ range j,
    fit c d w (N-1) (i+1) / fit a b w (N-1) i

def eff (w u : ℝ) := 1 - w + w*u

lemma absorb (u v w : ℝ) {m : ℕ} (hm : 0 < m) (k : ℕ) :
    fit u v w m k = mix (eff w u) (eff w v) (x m k) := by
  unfold fit mix eff x
  field_simp
  ring

namespace Game
variable (g : Game) {m j : ℕ}

lemma factor (hm : 0 < m) (hj : j ≤ m) :
    (∏ i ∈ range j, g.B m (i+1) / g.A m i) = g.T m j / g.b := by
  induction j with
  | zero => simp [T, g.hb.ne']
  | succ j ih =>
    have h := g.apos hm hj
    have h' := g.apos hm (show j ≤ m by omega)
    have hb := g.hb
    rw [prod_range_succ, ih (by omega), T, T, psucc, R]
    field_simp

end Game


lemma eff_pos {w u : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1) (hu : 0 < u) :
    0 < eff w u := by
  rcases hw.eq_or_lt with he | he
  · simp [eff, ← he]
  exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hw') (mul_pos he hu)

lemma eff_le {w u v : ℝ} (hw : 0 ≤ w) (huv : u ≤ v) : eff w u ≤ eff w v :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_left huv hw)

lemma rho_eq (a b c d w : ℝ) (g : Game)
    (ha : g.a = eff w a) (hb : g.b = eff w b)
    (hc : g.c = eff w c) (hd : g.d = eff w d)
    {m : ℕ} (hm : 0 < m) :
    rho a b c d w (m+1) = 1 / (g.S m / g.b) := by
  unfold rho Game.S
  rw [Nat.add_sub_cancel, div_eq_mul_inv (∑ j ∈ range (m+1), g.T m j), sum_mul]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [← div_eq_mul_inv, ← g.factor hm (Nat.le_of_lt_succ (mem_range.mp hj))]
  apply prod_congr rfl
  intro i _
  rw [absorb c d w hm, absorb a b w hm, Game.B, Game.A, ha, hb, hc, hd]

theorem decline {a b c d w : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hac : a ≤ c) (hbd : b ≤ d) (hw : 0 ≤ w) (hw' : w ≤ 1)
    {N : ℕ} (hN : 2 ≤ N) :
    rho a b c d w (N+1) < rho a b c d w N := by
  let g : Game := ⟨eff w a, eff w b, eff w c, eff w d, eff_pos hw hw' ha,
    eff_pos hw hw' hb, eff_le hw hac, eff_le hw hbd⟩
  cases N with
  | zero => omega
  | succ m =>
    have hm : 0 < m := by omega
    rw [rho_eq a b c d w g rfl rfl rfl rfl (Nat.succ_pos m),
      rho_eq a b c d w g rfl rfl rfl rfl hm]
    exact one_div_lt_one_div_of_lt (div_pos (g.spos hm) g.hb)
      ((div_lt_div_iff_of_pos_right g.hb).mpr (g.increase hm))

#print axioms Moran.decline

-- Counts u,v are the numbers of A and B individuals, respectively.
def up (u v f g : ℝ) := (u*f / (u*f+v*g)) * (v / (u+v))
def down (u v f g : ℝ) := (v*g / (u*f+v*g)) * (u / (u+v))

def Harmonic (a b c d w : ℝ) (N : ℕ) (h : ℕ → ℝ) : Prop :=
  h 0 = 0 ∧ h N = 1 ∧ ∀ i : ℕ, i+1 < N →
    let u : ℝ := ↑(i+1)
    let v : ℝ := ↑(N-(i+1))
    let f := fit a b w (N-1) i
    let g := fit c d w (N-1) (i+1)
    h (i+1) = up u v f g * h (i+2) + down u v f g * h i +
      (1 - up u v f g - down u v f g) * h (i+1)

lemma increment {u v f g x y z : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hf : 0 < f) (hg : 0 < g)
    (e : y = up u v f g * z + down u v f g * x + (1 - up u v f g - down u v f g)*y) :
    z - y = (y - x) * (g/f) := by
  have hp : 0 < up u v f g := by unfold up; positivity
  have hd : down u v f g = up u v f g * (g/f) := by
    unfold up down
    field_simp
  apply mul_left_cancel₀ hp.ne'
  rw [hd] at e
  linarith only [e]

lemma fit_pos {a b w : ℝ} (ha : 0 < a) (hb : 0 < b) (hw : 0 ≤ w) (hw' : w ≤ 1)
    {m i : ℕ} (hm : 0 < m) (hi : i ≤ m) : 0 < fit a b w m i := by
  rw [absorb _ _ _ hm]
  let g : Game := ⟨eff w a, eff w b, eff w a, eff w b, eff_pos hw hw' ha,
    eff_pos hw hw' hb, le_rfl, le_rfl⟩
  exact g.apos hm hi

theorem formula {a b c d w : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hw : 0 ≤ w) (hw' : w ≤ 1) {N : ℕ} (hN : 2 ≤ N) {h : ℕ → ℝ}
    (hh : Harmonic a b c d w N h) : h 1 = rho a b c d w N := by
  obtain ⟨h0, hend, he⟩ := hh
  let p := fun i => fit c d w (N-1) (i+1) / fit a b w (N-1) i
  have step (j : ℕ) (hj : j < N) :
      h (j+1) - h j = h 1 * ∏ i ∈ range j, p i := by
    induction j with
    | zero => simp [h0]
    | succ j ih =>
      have hu : 0 < (↑(j+1) : ℝ) := by positivity
      have hv : 0 < (↑(N-(j+1)) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hj
      have e := increment hu hv (fit_pos ha hb hw hw' (by omega) (by omega))
        (fit_pos hc hd hw hw' (by omega) (by omega)) (he j hj)
      rw [e, ih (by omega), prod_range_succ, ← mul_assoc]
  have e : 1 = h 1 * ∑ j ∈ range N, ∏ i ∈ range j, p i := by
    rw [mul_sum]
    calc
      1 = h N - h 0 := by rw [hend, h0, sub_zero]
      _ = ∑ j ∈ range N, (h (j+1) - h j) := (sum_range_sub h N).symm
      _ = _ := sum_congr rfl fun j hj => step j (mem_range.mp hj)
  have hn : (∑ j ∈ range N, ∏ i ∈ range j, p i) ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at e
    exact one_ne_zero e
  exact (eq_div_iff hn).mpr e.symm

theorem harmonic_decline {a b c d w : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hac : a ≤ c) (hbd : b ≤ d) (hw : 0 ≤ w) (hw' : w ≤ 1)
    {N : ℕ} (hN : 2 ≤ N) {h k : ℕ → ℝ}
    (hh : Harmonic a b c d w N h) (hk : Harmonic a b c d w (N+1) k) :
    k 1 < h 1 := by
  rw [formula ha hb (ha.trans_le hac) (hb.trans_le hbd) hw hw' hN hh,
    formula ha hb (ha.trans_le hac) (hb.trans_le hbd) hw hw' (by omega) hk]
  exact decline ha hb hac hbd hw hw' hN

#print axioms Moran.harmonic_decline
end Moran
