import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset
namespace Weekend

-- All positions are absolute and zero based. A half has m slots.
abbrev Team (m : ℕ) := Fin (m + 1)

structure Season (m : ℕ) where
  a : Team m → Team m → ℕ
  z : Team m → Team m → ℕ
  s : Team m → Team m → ℝ
  symA : ∀ i j, a i j = a j i
  symZ : ∀ i j, z i j = z j i
  opp : ∀ i j, s i j = -s j i
  self : ∀ i, s i i = 0
  sign : ∀ i j, i ≠ j → s i j = 1 ∨ s i j = -1
  first : ∀ i j, i ≠ j → a i j < m
  last : ∀ i j, i ≠ j → z i j < 2*m
  second : ∀ i j, i ≠ j → m ≤ z i j
  compact : ∀ i t, t < 2*m → ∃! j, i ≠ j ∧ (a i j = t ∨ z i j = t)
  noRepeat : ∀ i j, i ≠ j → a i j + 1 < z i j

namespace Season
variable {m : ℕ} (S : Season m)

def day (i : Team m) (t : ℕ) : ℝ :=
  ∑ j, ((if S.a i j = t then S.s i j else 0) -
         (if S.z i j = t then S.s i j else 0))

def Balanced : Prop := ∀ i w, w < m → S.day i (2*w) + S.day i (2*w+1) = 0

def cost (i j : Team m) : ℝ :=
  if i = j then 0 else |(S.a i j : ℝ) + m - S.z i j|

noncomputable def norm : ℝ := (∑ i, ∑ j, S.cost i j) / 2

lemma day_sign (i : Team m) (t : ℕ) (ht : t < 2*m) :
    S.day i t = 1 ∨ S.day i t = -1 := by
  obtain ⟨j, ⟨ne, h⟩, unique⟩ := S.compact i t ht
  unfold day
  rw [sum_eq_single j]
  · have ha := S.first i j ne
    have hz := S.second i j ne
    rcases h with h | h
    · rw [if_pos h, if_neg (show S.z i j ≠ t by omega), sub_zero]
      exact S.sign i j ne
    · rw [if_neg (show S.a i j ≠ t by omega), if_pos h, zero_sub]
      rcases S.sign i j ne with e | e <;> simp [e]
  · intro l _ hl
    by_cases il : i = l
    · subst l
      simp [S.self]
    have x : S.a i l ≠ t := fun e => hl (unique l ⟨il, Or.inl e⟩)
    have y : S.z i l ≠ t := fun e => hl (unique l ⟨il, Or.inr e⟩)
    simp [x,y]
  · simp

lemma reindex (i : Team m) (f : ℕ → ℝ) :
    ∑ t ∈ range (2*m), f t * S.day i t =
      ∑ j, (f (S.a i j) - f (S.z i j)) * S.s i j := by
  simp only [day, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  by_cases ne : i = j
  · subst j
    simp [S.self]
  have ha : S.a i j < 2*m := by have := S.first i j ne; omega
  have hz := S.last i j ne
  simp only [mul_sub, mul_ite, mul_zero, sum_sub_distrib, sum_ite_eq, mem_range,
    if_pos ha, if_pos hz, sub_mul]

lemma paired (f : ℕ → ℝ) (k : ℕ)
    (h : ∀ w, w < k → f (2*w) + f (2*w+1) = 0) :
    ∑ t ∈ range (2*k), f t = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, add_assoc, h k (by omega),
      add_zero, ih (fun w hw => h w (by omega))]

def p (t : ℕ) : ℝ := if t % 2 = 0 then 1 else 0
def weight (t : ℕ) : ℝ := t + p t

lemma moment (bal : S.Balanced) (i : Team m) :
    ∑ j, (weight (S.a i j) - weight (S.z i j)) * S.s i j = 0 := by
  rw [← S.reindex]
  apply paired
  intro w hw
  have e : weight (2*w) = weight (2*w+1) := by
    simp [weight, p]
  rw [e, ← mul_add, bal i w hw, mul_zero]

def B (i : Team m) := S.day i (m-1)

lemma surplus (bal : S.Balanced) (odd : ∃ k, m = 2*k+1) (i : Team m) :
    ∑ j, S.s i j = S.B i := by
  have e : ∑ t ∈ range (2*m), (if t < m then (1:ℝ) else 0) * S.day i t =
      ∑ j, S.s i j := by
    rw [S.reindex i (fun t => if t < m then 1 else 0)]
    apply sum_congr rfl
    intro j _
    by_cases ne : i = j
    · subst j
      simp [S.self]
    simp [S.first i j ne, not_lt.mpr (S.second i j ne)]
  rw [← e, two_mul, sum_range_add]
  have e1 : (∑ t ∈ range m, (if t < m then (1:ℝ) else 0) * S.day i t) =
      ∑ t ∈ range m, S.day i t := by
    apply sum_congr rfl
    intro t ht
    simp [mem_range.mp ht]
  rw [e1]
  simp only [fun t => (show ¬ m+t < m by omega), if_false, zero_mul, sum_const_zero, add_zero]
  obtain ⟨k,hk⟩ := odd
  have u := paired (S.day i) k (fun w hw => bal i w (by omega))
  unfold B
  conv_lhs => arg 1; rw [hk]
  rw [sum_range_succ, u, zero_add, show m-1 = 2*k by omega]

def Z (i j : Team m) : ℝ :=
  (weight (S.a i j) - weight (S.z i j) + m) * S.s i j

lemma row (bal : S.Balanced) (odd : ∃ k, m = 2*k+1) (i : Team m) :
    ∑ j, S.B i * S.Z i j = (m:ℝ) := by
  rw [← mul_sum]
  simp only [Z, add_mul, sum_add_distrib, S.moment bal i, ← mul_sum, S.surplus bal odd]
  have hm : m-1 < 2*m := by obtain ⟨k,hk⟩ := odd; omega
  unfold B
  rcases S.day_sign i (m-1) hm with e|e <;> simp [e]

lemma zbound (i j : Team m) : |S.Z i j| ≤ S.cost i j + 1 := by
  by_cases ne : i = j
  · subst j
    simp [Z, S.self, cost]
  have ep (t : ℕ) : 0 ≤ p t ∧ p t ≤ 1 := by unfold p; split <;> simp
  have ea := ep (S.a i j)
  have ez := ep (S.z i j)
  have es : |S.s i j| = 1 := by rcases S.sign i j ne with e|e <;> simp [e]
  unfold Z cost weight
  rw [abs_mul, es, mul_one, if_neg ne]
  have e := le_abs_self ((S.a i j : ℝ) + m - S.z i j)
  have f := neg_le_abs ((S.a i j : ℝ) + m - S.z i j)
  apply abs_le.mpr
  constructor <;> linarith

lemma pair (hm : 0 < m) (i j : Team m) :
    S.B i * S.Z i j + S.B j * S.Z j i ≤ 2*S.cost i j + 1 - S.B i * S.B j := by
  have anti : S.Z j i = -S.Z i j := by
    unfold Z
    rw [S.symA j i, S.symZ j i, S.opp j i, mul_neg]
  have hn : 0 ≤ S.cost i j := by unfold cost; split <;> simp [abs_nonneg]
  have hb := abs_le.mp (S.zbound i j)
  rw [anti]
  unfold B
  have h : m-1 < 2*m := by omega
  rcases S.day_sign i (m-1) h with x|x <;>
    rcases S.day_sign j (m-1) h with y|y <;> rw [x,y] <;> linarith

theorem lower (bal : S.Balanced) (odd : ∃ k, m = 2*k+1) :
    ((m:ℝ)+1) * ((m:ℝ)-1) ≤ 4 * S.norm := by
  have hm : 0 < m := by obtain ⟨k,hk⟩ := odd; omega
  have h := sum_le_sum (s := univ) (fun i _ =>
    sum_le_sum (s := univ) (fun j _ => S.pair hm i j))
  simp only [sum_add_distrib, sum_sub_distrib] at h
  rw [sum_comm (f := fun i j => S.B j * S.Z j i)] at h
  simp only [S.row bal odd, ← mul_sum, ← sum_mul, sum_const, card_univ,
    Team, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at h
  unfold norm
  nlinarith [sq_nonneg (∑ i, S.B i)]

end Season

-- n = 2*k + 2, k ≥ 3. The threshold may be arbitrarily large.
theorem obstruction (c r : ℝ) (hr : r < 2) (K : ℕ) :
    ∃ k : ℕ, K ≤ k ∧ ∀ S : Season (2*k+1), S.Balanced →
      c * ((2:ℝ)*k+2) ^ r ≤ S.norm := by
  obtain ⟨l,hl⟩ := exists_nat_gt ((max (8*c) 0) ^ ((2-r)⁻¹))
  let k := K + l + 1
  refine ⟨k, by unfold k; omega, ?_⟩
  intro S bal
  let x : ℝ := 2*k+2
  have hk : 1 ≤ (k:ℝ) := by unfold k; push_cast; linarith [(Nat.cast_nonneg K : (0:ℝ) ≤ K),
    (Nat.cast_nonneg l : (0:ℝ) ≤ l)]
  have hx : 4 ≤ x := by unfold x; linarith
  have hp : 0 < x := by linarith
  have hlx : (l:ℝ) ≤ x := by unfold x k; push_cast; linarith [(Nat.cast_nonneg K : (0:ℝ) ≤ K),
    (Nat.cast_nonneg l : (0:ℝ) ≤ l)]
  have h0 : 0 ≤ max (8*c) 0 := le_max_right _ _
  have h1 := Real.rpow_le_rpow (Real.rpow_nonneg h0 _) (hl.le.trans hlx) (sub_nonneg.mpr hr.le)
  rw [← Real.rpow_mul h0, inv_mul_cancel₀ (sub_pos.mpr hr).ne', Real.rpow_one] at h1
  have h2 := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans h1) (Real.rpow_nonneg hp.le r)
  rw [← Real.rpow_add hp, sub_add_cancel, Real.rpow_two] at h2
  have h3 := S.lower bal ⟨k,rfl⟩
  push_cast at h3
  change c * x ^ r ≤ S.norm
  have h4 : x * (x-2) ≤ 4*S.norm := by unfold x; linarith
  nlinarith

theorem problem3 : ¬ ∃ c r : ℝ, r < 2 ∧ ∀ k : ℕ, 3 ≤ k →
    ∃ S : Season (2*k+1), S.Balanced ∧ S.norm < c * ((2:ℝ)*k+2) ^ r := by
  rintro ⟨c,r,hr,h⟩
  obtain ⟨k,hk,bound⟩ := obstruction c r hr 3
  obtain ⟨S,bal,small⟩ := h k hk
  exact (bound S bal).not_gt small

#print axioms Season.lower
#print axioms problem3
end Weekend

-- Arithmetic used in the paper-only reserve matching argument.
-- The combinatorial bounds being compared are justified in Section 4.
theorem reserveSlack :
    2 * (8 * 39) + (6 + 39 + 2 * 512) < 7 * 512 ∧
    2 * (6 + 39 + 2 * 512 + 56 + 56 + 8 + 512) < 7 * 512 - 39 := by
  decide +kernel
#print axioms reserveSlack
