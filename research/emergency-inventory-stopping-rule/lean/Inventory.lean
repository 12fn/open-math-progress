import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.List.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Zero lead times, Poormoaied and Demirci §3. Costs and rates multiplied by 10.
    A state is (on?, stock). A measure is a list of states with integer masses. -/
namespace Inventory
abbrev X := Bool × ℕ
abbrev Mass := List (X × ℕ)
structure Policy where
  s : ℕ
  S : ℕ
  t : ℕ
  T : ℕ

def legal (p : Policy) : Prop := p.s < p.S ∧ p.s ≤ p.t ∧ p.t ≤ p.T
def valid (p : Policy) (x : X) : Prop :=
  x.2 ≤ max p.S p.T ∧ (x.1 = true → p.s < x.2)
instance (p : Policy) (x : X) : Decidable (valid p x) := by unfold valid; infer_instance

-- jump uses the threshold. switchTo and charge also accept an arbitrary target.
def jump (p : Policy) (i : ℕ) := if i ≤ p.t then p.T else i
def demand (p : Policy) (x : X) : X :=
  (x.1, if x.1 && x.2 == p.s+1 then p.S else x.2-1)
def switchTo (p : Policy) (x : X) (y : ℕ) : X :=
  if x.1 then (false,y) else (true, if x.2 ≤ p.s then p.S else x.2)
def charge (p : Policy) (x : X) (y : ℕ) : ℕ :=
  10*x.2 + if x.1 then
    (if x.2 = p.s+1 then 10*(4+(p.S-p.s)) else 0) +
    (if x.2 < y then 29+8*(y-x.2) else 0)
  else
    (if x.2 = 0 then 500 else 0) + (if x.2 ≤ p.s then 4+(p.S-x.2) else 0)
def rate (p : Policy) (x : X) := charge p x (jump p x.2)
def nextV (p : Policy) (v : X → ℕ) (x : X) :=
  10*v (demand p x) + v (switchTo p x (jump p x.2))

def dot (f : X → ℕ) : Mass → ℕ
  | [] => 0
  | (x,a)::l => a*f x + dot f l
def total := dot (fun _ => 1)
def stationary (p : Policy) (w : Mass) : Prop :=
  0 < total w ∧ (∀ z ∈ w, valid p z.1) ∧
  ∀ v, dot (nextV p v) w = 11 * dot v w

def ratio (a b : ℕ) : ℚ := (a : ℚ) / (b : ℚ)
def cost (p : Policy) (w : Mass) := ratio (dot (rate p) w) (10*total w)
def Feasible (S : ℕ) (c : ℚ) : Prop :=
  ∃ p w, legal p ∧ p.S = S ∧ stationary p w ∧ cost p w = c
def Best (S : ℕ) (c : ℚ) : Prop := Feasible S c ∧ ∀ u, Feasible S u → c ≤ u

theorem ratio_le {a b c d : ℕ} (hb : 0 < b) (hd : 0 < d) :
    ratio a b ≤ ratio c d ↔ a*d ≤ c*b := by
  unfold ratio
  rw [div_le_div_iff₀ (by exact_mod_cast hb) (by exact_mod_cast hd)]
  exact_mod_cast Iff.rfl

theorem ratio_lt {a b c d : ℕ} (hb : 0 < b) (hd : 0 < d) (h : a*d < c*b) :
    ratio a b < ratio c d := by
  rw [lt_iff_not_ge, ratio_le hd hb]
  omega

theorem dot_add (f g : X → ℕ) (w : Mass) :
    dot (fun x => f x + g x) w = dot f w + dot g w := by
  induction w with
  | nil => rfl
  | cons z w ih => simp only [dot, mul_add, ih]; omega

theorem dot_scale (a : ℕ) (f : X → ℕ) (w : Mass) :
    dot (fun x => a*f x) w = a * dot f w := by
  induction w with
  | nil => simp [dot]
  | cons z w ih => simp only [dot, ih]; ring

theorem dot_le {f g : X → ℕ} {w : Mass} (h : ∀ z ∈ w, f z.1 ≤ g z.1) :
    dot f w ≤ dot g w := by
  induction w with
  | nil => exact le_rfl
  | cons z w ih =>
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (h z (by simp)))
      (ih fun y hy => h y (by simp [hy]))

theorem average {p : Policy} {w : Mass} (hw : stationary p w)
    (v : X → ℕ) {g d : ℕ} (hd : 0 < d)
    (h : ∀ x, valid p x → 10*g + 11*v x ≤ d*rate p x + nextV p v x) :
    ratio g d ≤ cost p w := by
  have hsum := dot_le (w:=w) (f:=fun x => 10*g + 11*v x)
    (g:=fun x => d*rate p x + nextV p v x) fun z hz => h _ (hw.2.1 z hz)
  rw [dot_add, dot_add, dot_scale 11, dot_scale d, hw.2.2 v] at hsum
  have hc : dot (fun _ => 10*g) w = 10*g*total w := by
    simpa [total] using dot_scale (10*g) (fun _ => 1) w
  rw [hc] at hsum
  rw [cost, ratio_le hd (Nat.mul_pos (by decide) hw.1)]
  calc
    _ = 10*g*total w := by ring
    _ ≤ d*dot (rate p) w := Nat.le_of_add_le_add_right hsum
    _ = _ := Nat.mul_comm _ _

-- Only (s,S) matter here. Use a canonical policy to test all actions.
structure Bias where
  s : ℕ
  S : ℕ
  g : ℕ
  d : ℕ
  off : List ℕ
  on : List ℕ

def base (b : Bias) : Policy := ⟨b.s,b.S,0,0⟩
def val (b : Bias) (x : X) :=
  (if x.1 then b.on else b.off)[min x.2 23]?.getD 0
def row (b : Bias) (x : X) (y : ℕ) : Prop :=
  10*b.g + 11*val b x ≤ b.d*charge (base b) x y +
    (10*val b (demand (base b) x) + val b (switchTo (base b) x y))
instance (b : Bias) (x : X) (y : ℕ) : Decidable (row b x y) := by
  unfold row; infer_instance

def testRows (b : Bias) : Bool :=
  (List.range 25).all fun i =>
    decide (row b (false,i) i) &&
      (decide (i ≤ b.s) || ((List.range 25).all fun y =>
        decide (y < i) || decide (row b (true,i) y)))

theorem small {b : Bias} (h : testRows b) (i y : ℕ) (hi : i ≤ 24)
    (hy : i ≤ y) (hy' : y ≤ 24) :
    row b (false,i) i ∧ (b.s < i → row b (true,i) y) := by
  simp only [testRows, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1,h2⟩ := h i (by omega)
  exact ⟨h1,fun hs => ((h2.resolve_left (by omega)) y (by omega)).resolve_left (by omega)⟩

theorem off_bound {b : Bias} (h : testRows b) (hs : b.s < 23) (i y : ℕ) :
    row b (false,i) y := by
  by_cases hi : i ≤ 24
  · exact (small h i i hi le_rfl hi).1
  have hh := (small h 24 24 le_rfl le_rfl le_rfl).1
  have h1 : min i 23 = 23 := by omega
  have h2 : min (i-1) 23 = 23 := by omega
  simp [row,charge,demand,switchTo,base,val,h1,h2,show ¬ i ≤ b.s by omega,
    show ¬ 24 ≤ b.s by omega,show i ≠ 0 by omega] at hh ⊢
  exact hh.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _)

theorem on_bound {b : Bias} (h : testRows b) (hs : b.s < 23) (i y : ℕ)
    (hi : b.s < i) (hy : i ≤ y) : row b (true,i) y := by
  by_cases hi' : i ≤ 23
  · by_cases hy' : y ≤ 24
    · exact (small h i y (by omega) hy hy').2 hi
    have hh := (small h i 23 (by omega) hi' (by decide)).2 hi
    have h1 : min y 23 = 23 := by omega
    simp only [row,charge,switchTo,base,val,if_true, h1, min_self] at hh ⊢
    apply hh.trans
    apply Nat.add_le_add_right
    apply Nat.mul_le_mul_left
    apply Nat.add_le_add_left; apply Nat.add_le_add_left
    by_cases h23 : i < 23 <;> simp [h23, show i < y by omega]
    omega
  have hh := (small h 24 24 le_rfl le_rfl le_rfl).2 (by omega)
  have h1 : min i 23 = 23 := by omega
  have h2 : min (i-1) 23 = 23 := by omega
  have h3 : min y 23 = 23 := by omega
  simp [row,charge,demand,switchTo,base,val,h1,h2,h3,show i ≠ b.s+1 by omega,
    show b.s ≠ 23 by omega, show 24 ≠ b.s+1 by omega] at hh ⊢
  exact hh.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _)

theorem lower {b : Bias} (h : testRows b) (hs : b.s < 23) (hd : 0 < b.d)
    {p : Policy} {w : Mass} (hp : legal p) (hw : stationary p w)
    (h₁ : p.s = b.s) (h₂ : p.S = b.S) :
    ratio b.g b.d ≤ cost p w := by
  apply average hw (val b) hd
  rintro ⟨m,i⟩ hv
  have he : i ≤ jump p i := by
    unfold jump; split <;> have := hp.2.2 <;> omega
  have hr : row b (m,i) (jump p i) := by
    cases m
    · exact off_bound h hs _ _
    · exact on_bound h hs _ _ (h₁ ▸ hv.2 rfl) he
  simp only [row,rate,nextV,charge,demand,switchTo,base,h₁,h₂] at hr ⊢
  exact hr
