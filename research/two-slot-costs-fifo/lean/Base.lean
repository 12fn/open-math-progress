import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

set_option linter.unusedSimpArgs false
abbrev Cache (α : Type) := α × α
def put {α : Type} (p : Cache α) (x : α) (b : Bool) : Cache α :=
  if b then (p.1,x) else (x,p.2)
def miss {α : Type} [DecidableEq α] (p : Cache α) (x : α) : Bool :=
  decide (x ≠ p.1 ∧ x ≠ p.2)
def act {α : Type} [DecidableEq α] (p : Cache α) (x : α) (b : Bool) :=
  if miss p x then put p x b else p
abbrev Move := Option Bool
def bill {α : Type} [DecidableEq α] (p : Cache α) (x : α) (b : Bool) : Move :=
  if miss p x then some b else none
noncomputable def price (w : ℝ) : Move → ℝ
  | none => 0
  | some false => 1
  | some true => w

-- Arbitrary deterministic memory, updated even on hits.
abbrev Rule (σ : Type) := σ → Cache ℕ → ℕ → Bool × σ
noncomputable def cost {σ : Type} (w : ℝ) (A : Rule σ) (s : σ) (p : Cache ℕ) :
    List ℕ → ℝ
  | [] => 0
  | x::xs => price w (bill p x (A s p x).1) +
      cost w A (A s p x).2 (act p x (A s p x).1) xs

inductive Run (w : ℝ) : Cache ℕ → List ℕ → ℝ → Prop
  | nil (p) : Run w p [] 0
  | step {p x xs c} (b : Bool) (tail : Run w (act p x b) xs c) :
      Run w p (x::xs) (price w (bill p x b) + c)

def Comp {σ : Type} (w r : ℝ) (A : Rule σ) (s : σ) (p : Cache ℕ) :=
  0 ≤ r ∧ ∃ K : ℝ, ∀ (q : Cache ℕ) (xs : List ℕ) (c : ℝ), q.1 ≠ q.2 →
    Run w q xs c → cost w A s p xs ≤ r*c + K

def cycleRule (word : ℕ → Bool) (period : ℕ) : Rule ℕ :=
  fun i p x => (word i, if miss p x then (i+1)%period else i)
def alt (i : ℕ) : Bool := i == 1
def five (i : ℕ) : Bool := i == 2 || i == 4
def fifo := cycleRule alt 2
def policy := cycleRule five 5

abbrev Pot := ℕ × ℕ
structure Col where
  c : ℕ
  e : ℕ
  u : ℕ
  v : ℕ
def charge (i j : ℕ) : Move → ℕ
  | none => 0
  | some false => i
  | some true => j
def Col.on (t : Col) := charge t.c t.e
def Col.off (t : Col) := charge t.u t.v
structure Test where
  l : Col
  h : Col

def low : Test := ⟨⟨12,12,24,24⟩,⟨12,20,24,40⟩⟩
def mid : Test := ⟨low.h,⟨12,36,36,108⟩⟩
def ray : Test := ⟨mid.h,⟨0,12,9,0⟩⟩
def tang : Test := ⟨low.h,⟨0,12,9,39⟩⟩
def improve : Test := ⟨mid.h,⟨0,12,8,60⟩⟩

def bounds (lower : Bool) (t : Test) (a b : Move) (p q : Pot) : Bool :=
  if !lower then decide (t.l.on a + p.1 ≤ t.l.off b + q.1 ∧ t.h.on a + p.2 ≤ t.h.off b + q.2) else
  decide (t.l.on a + p.1 ≥ t.l.off b + q.1 ∧ t.h.on a + p.2 ≥ t.h.off b + q.2)

noncomputable def mix (x y : ℝ) (p : Pot) : ℝ := (x*p.1 + y*p.2)/12
def Sound (t : Test) (w r : ℝ) (P : Pot → ℝ) (lower : Bool) (ban : Bool) :=
  (∀ p, 0 ≤ P p) ∧ ∀ a b p q, (ban = true → b ≠ some true) →
    bounds lower t a b p q = true →
    (if lower then r * price w b - price w a else price w a - r * price w b)
    ≤ P (if lower then p else q) - P (if lower then q else p)

theorem sound_mix {t : Test} {w r x y : ℝ} {lower ban : Bool}
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (online : ∀ a, price w a = mix x y (t.l.on a,t.h.on a))
    (offline : ∀ b, (ban = true → b ≠ some true) →
        if lower then r * price w b ≤ mix x y (t.l.off b,t.h.off b)
        else mix x y (t.l.off b,t.h.off b) ≤ r * price w b) :
    Sound t w r (mix x y) lower ban := by
  constructor
  · intro p
    unfold mix
    exact div_nonneg (add_nonneg (mul_nonneg hx (Nat.cast_nonneg _))
      (mul_nonneg hy (Nat.cast_nonneg _))) (by norm_num)
  intro a b p q hb h
  cases lower
  · simp only [bounds, Bool.not_true, Bool.not_false, if_true, Bool.false_eq_true, if_false] at h
    obtain ⟨hl,hh⟩ := of_decide_eq_true h
    have l : (t.l.off b : ℝ) + q.1 ≥ (t.l.on a : ℝ) + p.1 := by exact_mod_cast hl
    have g : (t.h.off b : ℝ) + q.2 ≥ (t.h.on a : ℝ) + p.2 := by exact_mod_cast hh
    specialize online a
    specialize offline b hb
    simp only [Bool.false_eq_true, if_false, if_true, mix] at *
    linarith [mul_le_mul_of_nonneg_left l hx,mul_le_mul_of_nonneg_left g hy]
  · simp only [bounds, Bool.not_true, Bool.not_false, if_true, Bool.false_eq_true, if_false] at h
    obtain ⟨hl,hh⟩ := of_decide_eq_true h
    have l : (t.l.off b : ℝ) + q.1 ≤ (t.l.on a : ℝ) + p.1 := by exact_mod_cast hl
    have g : (t.h.off b : ℝ) + q.2 ≤ (t.h.on a : ℝ) + p.2 := by exact_mod_cast hh
    specialize online a
    specialize offline b hb
    simp only [Bool.false_eq_true, if_false, if_true, mix] at *
    linarith [mul_le_mul_of_nonneg_left l hx,mul_le_mul_of_nonneg_left g hy]

noncomputable def F (w : ℝ) := 3*(1+w)/4
noncomputable def G (w : ℝ) := 1+2*w/3

macro "rates" : tactic => `(tactic|
  (intro z
   cases z with
   | none => norm_num [mix,low,mid,ray,tang,improve,Col.off,Col.on,charge,price,F,G]
   | some b =>
     cases b <;> norm_num [mix,low,mid,ray,tang,improve,Col.off,Col.on,charge,price,F,G] <;>
       (try intros) <;> linarith))

theorem sound_low {w : ℝ} (h : 1 ≤ w) (k : w ≤ 5/3) (l : Bool) :
    Sound low w 2 (mix ((5-3*w)/2) ((3*w-3)/2)) l false := by
  apply sound_mix (by linarith) (by linarith)
  · rates
  · cases l <;> rates

theorem sound_mid {w : ℝ} (h : 5/3 ≤ w) (k : w ≤ 3) :
    Sound mid w (F w) (mix ((9-3*w)/4) ((3*w-5)/4)) true false := by
  apply sound_mix (by linarith) (by linarith)
  · rates
  · have u := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr k)
    rates

theorem sound_ray {w : ℝ} (h : 3 ≤ w) :
    Sound ray w (F w) (mix 1 (w-3)) true true := by
  apply sound_mix (by norm_num) (by linarith)
  · rates
  · rates

theorem sound_tang {w : ℝ} (h : 5/3 ≤ w) :
    Sound tang w (F w) (mix 1 (w-5/3)) false false := by
  apply sound_mix (by norm_num) (by linarith)
  · rates
  · have u := sq_nonneg (w-5/3)
    rates

theorem sound_improve {w : ℝ} (h : 3 ≤ w) :
    Sound improve w (G w) (mix 1 (w-3)) false false := by
  apply sound_mix (by norm_num) (by linarith)
  · rates
  · have u := sq_nonneg (w-3)
    rates

theorem sound_pinned {w : ℝ} (h : 3 ≤ w) :
    Sound improve w (G w) (mix 1 (w-3)) true true := by
  apply sound_mix (by norm_num) (by linarith)
  · rates
  · rates
