import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Instances.Real.Lemmas
open Filter Topology
noncomputable section
namespace Sampling
inductive C where | start | lo | hi | bad | good
  deriving DecidableEq
open C

def p : C → ℝ
  | start => 1/2
  | lo => 1/4
  | hi => 1/3
  | bad => 1/100
  | good => 99/100

lemma prob (c : C) : 0 ≤ p c ∧ p c ≤ 1 := by cases c <;> norm_num [p]

def base (f : C → ℝ) : C → ℝ
  | start => (f lo + f hi)/2
  | lo | bad => f bad
  | hi | good => f good

def row (c : C) (f : C → ℝ) : ℝ :=
  (495 * base f c + f start + f lo + f hi + f bad + f good)/500

def law : ℕ → C → (C → ℝ) → ℝ
  | 0, c, f => f c
  | k+1, c, f => law k c (fun i => row i f)

lemma row_mono (c : C) {f g : C → ℝ} (h : ∀ i, f i ≤ g i) :
    row c f ≤ row c g := by
  have hb : base f c ≤ base g c := by
    cases c <;> simp only [base] <;> linarith [h lo,h hi,h bad,h good]
  unfold row
  linarith [h start,h lo,h hi,h bad,h good]

lemma law_mono (k : ℕ) (c : C) {f g : C → ℝ} (h : ∀ i, f i ≤ g i) :
    law k c f ≤ law k c g := by
  induction k generalizing f g with
  | zero => exact h c
  | succ k ih => exact ih (fun i => row_mono i h)

lemma law_lin (k : ℕ) (c : C) (a b : ℝ) (f : C → ℝ) :
    law k c (fun i => a*f i+b) = a*law k c f+b := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    simp only [law]
    have e : (fun i => row i (fun j => a*f j+b)) = fun i => a*row i f+b := by
      funext i
      cases i <;> simp [row,base] <;> ring
    rw [e, ih]

@[simp] lemma law_const (k : ℕ) (c : C) (a : ℝ) :
    law k c (fun _ => a) = a := by
  simpa using law_lin k c 0 a p

-- The age is t+1. Use min e 3 so even extraneous inputs e > 3 saturate.
abbrev Val := ℕ → ℕ → ℕ → C → Bool → ℝ
def age (t : ℕ) : ℝ := (t:ℝ)+1
lemma pos (t : ℕ) : 1 ≤ age t := by simp [age]
lemma inc (t : ℕ) : age (t+1) = age t + 1 := by simp [age]

def next (v : Val) (e t k : ℕ) (c : C) (h : Bool) : ℝ :=
  let b := min (e + h.toNat) 3
  (99*v b t k c h + v b t k c (!h))/200

def wait (v : Val) (e t k : ℕ) (c : C) (h : Bool) :=
  next v (min e 3) (t+1) (k+1) c h
def skip (v : Val) (e t : ℕ) (c : C) (h : Bool) :=
  next v (min e 3 - 1) (t+1) 1 c h
def send (v : Val) (e t : ℕ) (c : C) (h : Bool) :=
  p c * (2*age t + next v (min e 3 - 2) 0 1 c h) +
    (1-p c)*next v (min e 3 - 2) (t+1) 1 c h
def post (v : Val) (e t : ℕ) (h : Bool) (c : C) :=
  max (skip v e t c h) (send v e t c h)
def probe (v : Val) (e t k : ℕ) (c : C) (h : Bool) :=
  law k c (post v e t h)
def step (v : Val) : Val := fun e t k c h =>
  if 2 ≤ e then max (wait v e t k c h) (probe v e t k c h)
  else wait v e t k c h

lemma next_mono {v w : Val} (hv : v ≤ w) (e t k : ℕ) (c : C) (h : Bool) :
    next v e t k c h ≤ next w e t k c h := by
  unfold next
  dsimp only
  exact div_le_div_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_left (hv _ _ _ _ _) (by norm_num)) (hv _ _ _ _ _)) (by norm_num)

lemma step_mono : Monotone step := by
  intro v w hv e t k c h
  unfold step
  split
  · apply max_le_max (next_mono hv _ _ _ _ _)
    apply law_mono
    intro i
    apply max_le_max (next_mono hv _ _ _ _ _)
    exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (next_mono hv _ _ _ _ _)) (prob i).1)
      (mul_le_mul_of_nonneg_left (next_mono hv _ _ _ _ _) (sub_nonneg.mpr (prob i).2))
  · exact next_mono hv _ _ _ _ _

def L (t : ℕ) := (age t+3)/10
def U (t : ℕ) := 3*(age t+2)
def cap (e t : ℕ) (h : Bool) (c : C) : ℝ :=
  if h then U t else if e < 2 ∨ c = bad then L t else L t + 2*age t
def bound : Val := fun e t k c h => law k c (cap e t h)

lemma cap_le (e t : ℕ) (h : Bool) (i : C) : cap e t h i ≤ U t := by
  unfold cap L U
  split_ifs <;> linarith [pos t]

lemma all_next (e t k : ℕ) (c : C) (h : Bool) :
    next bound e t k c h ≤ U t / 2 := by
  have h1 (b : ℕ) (z : Bool) : bound b t k c z ≤ U t := by
    unfold bound
    exact (law_mono k c (fun i => cap_le b t z i)).trans_eq (law_const k c _)
  unfold next
  dsimp only
  generalize min (e+h.toNat) 3 = b
  linarith [h1 b h,h1 b (!h)]

-- Dry state, next channel generated from i. Amortize the chance of leaving bad.
def dry (e t : ℕ) (i : C) :=
  (99*row i (cap (min e 3) t false) + U t)/200

lemma dry_eq (e t k : ℕ) (c : C) :
    next bound e t (k+1) c false = law k c (dry e t) := by
  unfold next bound dry
  simp only [Bool.toNat_false, Nat.add_zero, Bool.not_false, law]
  have hc : cap (min e 3) t true = fun _ => U t := by ext; simp [cap]
  rw [hc, ← show law (k+1) c (fun _ => U t) =
    law k c (fun i => row i (fun _ => U t)) from rfl, law_const]
  have h := law_lin k c (99/200) (U t/200) (fun i => row i (cap (min e 3) t false))
  simp_rw [show ∀ x : ℝ, (99*x + U t)/200 = 99/200*x + U t/200 by intro x; ring]
  exact h.symm

def small (t : ℕ) := (99*L t + U t)/200
def poor (t : ℕ) := (99*(L t + 2*age t/125) + U t)/200
def rich (t : ℕ) := (99*(L t + 2*age t) + U t)/200

lemma dry_small (e t : ℕ) (he : e < 2) (i : C) : dry e t i = small t := by
  have h : cap (min e 3) t false = fun _ => L t := by
    have : min e 3 < 2 := by omega
    funext j
    simp [cap, this]
  unfold dry
  rw [h]
  cases i <;> simp [row,base,small] <;> ring

lemma dry_poor (e t : ℕ) (i : C) (hi : i = bad ∨ i = lo) :
    dry e t i ≤ poor t := by
  by_cases he : e < 2
  · rw [dry_small _ _ he]
    unfold small poor
    linarith [pos t]
  have hh : ¬min e 3 < 2 := by omega
  rcases hi with rfl|rfl <;> simp +decide [dry,poor,row,base,cap,hh] <;> linarith

lemma dry_rich (e t : ℕ) (i : C) : dry e t i ≤ rich t := by
  have h (j : C) : cap (min e 3) t false j ≤ L t + 2*age t := by
    simp only [cap, Bool.false_eq_true, if_false]
    split <;> linarith [pos t]
  have hh := row_mono i h
  have eq : row i (fun _ => L t + 2*age t) = L t + 2*age t := law_const 1 i _
  unfold dry rich
  linarith

lemma dry_cap (e b t : ℕ) (hb : b ≤ e) (i : C) : dry b (t+1) i ≤ cap e t false i := by
  simp only [cap, Bool.false_eq_true, if_false]
  split
  · next h =>
      rcases h with he|rfl
      · rw [dry_small _ _ (by omega)]
        unfold small L U
        linarith [pos t, inc t]
      · apply (dry_poor b _ bad (.inl rfl)).trans
        unfold poor L U
        linarith [pos t, inc t]
  · apply (dry_rich b _ i).trans
    unfold rich L U
    linarith [pos t, inc t]

lemma mix_le (c : C) {a b d : ℝ} (ha : a ≤ d) (hb : b ≤ d) :
    p c * a + (1-p c)*b ≤ d := by
  linarith [mul_le_mul_of_nonneg_left ha (prob c).1,
    mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr (prob c).2)]

lemma post_cap (e t : ℕ) (he : 2 ≤ e) (h : Bool) (i : C) :
    post bound e t h i ≤ cap e t h i := by
  apply max_le
  · cases h
    · unfold skip
      rw [dry_eq]
      exact dry_cap _ _ _ (by omega) i
    · change _ ≤ U t
      apply (all_next _ _ _ _ _).trans
      unfold U
      linarith [pos t, inc t]
  · unfold send
    cases h
    · have hl : min e 3 - 2 < 2 := by omega
      have eq (n : ℕ) : next bound (min e 3 - 2) n 1 i false = small n := by
        rw [dry_eq]
        exact dry_small _ _ hl i
      rw [eq,eq]
      by_cases hi : i = bad
      · subst i
        simp [cap,p,small,L,U,age]
        linarith [(Nat.cast_nonneg (α := ℝ) t)]
      · simp only [cap, Bool.false_eq_true, if_false, not_lt.mpr he, hi, or_self]
        apply mix_le <;> unfold small L U <;>
          linarith [inc t,pos t,show age 0 = 1 by simp [age]]
    · change _ ≤ U t
      apply mix_le
      · apply (add_le_add le_rfl (all_next _ _ _ _ _)).trans
        unfold U
        linarith [pos t,show age 0 = 1 by simp [age]]
      · apply (all_next _ _ _ _ _).trans
        unfold U
        linarith [pos t,inc t]

theorem supersolution : step bound ≤ bound := by
  intro e t k c h
  have hw : wait bound e t k c h ≤ bound e t k c h := by
    unfold wait
    change _ ≤ law k c (cap e t h)
    cases h
    · rw [dry_eq]
      exact law_mono k c (dry_cap _ _ _ (min_le_left e 3))
    · have eq : cap e t true = fun _ => U t := by ext; simp [cap]
      rw [eq,law_const]
      apply (all_next _ _ _ _ _).trans
      unfold U
      linarith [pos t,inc t]
  unfold step
  split
  · next he => exact max_le hw (law_mono k c (post_cap e t he h))
  · exact hw

def finite : ℕ → Val
  | 0 => 0
  | n+1 => step (finite n)
def optimal : Val := fun e t k c h => ⨆ n, finite n e t k c h

lemma finite_mono : Monotone finite := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero =>
    intro e t k c h
    have hw : 0 ≤ wait 0 e t k c h := by simp [wait,next]
    change 0 ≤ step 0 e t k c h
    unfold step
    split
    · exact le_max_of_le_left hw
    · exact hw
  | succ n ih => exact step_mono ih

lemma finite_le (n : ℕ) : finite n ≤ bound := by
  induction n with
  | zero =>
    intro e t k c h
    have h0 (i : C) : 0 ≤ cap e t h i := by
      unfold cap L U
      split_ifs <;> linarith [pos t]
    exact (law_const k c 0).symm.trans_le (law_mono k c h0)
  | succ n ih => exact (step_mono ih).trans supersolution

lemma bdd (e t k : ℕ) (c : C) (h : Bool) :
    BddAbove (Set.range fun n => finite n e t k c h) := by
  use bound e t k c h
  rintro _ ⟨n,rfl⟩
  exact finite_le n e t k c h

theorem sandwich : 0 ≤ optimal ∧ optimal ≤ bound := by
  constructor
  · intro e t k c h
    exact le_ciSup (bdd e t k c h) 0
  · intro e t k c h
    exact ciSup_le (fun n => finite_le n e t k c h)

lemma conv (e t k : ℕ) (c : C) (h : Bool) :
    Tendsto (fun n => finite n e t k c h) atTop (𝓝 (optimal e t k c h)) :=
  tendsto_atTop_ciSup (fun _ _ hn => finite_mono hn e t k c h) (bdd e t k c h)

lemma conv_next (e t k : ℕ) (c : C) (h : Bool) :
    Tendsto (fun n => next (finite n) e t k c h) atTop (𝓝 (next optimal e t k c h)) := by
  unfold next
  dsimp only
  exact ((tendsto_const_nhds.mul (conv _ _ _ _ _)).add (conv _ _ _ _ _)).div_const _

lemma conv_law (k : ℕ) (c : C) (f : ℕ → C → ℝ) (g : C → ℝ)
    (h : ∀ i, Tendsto (fun n => f n i) atTop (𝓝 (g i))) :
    Tendsto (fun n => law k c (f n)) atTop (𝓝 (law k c g)) := by
  induction k generalizing f g with
  | zero => exact h c
  | succ k ih =>
    apply ih (fun n i => row i (f n)) (fun i => row i g)
    intro i
    have hb : Tendsto (fun n => base (f n) i) atTop (𝓝 (base g i)) := by
      cases i
      · exact ((h lo).add (h hi)).div_const _
      · exact h bad
      · exact h good
      · exact h bad
      · exact h good
    unfold row
    exact ((((((tendsto_const_nhds.mul hb).add (h start)).add (h lo)).add
      (h hi)).add (h bad)).add (h good)).div_const _

theorem bellman : optimal = step optimal := by
  funext e t k c h
  apply tendsto_nhds_unique ((conv e t k c h).comp (tendsto_add_atTop_nat 1))
  change Tendsto (fun n => step (finite n) e t k c h) atTop (𝓝 (step optimal e t k c h))
  by_cases he : 2 ≤ e
  · simp only [step,if_pos he]
    apply (conv_next _ _ _ _ _).max
    apply conv_law _ _ (fun n => post (finite n) e t h) (post optimal e t h)
    intro i
    unfold post send
    exact (conv_next _ _ _ _ _).max
      ((tendsto_const_nhds.mul (tendsto_const_nhds.add (conv_next _ _ _ _ _))).add
       (tendsto_const_nhds.mul (conv_next _ _ _ _ _)))
  · simp only [step,if_neg he]
    exact conv_next _ _ _ _ _

lemma next_pos (e t k : ℕ) (c : C) (h : Bool) : 0 ≤ next optimal e t k c h := by
  have hn := next_mono sandwich.1 e t k c h
  simpa [next] using hn

lemma send_floor (e t : ℕ) (i : C) (h : Bool) :
    p i * (2*age t) ≤ send optimal e t i h := by
  unfold send
  apply le_add_of_le_of_nonneg
  · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (next_pos _ _ _ _ _)) (prob i).1
  · exact mul_nonneg (sub_nonneg.mpr (prob i).2) (next_pos _ _ _ _ _)

lemma post_pos (e t : ℕ) (h : Bool) (i : C) : 0 ≤ post optimal e t h i :=
  le_max_of_le_left (next_pos _ _ _ _ _)

lemma tomorrow (h : Bool) : 29/5 ≤ optimal 2 2 1 hi h := by
  rw [bellman]
  simp only [step, show 2 ≤ (2:ℕ) from le_rfl, if_true]
  apply le_max_of_le_right
  have hg : (99/100:ℝ)*6 ≤ post optimal 2 2 h good := by
    apply le_max_of_le_right
    have hs := send_floor 2 2 good h
    norm_num [p,age] at hs ⊢
    exact hs
  change _ ≤ row hi (post optimal 2 2 h)
  simp only [row,base]
  linarith [post_pos 2 2 h start, post_pos 2 2 h lo, post_pos 2 2 h hi,post_pos 2 2 h bad]

lemma low_send : 1 ≤ send optimal 3 1 lo false := by
  have hs := send_floor 3 1 lo false
  norm_num [p,age] at hs
  exact hs

lemma high_skip : 29/10 ≤ skip optimal 3 1 hi false := by
  change _ ≤ (99 * optimal 2 2 1 hi false + optimal 2 2 1 hi true)/200
  linarith [tomorrow false, tomorrow true]

lemma wait_upper : wait optimal 3 1 1 start false < 19/10 := by
  apply lt_of_le_of_lt (next_mono sandwich.2 _ _ _ _ _)
  rw [dry_eq]
  change row start (dry 3 2) < _
  simp only [row,base]
  have h1 := dry_poor 3 2 lo (.inr rfl)
  have h2 := dry_poor 3 2 bad (.inl rfl)
  have h3 := dry_rich 3 2 start
  have h4 := dry_rich 3 2 hi
  have h5 := dry_rich 3 2 good
  norm_num [poor,rich,U,L,age] at h1 h2 h3 h4 h5
  linarith

lemma probe_lower : 19/10 < probe optimal 3 1 1 start false := by
  have hl : 1 ≤ post optimal 3 1 false lo := le_max_of_le_right low_send
  have hh : 29/10 ≤ post optimal 3 1 false hi := le_max_of_le_left high_skip
  change _ < row start (post optimal 3 1 false)
  simp only [row,base]
  linarith [post_pos 3 1 false start,post_pos 3 1 false bad,post_pos 3 1 false good]

lemma send_lo_strict : skip optimal 3 1 lo false < send optimal 3 1 lo false := by
  apply lt_of_lt_of_le _ low_send
  apply lt_of_le_of_lt (next_mono sandwich.2 _ _ _ _ _)
  rw [dry_eq]
  apply lt_of_le_of_lt (dry_poor 2 2 lo (.inr rfl))
  norm_num [poor,U,L,age]

lemma skip_hi_strict : send optimal 3 1 hi false < skip optimal 3 1 hi false := by
  apply lt_of_lt_of_le _ high_skip
  have h (t : ℕ) : next optimal 1 t 1 hi false ≤ small t := by
    apply (next_mono sandwich.2 _ _ _ _ _).trans
    rw [dry_eq]
    exact (dry_small 1 t (by decide) hi).le
  have h0 := h 0
  have h2 := h 2
  norm_num [small,U,L,age] at h0 h2
  change p hi * (2*age 1 + next optimal 1 0 1 hi false) +
    (1-p hi)*next optimal 1 2 1 hi false < _
  norm_num [p,age]
  linarith

-- A threshold must take a maximizing action on every supported observation.
def mass (i : C) := row start (fun j => if j = i then 1 else 0)
def works (x : ℝ) : Prop := ∀ i, 0 < mass i →
  (if x ≤ p i then send optimal 3 1 i false else skip optimal 3 1 i false) =
    post optimal 3 1 false i

theorem reversal :
    wait optimal 3 1 1 start false < probe optimal 3 1 1 start false ∧
    p lo < p hi ∧ 0 < mass lo ∧ 0 < mass hi ∧
    skip optimal 3 1 lo false < send optimal 3 1 lo false ∧
    send optimal 3 1 hi false < skip optimal 3 1 hi false ∧
    ¬ ∃ x, works x := by
  have hl : 0 < mass lo := by simp +decide [mass,row,base]; norm_num
  have hh : 0 < mass hi := by simp +decide [mass,row,base]; norm_num
  have hp : p lo < p hi := by norm_num [p]
  refine ⟨wait_upper.trans probe_lower,hp,hl,hh,send_lo_strict,skip_hi_strict,?_⟩
  rintro ⟨x,hx⟩
  by_cases ht : x ≤ p lo
  · have h := hx hi hh
    rw [if_pos (ht.trans hp.le),post,max_eq_left skip_hi_strict.le] at h
    exact skip_hi_strict.ne h
  · have h := hx lo hl
    rw [if_neg ht,post,max_eq_right send_lo_strict.le] at h
    exact send_lo_strict.ne h

-- Connect to the cost-minimizing equation (7) and zero terminal costs.
def noSend (t : ℕ) := 2*age t + 2
def dual (v : Val) : Val := fun e t k c h => noSend t - v e t k c h

def waitCost (j : Val) (e t k : ℕ) (c : C) (h : Bool) := age t + wait j e t k c h
def skipCost (j : Val) (e t : ℕ) (c : C) (h : Bool) := age t + skip j e t c h
def sendCost (j : Val) (e t : ℕ) (c : C) (h : Bool) :=
  age t*(1-p c) + p c*next j (min e 3 - 2) 0 1 c h +
    (1-p c)*next j (min e 3 - 2) (t+1) 1 c h
def probeCost (j : Val) (e t k : ℕ) (c : C) (h : Bool) :=
  law k c (fun i => min (skipCost j e t i h) (sendCost j e t i h))
def eq7 (j : Val) : Val := fun e t k c h =>
  if 2 ≤ e then min (waitCost j e t k c h) (probeCost j e t k c h)
  else waitCost j e t k c h

lemma dual_next (v : Val) (e t k : ℕ) (c : C) (h : Bool) :
    next (dual v) e t k c h = noSend t/2 - next v e t k c h := by
  unfold next dual
  dsimp only
  ring

lemma dual_wait (v : Val) (e t k : ℕ) (c : C) (h : Bool) :
    waitCost (dual v) e t k c h = noSend t - wait v e t k c h := by
  unfold waitCost wait
  rw [dual_next]
  unfold noSend
  rw [inc]
  ring

lemma dual_skip (v : Val) (e t : ℕ) (c : C) (h : Bool) :
    skipCost (dual v) e t c h = noSend t - skip v e t c h := by
  unfold skipCost skip
  rw [dual_next]
  unfold noSend
  rw [inc]
  ring

lemma dual_send (v : Val) (e t : ℕ) (c : C) (h : Bool) :
    sendCost (dual v) e t c h = noSend t - send v e t c h := by
  unfold sendCost send
  rw [dual_next,dual_next]
  unfold noSend
  rw [inc, show age 0 = 1 by simp [age]]
  ring

lemma dual_probe (v : Val) (e t k : ℕ) (c : C) (h : Bool) :
    probeCost (dual v) e t k c h = noSend t - probe v e t k c h := by
  simp only [probeCost,dual_skip,dual_send,min_sub_sub_left,probe]
  simpa only [neg_one_mul, neg_add_eq_sub,post] using
    law_lin k c (-1) (noSend t) (post v e t h)

lemma conjugate (v : Val) : eq7 (dual v) = dual (step v) := by
  funext e t k c h
  change _ = noSend t - step v e t k c h
  simp only [eq7,dual_wait,dual_probe,min_sub_sub_left,step]
  split <;> rfl

def J := dual optimal
theorem satisfies : eq7 J = J := (conjugate optimal).trans (congrArg dual bellman.symm)

def shift (v : Val) (d : ℝ) : Val := fun e t k c h => v e t k c h + d*noSend t

lemma shifted (v : Val) (d : ℝ) (e t k : ℕ) (c : C) (h : Bool) :
    next (shift v d) e t k c h = next v e t k c h + d*noSend t/2 := by
  unfold next shift
  dsimp only
  ring

lemma perturb (v : Val) {d : ℝ} (hd : 0 ≤ d) :
    step (shift v d) ≤ shift (step v) (d*(3/4)) := by
  intro e t k c h
  let a := d*(3/4)*noSend t
  have h0 : d*noSend 0/2 ≤ a := by
    unfold a noSend
    have hm := mul_le_mul_of_nonneg_left (pos t) hd
    rw [show age 0 = 1 by simp [age]]
    linarith
  have ht : d*noSend (t+1)/2 ≤ a := by
    unfold a noSend
    rw [inc]
    linarith [mul_le_mul_of_nonneg_left (pos t) hd]
  have hw : wait (shift v d) e t k c h ≤ wait v e t k c h + a := by
    unfold wait
    rw [shifted]
    exact add_le_add le_rfl ht
  have hp : probe (shift v d) e t k c h ≤ probe v e t k c h + a := by
    have eq := law_lin k c 1 a (post v e t h)
    simp only [one_mul] at eq
    unfold probe
    rw [← eq]
    apply law_mono
    intro i
    unfold post
    rw [← max_add_add_right]
    apply max_le_max
    · unfold skip
      rw [shifted]
      exact add_le_add le_rfl ht
    · unfold send
      rw [shifted,shifted]
      linarith [mix_le i h0 ht]
  unfold shift
  change step (shift v d) e t k c h ≤ step v e t k c h + a
  unfold step
  split
  · rw [← max_add_add_right]
    exact max_le_max hw hp
  · exact hw

def fromZero : ℕ → Val
  | 0 => 0
  | n+1 => eq7 (fromZero n)
def upper : ℕ → Val
  | 0 => fun _ t _ _ _ => noSend t
  | n+1 => step (upper n)

lemma link (n : ℕ) : fromZero n = dual (upper n) := by
  induction n with
  | zero => funext e t k c h; simp [fromZero,dual,upper]
  | succ n ih => rw [fromZero,ih,conjugate,upper]

lemma compare_iter (n : ℕ) : finite n ≤ upper n ∧ upper n ≤ shift (finite n) ((3/4)^n) := by
  induction n with
  | zero =>
    constructor <;> intro e t k c h <;> simp [upper,shift,finite,noSend]; linarith [pos t]
  | succ n ih =>
    rw [finite,upper,pow_succ]
    exact ⟨step_mono ih.1, (step_mono ih.2).trans (perturb _ (by positivity))⟩

theorem cost_limit (e t k : ℕ) (c : C) (h : Bool) :
    Tendsto (fun n => fromZero n e t k c h) atTop (𝓝 (J e t k c h)) := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (3/4:ℝ)) (by norm_num) (by norm_num)
  have hb : Tendsto (fun n => shift (finite n) ((3/4)^n) e t k c h) atTop
      (𝓝 (optimal e t k c h)) := by
    simpa only [shift,zero_mul,add_zero] using ((conv e t k c h).add (ht.mul_const (noSend t)))
  have hu : Tendsto (fun n => upper n e t k c h) atTop (𝓝 (optimal e t k c h)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (conv e t k c h) hb
      (fun n => (compare_iter n).1 e t k c h) (fun n => (compare_iter n).2 e t k c h)
  simp only [link]
  exact tendsto_const_nhds.sub hu

theorem cost_reversal :
    probeCost J 3 1 1 start false < waitCost J 3 1 1 start false ∧
    sendCost J 3 1 lo false < skipCost J 3 1 lo false ∧
    skipCost J 3 1 hi false < sendCost J 3 1 hi false := by
  simp only [J,dual_wait,dual_probe,dual_send,dual_skip,sub_lt_sub_iff_left]
  exact ⟨reversal.1,send_lo_strict,skip_hi_strict⟩

#print axioms satisfies
#print axioms cost_limit
#print axioms cost_reversal
#print axioms reversal
end Sampling
