/-
Star 5-edge-colourings of generalized Petersen graphs GP(n,k) from periodic block certificates.

Contents
* `StarGP.GP n k`              : the generalized Petersen graph on `Bool × ZMod n`
                                 (`(false,i)` = outer vertex u_i, `(true,i)` = inner vertex v_i).
* `StarGP.IsStarEdgeColoring`  : proper edge colouring with no path or cycle on four edges using ≤ 2 colours.
* `StarGP.star_of_good`        : the covering lemma (a periodic colouring of the infinite graph GP(∞,k) all of whose
                                 radius-4k windows are good descends to a star edge colouring of GP(n,k)).
* `StarGP.small_ok`            : a word of length n whose cyclic windows are good colours GP(n,k).
* `StarGP.glue_ok`             : the gluing lemma: words `A`, `B` with `B` agreeing with `A^∞` on its first 8k
                                 letters give star edge colourings of GP(|B| + |A| x, k) for all x.
No `sorry`, no `native_decide`, no axioms beyond the three standard ones.
-/
import Mathlib

namespace StarGP

/-! ## Definitions -/

/-- The generalized Petersen graph `GP(n,k)`: `(false,i) = u_i`, `(true,i) = v_i`;
edges `u_i u_{i+1}` (rim), `u_i v_i` (spoke), `v_i v_{i+k}` (inner). -/
def GP (n k : ℕ) : SimpleGraph (Bool × ZMod n) :=
  SimpleGraph.fromRel fun x y =>
    (x.1 = false ∧ y.1 = false ∧ y.2 = x.2 + 1) ∨
    (x.1 = false ∧ y.1 = true ∧ y.2 = x.2) ∨
    (x.1 = true ∧ y.1 = true ∧ y.2 = x.2 + (k : ZMod n))

/-- `c` is a star edge colouring of `G`: adjacent edges get different colours, and no path with four edges
(`v0,…,v4` distinct) and no 4-cycle (`v0 = v4`, the rest distinct) has all its edges in two colours `a, b`. -/
structure IsStarEdgeColoring {V α : Type*} (G : SimpleGraph V) (c : Sym2 V → α) : Prop where
  proper : ∀ x y z, G.Adj x y → G.Adj y z → x ≠ z → c s(x, y) ≠ c s(y, z)
  star : ∀ v0 v1 v2 v3 v4, G.Adj v0 v1 → G.Adj v1 v2 → G.Adj v2 v3 → G.Adj v3 v4 →
    v0 ≠ v2 → v0 ≠ v3 → v1 ≠ v3 → v1 ≠ v4 → v2 ≠ v4 →
    ¬ ∃ a b : α, ∀ e ∈ [s(v0, v1), s(v1, v2), s(v2, v3), s(v3, v4)], c e = a ∨ c e = b

/-- `G` has a star edge colouring with 5 colours. -/
def StarEdgeColorable5 {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ c : Sym2 V → Fin 5, IsStarEdgeColoring G c

/-! ## The infinite graph GP(∞,k), walks from a base vertex -/

/-- A letter: the colours of the rim edge `u_i u_{i+1}`, the spoke `u_i v_i`, the inner edge `v_i v_{i+k}`. -/
abbrev T := Fin 5 × Fin 5 × Fin 5

inductive Kind | R | S | C
  deriving DecidableEq

inductive Mv | fwd | bwd | sp
  deriving DecidableEq

/-- the neighbour of `v` in GP(∞,k) reached by move `m` -/
def step (k : ℤ) (v : Bool × ℤ) : Mv → Bool × ℤ
  | .fwd => if v.1 then (true, v.2 + k) else (false, v.2 + 1)
  | .bwd => if v.1 then (true, v.2 - k) else (false, v.2 - 1)
  | .sp => (!v.1, v.2)

/-- the label (kind, position) of the edge traversed by move `m` from `v` -/
def lab (k : ℤ) (v : Bool × ℤ) : Mv → Kind × ℤ
  | .fwd => if v.1 then (.C, v.2) else (.R, v.2)
  | .bwd => if v.1 then (.C, v.2 - k) else (.R, v.2 - 1)
  | .sp => (.S, v.2)

def col (g : ℤ → T) (e : Kind × ℤ) : Fin 5 :=
  match e.1 with
  | .R => (g e.2).1
  | .S => (g e.2).2.1
  | .C => (g e.2).2.2

/-- two consecutive edges from `(b,0)` (not backtracking) with the same colour -/
def bad2 (g : ℤ → T) (k : ℤ) (b : Bool) (m1 m2 : Mv) : Bool :=
  decide (step k (step k (b, 0) m1) m2 ≠ (b, 0)) &&
    decide (col g (lab k (b, 0) m1) = col g (lab k (step k (b, 0) m1) m2))

/-- a non-backtracking 4-walk from `(b,0)` coloured `x y x y` -/
def bad4 (g : ℤ → T) (k : ℤ) (b : Bool) (m1 m2 m3 m4 : Mv) : Bool :=
  decide (step k (step k (b, 0) m1) m2 ≠ (b, 0)) &&
  decide (step k (step k (step k (b, 0) m1) m2) m3 ≠ step k (b, 0) m1) &&
  decide (step k (step k (step k (step k (b, 0) m1) m2) m3) m4 ≠ step k (step k (b, 0) m1) m2) &&
  decide (col g (lab k (b, 0) m1) = col g (lab k (step k (step k (b, 0) m1) m2) m3)) &&
  decide (col g (lab k (step k (b, 0) m1) m2) =
    col g (lab k (step k (step k (step k (b, 0) m1) m2) m3) m4))

/-- the window of `g` around position 0 is good -/
def Good0 (g : ℤ → T) (k : ℤ) : Prop :=
  (∀ b m1 m2, bad2 g k b m1 m2 = false) ∧ (∀ b m1 m2 m3 m4, bad4 g k b m1 m2 m3 m4 = false)

def allMv : List Mv := [.fwd, .bwd, .sp]

/-- executable form of `Good0` -/
def good0B (g : ℤ → T) (k : ℤ) : Bool :=
  [false, true].all fun b => allMv.all fun m1 => allMv.all fun m2 =>
    !bad2 g k b m1 m2 && allMv.all fun m3 => allMv.all fun m4 => !bad4 g k b m1 m2 m3 m4

theorem mem_allMv (m : Mv) : m ∈ allMv := by cases m <;> simp [allMv]

theorem good0_of_B {g : ℤ → T} {k : ℤ} (h : good0B g k = true) : Good0 g k := by
  have key : ∀ b m1 m2, (!bad2 g k b m1 m2 && allMv.all fun m3 => allMv.all fun m4 =>
      !bad4 g k b m1 m2 m3 m4) = true := by
    intro b m1 m2
    have h1 := List.all_eq_true.mp h b (by cases b <;> simp)
    have h2 := List.all_eq_true.mp h1 m1 (mem_allMv _)
    exact List.all_eq_true.mp h2 m2 (mem_allMv _)
  constructor
  · intro b m1 m2
    have := key b m1 m2
    rw [Bool.and_eq_true] at this
    simpa using this.1
  · intro b m1 m2 m3 m4
    have := key b m1 m2
    rw [Bool.and_eq_true] at this
    have h3 := List.all_eq_true.mp this.2 m3 (mem_allMv _)
    have h4 := List.all_eq_true.mp h3 m4 (mem_allMv _)
    simpa using h4

/-! ## Locality: `Good0 g k` only depends on `g` on `[-4k, 4k]` -/

theorem step_bd {k : ℤ} (hk : 1 ≤ k) {r : ℤ} (v : Bool × ℤ) (m : Mv) (h1 : -r ≤ v.2) (h2 : v.2 ≤ r) :
    -(r + k) ≤ (step k v m).2 ∧ (step k v m).2 ≤ r + k := by
  obtain ⟨b, i⟩ := v
  cases m <;> cases b <;> simp [step] at * <;> omega

theorem lab_bd {k : ℤ} (hk : 1 ≤ k) {r : ℤ} (v : Bool × ℤ) (m : Mv) (h1 : -r ≤ v.2) (h2 : v.2 ≤ r) :
    -(r + k) ≤ (lab k v m).2 ∧ (lab k v m).2 ≤ r + k := by
  obtain ⟨b, i⟩ := v
  cases m <;> cases b <;> simp [lab] at * <;> omega

theorem col_congr {g g' : ℤ → T} {R : ℤ} (h : ∀ z, -R ≤ z → z ≤ R → g z = g' z) (e : Kind × ℤ)
    (h1 : -R ≤ e.2) (h2 : e.2 ≤ R) : col g e = col g' e := by
  obtain ⟨kd, p⟩ := e
  cases kd <;> simp only [col] <;> rw [h p h1 h2]

theorem Good0.congr {g g' : ℤ → T} {k : ℤ} (hk : 1 ≤ k)
    (h : ∀ z, -(4 * k) ≤ z → z ≤ 4 * k → g z = g' z) (hg : Good0 g k) : Good0 g' k := by
  have e1 : ∀ b m1, col g (lab k (b, 0) m1) = col g' (lab k (b, 0) m1) := by
    intro b m1
    have := lab_bd hk (r := 0) (b, 0) m1 (by simp) (by simp)
    exact col_congr h _ (by omega) (by omega)
  have e2 : ∀ b m1 m2, col g (lab k (step k (b, 0) m1) m2) = col g' (lab k (step k (b, 0) m1) m2) := by
    intro b m1 m2
    have s1 := step_bd hk (r := 0) (b, 0) m1 (by simp) (by simp)
    have := lab_bd hk (r := 0 + k) _ m2 s1.1 s1.2
    exact col_congr h _ (by omega) (by omega)
  have e3 : ∀ b m1 m2 m3, col g (lab k (step k (step k (b, 0) m1) m2) m3) =
      col g' (lab k (step k (step k (b, 0) m1) m2) m3) := by
    intro b m1 m2 m3
    have s1 := step_bd hk (r := 0) (b, 0) m1 (by simp) (by simp)
    have s2 := step_bd hk (r := 0 + k) _ m2 s1.1 s1.2
    have := lab_bd hk (r := 0 + k + k) _ m3 s2.1 s2.2
    exact col_congr h _ (by omega) (by omega)
  have e4 : ∀ b m1 m2 m3 m4, col g (lab k (step k (step k (step k (b, 0) m1) m2) m3) m4) =
      col g' (lab k (step k (step k (step k (b, 0) m1) m2) m3) m4) := by
    intro b m1 m2 m3 m4
    have s1 := step_bd hk (r := 0) (b, 0) m1 (by simp) (by simp)
    have s2 := step_bd hk (r := 0 + k) _ m2 s1.1 s1.2
    have s3 := step_bd hk (r := 0 + k + k) _ m3 s2.1 s2.2
    have := lab_bd hk (r := 0 + k + k + k) _ m4 s3.1 s3.2
    exact col_congr h _ (by omega) (by omega)
  constructor
  · intro b m1 m2
    have := hg.1 b m1 m2
    simp only [bad2] at this ⊢
    rw [← e1, ← e2]; exact this
  · intro b m1 m2 m3 m4
    have := hg.2 b m1 m2 m3 m4
    simp only [bad4] at this ⊢
    rw [← e1, ← e2, ← e3, ← e4]; exact this

/-! ## Descent to GP(n,k) -/

section descent

variable (n k : ℕ) (f : ℤ → T)

def fbar (i : ZMod n) : T := f (i.val : ℤ)

theorem periodic_emod (hper : ∀ z, f (z + n) = f z) (z : ℤ) : f (z % n) = f z := by
  have hp : Function.Periodic f (n : ℤ) := hper
  have := (hp.int_mul (z / n)) (z % n)
  rw [← this]
  congr 1
  have := Int.emod_add_mul_ediv z n
  simp only [Int.cast_id]
  linarith

theorem fbar_cast [NeZero n] (hper : ∀ z, f (z + n) = f z) (z : ℤ) : fbar n f (z : ZMod n) = f z := by
  unfold fbar
  rw [ZMod.val_intCast]
  exact periodic_emod n f hper z

/-- colour of the edge `xy` of GP(n,k) (symmetric; junk value 0 on non-edges) -/
def ecol (x y : Bool × ZMod n) : Fin 5 :=
  match x.1, y.1 with
  | false, false =>
      if y.2 = x.2 + 1 then (fbar n f x.2).1 else if x.2 = y.2 + 1 then (fbar n f y.2).1 else 0
  | false, true => (fbar n f x.2).2.1
  | true, false => (fbar n f y.2).2.1
  | true, true =>
      if y.2 = x.2 + k then (fbar n f x.2).2.2 else if x.2 = y.2 + k then (fbar n f y.2).2.2 else 0

variable {n k}

theorem two_ne (hn : 2 < n) : (1 : ZMod n) + 1 ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod n) = 0 := by push_cast; rw [← h]; ring
  rw [ZMod.natCast_eq_zero_iff] at h'
  exact absurd (Nat.le_of_dvd (by norm_num) h') (by omega)

theorem twok_ne (hk : 1 ≤ k) (hn : 2 * k < n) : (k : ZMod n) + k ≠ 0 := by
  intro h
  have h' : ((2 * k : ℕ) : ZMod n) = 0 := by push_cast; rw [← h]; ring
  rw [ZMod.natCast_eq_zero_iff] at h'
  exact absurd (Nat.le_of_dvd (by omega) h') (by omega)

theorem ecol_symm (hk : 1 ≤ k) (hn : 2 * k < n) (x y : Bool × ZMod n) :
    ecol n k f x y = ecol n k f y x := by
  have h2 := two_ne (n := n) (by omega)
  have h2k := twok_ne hk hn
  obtain ⟨b, i⟩ := x
  obtain ⟨b', j⟩ := y
  cases b <;> cases b' <;> simp only [ecol]
  · by_cases h : j = i + 1
    · have h' : ¬ i = j + 1 := by
        intro h'; apply h2; subst h
        linear_combination -h'
      subst h
      have h'' : ¬ i = i + 1 + 1 := h'
      simp [h'']
    · by_cases h' : i = j + 1
      · subst h'
        have h'' : ¬ j = j + 1 + 1 := h
        simp [h'']
      · simp [h, h']
  · by_cases h : j = i + k
    · have h' : ¬ i = j + k := by
        intro h'; apply h2k; subst h
        linear_combination -h'
      subst h
      have h'' : ¬ i = i + (k : ZMod n) + k := h'
      simp [h'']
    · by_cases h' : i = j + k
      · subst h'
        have h'' : ¬ j = j + (k : ZMod n) + k := h
        simp [h'']
      · simp [h, h']

theorem ecol_ff (i : ZMod n) : ecol n k f (false, i) (false, i + 1) = (fbar n f i).1 := by
  simp [ecol]

theorem ecol_ft (i i' : ZMod n) : ecol n k f (false, i) (true, i') = (fbar n f i).2.1 := by
  simp [ecol]

theorem ecol_tf (i i' : ZMod n) : ecol n k f (true, i') (false, i) = (fbar n f i).2.1 := by
  simp [ecol]

theorem ecol_tt (i : ZMod n) : ecol n k f (true, i) (true, i + k) = (fbar n f i).2.2 := by
  simp [ecol]

/-- projection GP(∞,k) → GP(n,k), based at `j` -/
def proj (n : ℕ) (j : ℤ) (v : Bool × ℤ) : Bool × ZMod n := (v.1, ((j + v.2 : ℤ) : ZMod n))

theorem lift_step [NeZero n] (hk : 1 ≤ k) (hn : 2 * k < n) (hper : ∀ z, f (z + n) = f z) (j : ℤ)
    (v : Bool × ℤ) (y : Bool × ZMod n) (hadj : (GP n k).Adj (proj n j v) y) :
    ∃ m, y = proj n j (step k v m) ∧
      ecol n k f (proj n j v) y = col (fun δ => f (j + δ)) (lab k v m) := by
  have h2 := two_ne (n := n) (by omega)
  have h2k := twok_ne hk hn
  obtain ⟨b, d⟩ := v
  obtain ⟨b', i⟩ := y
  simp only [GP, SimpleGraph.fromRel_adj, proj] at hadj
  rcases hadj with ⟨-, (⟨hb, hb', hi⟩ | ⟨hb, hb', hi⟩ | ⟨hb, hb', hi⟩) |
    (⟨hb', hb, hi⟩ | ⟨hb', hb, hi⟩ | ⟨hb', hb, hi⟩)⟩
  · -- rim forward
    subst hb hb' hi
    refine ⟨.fwd, ?_, ?_⟩
    · simp [step, proj]; push_cast; ring
    · simp only [proj]
      rw [ecol_ff]
      simp only [lab, col, Bool.false_eq_true, if_false]
      rw [fbar_cast n f hper]
  · -- spoke from u
    subst hb hb' hi
    refine ⟨.sp, ?_, ?_⟩
    · simp [step, proj]
    · simp only [proj]
      rw [ecol_ft]
      simp only [lab, col]
      rw [fbar_cast n f hper]
  · -- inner forward
    subst hb hb' hi
    refine ⟨.fwd, ?_, ?_⟩
    · simp [step, proj]; push_cast; ring
    · simp only [proj]
      rw [ecol_tt]
      simp only [lab, col, if_true]
      rw [fbar_cast n f hper]
  · -- rim backward
    subst hb hb'
    have hi' : i = ((j + (d - 1) : ℤ) : ZMod n) := by
      push_cast; push_cast at hi; linear_combination -hi
    subst hi'
    refine ⟨.bwd, ?_, ?_⟩
    · simp [step, proj]
    · have heq : ((j + d : ℤ) : ZMod n) = ((j + (d - 1) : ℤ) : ZMod n) + 1 := by push_cast; ring
      simp only [proj]
      rw [ecol_symm f hk hn, heq, ecol_ff]
      simp only [lab, col, Bool.false_eq_true, if_false]
      rw [fbar_cast n f hper]
  · -- spoke from v
    subst hb hb'
    subst hi
    refine ⟨.sp, ?_, ?_⟩
    · simp [step, proj]
    · simp only [proj]
      rw [ecol_tf]
      simp only [lab, col]
      rw [fbar_cast n f hper]
  · -- inner backward
    subst hb hb'
    have hi' : i = ((j + (d - k) : ℤ) : ZMod n) := by
      push_cast; push_cast at hi; linear_combination -hi
    subst hi'
    refine ⟨.bwd, ?_, ?_⟩
    · simp [step, proj]
    · have heq : ((j + d : ℤ) : ZMod n) = ((j + (d - k) : ℤ) : ZMod n) + k := by push_cast; ring
      simp only [proj]
      rw [ecol_symm f hk hn, heq, ecol_tt]
      simp only [lab, col, if_true]
      rw [fbar_cast n f hper]

/-- **Covering lemma.** If `f : ℤ → T` is `n`-periodic and every window of `f` is good, then the induced edge
colouring of `GP(n,k)` is a star edge colouring. -/
theorem star_of_good (hk : 1 ≤ k) (hn : 2 * k < n) (hper : ∀ z, f (z + n) = f z)
    (hg : ∀ j : ℤ, Good0 (fun δ => f (j + δ)) (k : ℤ)) : StarEdgeColorable5 (GP n k) := by
  have : NeZero n := ⟨by omega⟩
  let c : Sym2 (Bool × ZMod n) → Fin 5 :=
    Sym2.lift ⟨ecol n k f, fun x y => ecol_symm f hk hn x y⟩
  have hc : ∀ x y, c s(x, y) = ecol n k f x y := fun x y => rfl
  have base : ∀ (b : Bool) (j : ℤ), ((b, (j : ZMod n)) : Bool × ZMod n) = proj n j (b, 0) := by
    intro b j; simp [proj]
  have hprop : ∀ x y z, (GP n k).Adj x y → (GP n k).Adj y z → x ≠ z → c s(x, y) ≠ c s(y, z) := by
    rintro ⟨b, i⟩ y z hxy hyz hxz
    obtain ⟨j, rfl⟩ := ZMod.intCast_surjective i
    rw [base] at hxy hxz ⊢
    obtain ⟨m1, rfl, c1⟩ := lift_step f hk hn hper j _ y hxy
    obtain ⟨m2, rfl, c2⟩ := lift_step f hk hn hper j _ z hyz
    have hb := (hg j).1 b m1 m2
    rw [hc, hc, c1, c2]
    intro heq
    have hne : step (k : ℤ) (step (k : ℤ) (b, 0) m1) m2 ≠ (b, 0) := by
      intro h; apply hxz; rw [h]
    simp [bad2, hne, heq] at hb
  refine ⟨c, hprop, ?_⟩
  intro v0 v1 v2 v3 v4 a01 a12 a23 a34 n02 _ n13 _ n24 ⟨a, b, hab⟩
  have p1 := hprop v0 v1 v2 a01 a12 n02
  have p2 := hprop v1 v2 v3 a12 a23 n13
  have p3 := hprop v2 v3 v4 a23 a34 n24
  have q1 := hab s(v0, v1) (by simp)
  have q2 := hab s(v1, v2) (by simp)
  have q3 := hab s(v2, v3) (by simp)
  have q4 := hab s(v3, v4) (by simp)
  have e13 : c s(v0, v1) = c s(v2, v3) := by
    rcases q1 with q1 | q1 <;> rcases q2 with q2 | q2 <;> rcases q3 with q3 | q3 <;>
      first
        | exact q1.trans q3.symm
        | exact absurd (q1.trans q2.symm) p1
        | exact absurd (q2.trans q3.symm) p2
  have e24 : c s(v1, v2) = c s(v3, v4) := by
    rcases q2 with q2 | q2 <;> rcases q3 with q3 | q3 <;> rcases q4 with q4 | q4 <;>
      first
        | exact q2.trans q4.symm
        | exact absurd (q2.trans q3.symm) p2
        | exact absurd (q3.trans q4.symm) p3
  clear p1 p2 p3 q1 q2 q3 q4 hab
  obtain ⟨b0, i⟩ := v0
  obtain ⟨j, rfl⟩ := ZMod.intCast_surjective i
  rw [base] at a01 n02 e13
  obtain ⟨m1, rfl, c1⟩ := lift_step f hk hn hper j _ v1 a01
  obtain ⟨m2, rfl, c2⟩ := lift_step f hk hn hper j _ v2 a12
  obtain ⟨m3, rfl, c3⟩ := lift_step f hk hn hper j _ v3 a23
  obtain ⟨m4, rfl, c4⟩ := lift_step f hk hn hper j _ v4 a34
  have hb := (hg j).2 b0 m1 m2 m3 m4
  rw [hc, hc, c1, c3] at e13
  rw [hc, hc, c2, c4] at e24
  have ne1 : step (k : ℤ) (step (k : ℤ) (b0, 0) m1) m2 ≠ (b0, 0) := by
    intro h; apply n02; rw [h]
  have ne2 : step (k : ℤ) (step (k : ℤ) (step (k : ℤ) (b0, 0) m1) m2) m3 ≠ step (k : ℤ) (b0, 0) m1 := by
    intro h; apply n13; rw [h]
  have ne3 : step (k : ℤ) (step (k : ℤ) (step (k : ℤ) (step (k : ℤ) (b0, 0) m1) m2) m3) m4 ≠
      step (k : ℤ) (step (k : ℤ) (b0, 0) m1) m2 := by
    intro h; apply n24; rw [h]
  simp [bad4, ne1, ne2, ne3, e13, e24] at hb

end descent

/-! ## Words -/

/-- periodic extension of `g : ℕ → T` with period `n` -/
def ext (g : ℕ → T) (n : ℕ) (z : ℤ) : T := g (z % n).toNat

theorem ext_nat (g : ℕ → T) (n N : ℕ) : ext g n (N : ℤ) = g (N % n) := by
  unfold ext
  congr 1

theorem ext_per (g : ℕ → T) (n : ℕ) (z : ℤ) : ext g n (z + n) = ext g n z := by
  unfold ext
  rw [Int.add_emod_right]

theorem ext_emod (g : ℕ → T) (n : ℕ) (z : ℤ) : ext g n (z % n) = ext g n z := by
  unfold ext
  rw [Int.emod_emod_of_dvd _ (dvd_refl _)]

/-- the word `W` read cyclically -/
def winf (W : List T) : ℤ → T := ext (fun i => W.getD i default) W.length

/-- every cyclic window of `W` is good (executable) -/
def checkWord (W : List T) (k : ℕ) : Bool :=
  (List.range W.length).all fun t => good0B (fun δ => winf W ((t : ℤ) + δ)) (k : ℤ)

/-- `B` agrees with `A^∞` on its first `8k` letters (executable) -/
def checkPrefix (A B : List T) (k : ℕ) : Bool :=
  (List.range (8 * k)).all fun m => decide (B.getD m default = A.getD (m % A.length) default)

theorem winf_good (W : List T) (k : ℕ) (hW : 0 < W.length) (h : checkWord W k = true) (j : ℤ) :
    Good0 (fun δ => winf W (j + δ)) (k : ℤ) := by
  have hpos : (0 : ℤ) < (W.length : ℤ) := by exact_mod_cast hW
  have h0 : 0 ≤ j % (W.length : ℤ) := Int.emod_nonneg _ (by omega)
  have h1 : j % (W.length : ℤ) < W.length := Int.emod_lt_of_pos _ hpos
  obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le h0
  have htl : t < W.length := by omega
  have := good0_of_B (List.all_eq_true.mp h t (List.mem_range.mpr htl))
  have hfun : (fun δ => winf W (j + δ)) = (fun δ => winf W ((t : ℤ) + δ)) := by
    funext δ
    unfold winf
    rw [← ext_emod _ _ (j + δ), ← ext_emod _ _ ((t : ℤ) + δ)]
    congr 1
    rw [← ht, Int.emod_add_emod]
  rw [hfun]; exact this

/-- **Small cases.** A word of length `n > 2k` all of whose cyclic windows are good gives a star 5-edge-colouring
of `GP(n,k)`. -/
theorem small_ok (k n : ℕ) (W : List T) (hk : 1 ≤ k) (hn : 2 * k < n) (hlen : W.length = n)
    (hc : checkWord W k = true) : StarEdgeColorable5 (GP n k) := by
  subst hlen
  exact star_of_good (winf W) hk hn (fun z => ext_per _ _ z) (winf_good W k (by omega) hc)

/-! ## Gluing -/

/-- the word `B A A A …` (one period of length `n = |B| + |A| x`) -/
def glueN (A B : List T) (i : ℕ) : T :=
  if i < B.length then B.getD i default else A.getD ((i - B.length) % A.length) default

theorem glue_window (k : ℕ) (A B : List T) (ha : 0 < A.length) (hb : 8 * k ≤ B.length)
    (hpre : checkPrefix A B k = true) (x : ℕ) (N : ℕ) :
    (N < B.length + 8 * k → ext (glueN A B) (B.length + A.length * x) (N : ℤ) = winf B (N : ℤ)) ∧
    (B.length ≤ N → N < B.length + A.length * x + 8 * k →
      ext (glueN A B) (B.length + A.length * x) (N : ℤ) = winf A ((N : ℤ) - B.length)) := by
  have pre : ∀ m, m < 8 * k → B.getD m default = A.getD (m % A.length) default := by
    intro m hm
    have := List.all_eq_true.mp hpre m (List.mem_range.mpr hm)
    simpa using this
  set a := A.length with ha'
  set b := B.length with hb'
  set n := b + a * x with hn'
  have hbn : b ≤ n := Nat.le_add_right _ _
  rw [ext_nat]
  constructor
  · intro hN
    unfold winf
    rw [ext_nat, ← hb']
    rcases Nat.lt_or_ge N n with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt]
      rcases Nat.lt_or_ge N b with hlb | hgb
      · rw [Nat.mod_eq_of_lt hlb]; simp only [glueN, ← hb', if_pos hlb]
      · have e : N % b = N - b := by
          rw [Nat.mod_eq_sub_mod hgb, Nat.mod_eq_of_lt (by omega)]
        rw [e]; simp only [glueN, ← hb', ← ha', if_neg (not_lt.mpr hgb)]
        rw [pre (N - b) (by omega)]
    · have e1 : N % n = N - n := by
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
      have hgb : b ≤ N := le_trans hbn hge
      have e2 : N % b = N - b := by
        rw [Nat.mod_eq_sub_mod hgb, Nat.mod_eq_of_lt (by omega)]
      rw [e1, e2]
      have hlt : N - n < b := by omega
      simp only [glueN, ← hb', if_pos hlt]
      rw [pre (N - n) (by omega), pre (N - b) (by omega)]
      congr 1
      have : N - b = (N - n) + a * x := by omega
      rw [this, Nat.add_mul_mod_self_left]
  · intro hNb hN
    obtain ⟨M, rfl⟩ : ∃ M, N = b + M := ⟨N - b, by omega⟩
    have hcast : ((b + M : ℕ) : ℤ) - (b : ℤ) = (M : ℤ) := by push_cast; ring
    rw [hcast]
    unfold winf
    rw [ext_nat, ← ha']
    rcases Nat.lt_or_ge (b + M) n with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt]
      simp only [glueN, ← hb', ← ha', if_neg (not_lt.mpr (Nat.le_add_right b M))]
      rw [Nat.add_sub_cancel_left]
    · have e1 : (b + M) % n = b + M - n := by
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
      rw [e1]
      have hlt : b + M - n < b := by omega
      simp only [glueN, ← hb', if_pos hlt]
      rw [pre (b + M - n) (by omega)]
      congr 1
      have : M = (b + M - n) + a * x := by omega
      conv_rhs => rw [this, Nat.add_mul_mod_self_left]

/-- **Gluing lemma.** If all cyclic windows of `A` and of `B` are good, `|B| ≥ 8k`, and `B` agrees with `A^∞` on its
first `8k` letters, then for every `x` the word `B A^x` gives a star 5-edge-colouring of `GP(|B| + |A| x, k)`. -/
theorem glue_ok (k a b : ℕ) (A B : List T) (hk : 1 ≤ k) (hA : A.length = a) (hB : B.length = b)
    (ha : 0 < a) (hb : 8 * k ≤ b) (hpre : checkPrefix A B k = true)
    (hcA : checkWord A k = true) (hcB : checkWord B k = true) (x : ℕ) :
    StarEdgeColorable5 (GP (b + a * x) k) := by
  subst hA hB
  set n := B.length + A.length * x with hn
  have hbn : B.length ≤ n := Nat.le_add_right _ _
  have hnpos : (0 : ℤ) < (n : ℤ) := by
    have : 0 < n := by omega
    exact_mod_cast this
  refine star_of_good (ext (glueN A B) n) hk (by omega) (fun z => ext_per _ _ z) ?_
  intro j
  -- representative J of j mod n with 4k ≤ J < n + 4k
  set J : ℤ := (j - 4 * k) % n + 4 * k with hJ
  have hJ0 : (4 * k : ℤ) ≤ J := by
    have := Int.emod_nonneg (j - 4 * k) (by omega : (n : ℤ) ≠ 0)
    omega
  have hJ1 : J < n + 4 * k := by
    have := Int.emod_lt_of_pos (j - 4 * k) hnpos
    omega
  have hfun : (fun δ => ext (glueN A B) n (j + δ)) = (fun δ => ext (glueN A B) n (J + δ)) := by
    funext δ
    rw [← ext_emod _ _ (j + δ), ← ext_emod _ _ (J + δ)]
    congr 1
    rw [hJ, add_assoc, Int.emod_add_emod]
    congr 1; ring
  rw [hfun]
  have hkz : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
  by_cases hcase : J < B.length + 4 * k
  · refine Good0.congr hkz ?_ (winf_good B k (by omega) hcB J)
    intro z hz1 hz2
    obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ J + z)
    rw [hN]
    exact ((glue_window k A B ha hb hpre x N).1 (by omega)).symm
  · refine Good0.congr hkz ?_ (winf_good A k ha hcA (J - B.length))
    intro z hz1 hz2
    obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ J + z)
    have e : J - B.length + z = (N : ℤ) - B.length := by omega
    rw [hN, e]
    exact ((glue_window k A B ha hb hpre x N).2 (by omega) (by omega)).symm

end StarGP
