/-
Cup stacking / frog jumping on complete binary trees: definitions (milestone M1).

Sources (see ../faithfulness.md for the quotations):
* A. Veselovac, "Frog jumping problem on simple graphs", final thesis, J. J. Strossmayer University of
  Osijek, 2022, Definitions 1.1-1.3 and Section 5 (Conjecture 5.1).
* Fay, Hurlbert, Tennant, "Cup stacking in graphs", Discrete Math. 347 (2024), arXiv:2310.06192, Section 1,
  Conjecture 30.
* MathOverflow question 370694.
-/
import Mathlib

namespace Cup

/-- A vertex of a complete binary tree, given by the path from the root: `false` = go to the left child,
`true` = go to the right child. The root is `[]`. The complete binary tree `T_h` of height `h` consists of the
paths of length `≤ h` (so it has `2^(h+1) - 1` vertices); the depth of `p` is `p.length`. -/
abbrev V := List Bool

/-- Tree distance between two vertices: strip the common prefix (the path to the lowest common ancestor),
then add the two remaining lengths. `Cup.treeGraph_dist` (file `Graph.lean`) proves that this is the graph
distance of the tree. -/
def dist : V → V → ℕ
  | a :: p, b :: q => if a = b then dist p q else (p.length + 1) + (q.length + 1)
  | [], q => q.length
  | p, [] => p.length

/-- A configuration: the number of cups (frogs) on every vertex. -/
abbrev Config := V → ℕ

/-- The initial configuration of `T_h`: one cup on every vertex of `T_h` (and nothing elsewhere). -/
def init (h : ℕ) : Config := fun p => if p.length ≤ h then 1 else 0

/-- The result of moving the whole stack of `u` onto `v`. -/
def move (c : Config) (u v : V) : Config :=
  fun p => if p = u then 0 else if p = v then c u + c v else c p

/-- One legal move in `T_h`: the whole stack on `u` (of size `c u ≥ 1`) is put on `v`, where `v` is non-empty
and at distance exactly `c u` from `u`. -/
inductive Step (h : ℕ) : Config → Config → Prop
  | mk (c : Config) (u v : V) : u.length ≤ h → v.length ≤ h → c u ≠ 0 → c v ≠ 0 → dist u v = c u →
      Step h c (move c u v)

/-- Reachability by a finite sequence of legal moves in `T_h`. -/
def Reach (h : ℕ) : Config → Config → Prop := Relation.ReflTransGen (Step h)

/-- All cups of `T_h` on the vertex `r`. -/
def solved (h : ℕ) (r : V) : Config := fun p => if p = r then 2 ^ (h + 1) - 1 else 0

/-- The vertex `r` of `T_h` is solvable (a solvable target): some sequence of legal moves, starting with one
cup on every vertex, ends with all `2^(h+1) - 1` cups on `r`. -/
def Solvable (h : ℕ) (r : V) : Prop := r.length ≤ h ∧ Reach h (init h) (solved h r)

/-- Theorem A: the root of `T_h` is solvable for every `h ≥ 3`. -/
def TheoremA : Prop := ∀ h : ℕ, 3 ≤ h → Solvable h []

/-! ### Basic facts about the distance -/

@[simp] theorem dist_nil_left (q : V) : dist [] q = q.length := by
  cases q <;> simp [dist]

@[simp] theorem dist_nil_right (p : V) : dist p [] = p.length := by
  cases p <;> simp [dist]

@[simp] theorem dist_cons_same (a : Bool) (p q : V) : dist (a :: p) (a :: q) = dist p q := by
  simp [dist]

/-- Lemma 2.1 (in the form used): vertices below different children of a vertex. -/
@[simp] theorem dist_false_true (p q : V) : dist (false :: p) (true :: q) = p.length + q.length + 2 := by
  simp [dist]; omega

@[simp] theorem dist_true_false (p q : V) : dist (true :: p) (false :: q) = p.length + q.length + 2 := by
  simp [dist]; omega

theorem dist_self (p : V) : dist p p = 0 := by
  induction p with
  | nil => simp
  | cons a p ih => simpa using ih

theorem dist_comm (p q : V) : dist p q = dist q p := by
  induction p generalizing q with
  | nil => simp
  | cons a p ih =>
    cases q with
    | nil => simp
    | cons b q =>
      by_cases hab : a = b
      · subst hab; simpa using ih q
      · have hba : ¬ b = a := fun h => hab h.symm
        simp [dist, hab, hba]; omega

/-! ### Basic facts about moves -/

theorem Reach.refl' {h : ℕ} (c : Config) : Reach h c c := Relation.ReflTransGen.refl

theorem Reach.trans' {h : ℕ} {a b c : Config} (h1 : Reach h a b) (h2 : Reach h b c) : Reach h a c :=
  Relation.ReflTransGen.trans h1 h2

theorem Step.mono {h h' : ℕ} (hh : h ≤ h') {c c' : Config} (s : Step h c c') : Step h' c c' := by
  cases s with
  | mk u v hu hv h1 h2 h3 => exact Step.mk c u v (hu.trans hh) (hv.trans hh) h1 h2 h3

theorem Reach.mono {h h' : ℕ} (hh : h ≤ h') {c c' : Config} (r : Reach h c c') : Reach h' c c' := by
  induction r with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ st ih => exact Relation.ReflTransGen.tail ih (st.mono hh)

/-- A single legal move, as a `Reach`. -/
theorem Reach.single {h : ℕ} (c : Config) (u v : V) (hu : u.length ≤ h) (hv : v.length ≤ h)
    (h1 : c u ≠ 0) (h2 : c v ≠ 0) (h3 : dist u v = c u) : Reach h c (move c u v) :=
  Relation.ReflTransGen.single (Step.mk c u v hu hv h1 h2 h3)

/-- An empty vertex stays empty. -/
theorem Step.zero_stays {h : ℕ} {c c' : Config} (s : Step h c c') (r : V) (hr : c r = 0) : c' r = 0 := by
  cases s with
  | mk u v hu hv h1 h2 h3 =>
    unfold move
    by_cases e1 : r = u
    · simp [e1]
    · by_cases e2 : r = v
      · subst e2; exact absurd hr h2
      · simp [e1, e2, hr]

theorem Reach.zero_stays {h : ℕ} {c c' : Config} (s : Reach h c c') (r : V) (hr : c r = 0) : c' r = 0 := by
  induction s with
  | refl => exact hr
  | tail _ st ih => exact st.zero_stays r ih

/-- Put `e` extra cups on `r`. -/
def addAt (c : Config) (r : V) (e : ℕ) : Config := fun p => if p = r then c p + e else c p

theorem addAt_move (c : Config) (u v r : V) (e : ℕ) (hur : u ≠ r) :
    addAt (move c u v) r e = move (addAt c r e) u v := by
  funext p
  unfold addAt move
  by_cases e1 : p = u
  · subst e1; simp [hur]
  · by_cases e2 : p = v
    · subst e2
      by_cases e3 : p = r
      · subst e3; simp [e1, hur]; omega
      · simp [e1, e3, hur]
    · by_cases e3 : p = r
      · subst e3; simp [e1, e2]
      · simp [e1, e2, e3]

theorem Step.addAt {h : ℕ} {c c' : Config} (st : Step h c c') (r : V) (e : ℕ) (hr : c' r ≠ 0) :
    Step h (Cup.addAt c r e) (Cup.addAt c' r e) := by
  cases st with
  | mk u v hu hv h1 h2 h3 =>
    have hur : u ≠ r := by
      rintro rfl
      exact hr (by simp [move])
    rw [addAt_move _ _ _ _ _ hur]
    refine Step.mk _ u v hu hv ?_ ?_ ?_
    · simp [Cup.addAt, hur, h1]
    · unfold Cup.addAt; split_ifs <;> omega
    · simp [Cup.addAt, hur, h3]

/-- Lemma 2.3 (the target never moves): if a sequence of moves ends with `r` non-empty, the same sequence is
legal when `r` initially carries `e` extra cups. -/
theorem Reach.addAt {h : ℕ} {c c' : Config} (s : Reach h c c') (r : V) (e : ℕ) (hr : c' r ≠ 0) :
    Reach h (Cup.addAt c r e) (Cup.addAt c' r e) := by
  induction s using Relation.ReflTransGen.head_induction_on with
  | refl => exact Relation.ReflTransGen.refl
  | @head a b st rest ih =>
    refine Relation.ReflTransGen.head (st.addAt r e ?_) ih
    intro hb
    exact hr (Reach.zero_stays rest r hb)

/-! ### Gluing two subtrees under a new root -/

/-- The configuration of a tree whose root carries `r` cups and whose left and right subtrees carry `cA`
and `cB`. -/
def glue (r : ℕ) (cA cB : Config) : Config
  | [] => r
  | false :: q => cA q
  | true :: q => cB q

theorem init_succ (h : ℕ) : init (h + 1) = glue 1 (init h) (init h) := by
  funext p
  match p with
  | [] => simp [init, glue]
  | false :: q => simp [init, glue]
  | true :: q => simp [init, glue]

theorem move_glue_left (r : ℕ) (cA cB : Config) (u v : V) :
    move (glue r cA cB) (false :: u) (false :: v) = glue r (move cA u v) cB := by
  funext p
  match p with
  | [] => simp [move, glue]
  | false :: q => simp [move, glue]
  | true :: q => simp [move, glue]

theorem move_glue_right (r : ℕ) (cA cB : Config) (u v : V) :
    move (glue r cA cB) (true :: u) (true :: v) = glue r cA (move cB u v) := by
  funext p
  match p with
  | [] => simp [move, glue]
  | false :: q => simp [move, glue]
  | true :: q => simp [move, glue]

theorem Reach.glue_left {h : ℕ} {cA cA' : Config} (s : Reach h cA cA') (r : ℕ) (cB : Config) :
    Reach (h + 1) (glue r cA cB) (glue r cA' cB) := by
  induction s with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ st ih =>
    refine Relation.ReflTransGen.tail ih ?_
    cases st with
    | mk u v hu hv h1 h2 h3 =>
      rw [← move_glue_left]
      exact Step.mk _ (false :: u) (false :: v) (by simpa using hu) (by simpa using hv)
        (by simpa [glue] using h1) (by simpa [glue] using h2) (by simpa [glue] using h3)

theorem Reach.glue_right {h : ℕ} {cB cB' : Config} (s : Reach h cB cB') (r : ℕ) (cA : Config) :
    Reach (h + 1) (glue r cA cB) (glue r cA cB') := by
  induction s with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ st ih =>
    refine Relation.ReflTransGen.tail ih ?_
    cases st with
    | mk u v hu hv h1 h2 h3 =>
      rw [← move_glue_right]
      exact Step.mk _ (true :: u) (true :: v) (by simpa using hu) (by simpa using hv)
        (by simpa [glue] using h1) (by simpa [glue] using h2) (by simpa [glue] using h3)

/-- Lemma 2.2 (locality) in the form used: independent play in the two subtrees. -/
theorem Reach.glue {h : ℕ} {cA cA' cB cB' : Config} (sA : Reach h cA cA') (sB : Reach h cB cB') (r : ℕ) :
    Reach (h + 1) (Cup.glue r cA cB) (Cup.glue r cA' cB') :=
  (sA.glue_left r cB).trans' (sB.glue_right r cA')

/-- Replace the value of a configuration at one vertex. -/
def upd (c : Config) (p : V) (n : ℕ) : Config := fun q => if q = p then n else c q

/-- A move from the left subtree to the right subtree, in glued form. -/
theorem move_glue_lr (r : ℕ) (cA cB : Config) (x y : V) :
    move (glue r cA cB) (false :: x) (true :: y) = glue r (upd cA x 0) (upd cB y (cA x + cB y)) := by
  funext p
  match p with
  | [] => simp [move, glue]
  | false :: q => simp [move, glue, upd]
  | true :: q => simp [move, glue, upd]

theorem move_glue_rl (r : ℕ) (cA cB : Config) (x y : V) :
    move (glue r cA cB) (true :: y) (false :: x) = glue r (upd cA x (cB y + cA x)) (upd cB y 0) := by
  funext p
  match p with
  | [] => simp [move, glue]
  | false :: q => simp [move, glue, upd]
  | true :: q => simp [move, glue, upd]

end Cup
