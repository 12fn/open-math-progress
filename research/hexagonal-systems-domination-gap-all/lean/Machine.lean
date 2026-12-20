import Model

namespace HexTree

structure Machine (α : Type) where
  tip : α
  one : Turn → α → α × Nat
  fork : α → α → α × Nat

variable {α β : Type}

def run (m : Machine α) : Tree → α × Nat
  | .tip => (m.tip,0)
  | .one z t =>
    let c := run m t
    let o := m.one z c.1
    (o.1,c.2 + o.2)
  | .fork l r =>
    let c := run m l
    let d := run m r
    let o := m.fork c.1 d.1
    (o.1,c.2 + d.2 + o.2)

def zeroRow : Row := fun _ => 0

theorem dummyOK (i : Bool) : Profile dummy i 0 zeroRow :=
  fun _ _ => ⟨⟨(),trivial,rfl⟩,fun _ _ => Nat.le_refl 0⟩

structure System (α β : Type) where
  raw : Machine α
  compact : Machine β
  row : α → Row
  label : α → β
  finalCost : β → Nat

def System.value (M : System α β) (t : Tree) : Nat :=
  let c := run M.compact t
  c.2 + M.finalCost c.1

def tipOK (M : System α β) (i : Bool) : Prop :=
  M.label M.raw.tip = M.compact.tip ∧ Local .tip i zeroRow zeroRow 0 (M.row M.raw.tip)

def oneOK (M : System α β) (i : Bool) (z : Turn) (a : α) : Prop :=
  let t := M.raw.one z a
  (M.label t.1, t.2) = M.compact.one z (M.label a) ∧
  Local (.one z) i (M.row a) zeroRow t.2 (M.row t.1)

def forkOK (M : System α β) (i : Bool) (a b : α) : Prop :=
  let t := M.raw.fork a b
  (M.label t.1, t.2) = M.compact.fork (M.label a) (M.label b) ∧
  Local .fork i (M.row a) (M.row b) t.2 (M.row t.1)

structure Sound (M : System α β) (i : Bool) : Prop where
  tip : tipOK M i
  one : ∀ z a, oneOK M i z a
  fork : ∀ a b, forkOK M i a b
  finish : ∀ a, Finish i (M.row a) (M.finalCost (M.label a))

theorem profileExact {M : System α β} {i} (h : Sound M i) (t : Tree) :
    Profile t.piece i (run M.raw t).2 (M.row (run M.raw t).1) := by
  induction t with
  | tip => exact combine h.tip.2 (dummyOK _) (dummyOK _)
  | one z t ih =>
    have d := combine (h.one z (run M.raw t).1).2 ih (dummyOK _)
    exact d
  | fork l r hl hr =>
    exact combine (h.fork (run M.raw l).1 (run M.raw r).1).2 hl hr

theorem agree {M : System α β} {i} (h : Sound M i) (t : Tree) :
    run M.compact t = (M.label (run M.raw t).1, (run M.raw t).2) := by
  induction t with
  | tip => simp only [run, h.tip.1]
  | one z t ih =>
    have ho := (h.one z (run M.raw t).1).1
    simp only [run, ih, ← ho]
  | fork l r hl hr =>
    have ho := (h.fork (run M.raw l).1 (run M.raw r).1).1
    simp only [run, hl, hr, ← ho]

theorem exactNumber {M : System α β} {i} (h : Sound M i) (t : Tree) :
    Exact t i (M.value t) := by
  unfold System.value
  rw [agree h]
  exact close (profileExact h t) (h.finish _)

-- Local inequalities for an arbitrary pair of machines.
variable {δ ε : Type}

structure Bounds (G : System α β) (I : System δ ε) (p : β → ε → Nat) : Prop where
  tip : p G.compact.tip I.compact.tip ≤ 1
  one : ∀ z a b,
    7 * (I.compact.one z b).2 + p (G.compact.one z a).1 (I.compact.one z b).1 ≤
    7 * (G.compact.one z a).2 + p a b + 1
  fork : ∀ a b c d,
    7 * (I.compact.fork b d).2 + p (G.compact.fork a c).1 (I.compact.fork b d).1 ≤
    7 * (G.compact.fork a c).2 + p a b + p c d + 1
  finish : ∀ a b, 7 * I.finalCost b + 1 ≤ 7 * G.finalCost a + p a b

variable {G : System α β} {I : System δ ε} {p : β → ε → Nat}

theorem savings (h : Bounds G I p) (t : Tree) :
    7 * (run I.compact t).2 + p (run G.compact t).1 (run I.compact t).1 ≤
    7 * (run G.compact t).2 + t.size := by
  induction t with
  | tip => simpa only [run, Tree.size, Nat.mul_zero, Nat.zero_add] using h.tip
  | one z t ih =>
    have f := h.one z (run G.compact t).1 (run I.compact t).1
    simp only [run, Tree.size]
    omega
  | fork l r hl hr =>
    have f := h.fork (run G.compact l).1 (run I.compact l).1
      (run G.compact r).1 (run I.compact r).1
    simp only [run, Tree.size]
    omega

theorem global (h : Bounds G I p) (t : Tree) :
    7 * I.value t + 1 ≤ 7 * G.value t + t.size := by
  have hh := savings h t
  have hf := h.finish (run G.compact t).1 (run I.compact t).1
  unfold System.value
  dsimp only
  omega

end HexTree
