import Mathlib.Data.Nat.Basic

/- A subtree is entered along an ordered edge x y.
   Label the new path x a b c d y. Bits indicate selected vertices.
   Ports 0..6 mean uu, uc, cu, cc, xc, cx, xx. -/
namespace HexTree

abbrev Port := Fin 7
abbrev Turn := Fin 3  -- A, S, R
abbrev Row := Port → Nat

def tag (x y p q : Bool) : Port :=
  if x then (if y then 6 else 4)
  else if y then 5
  else if p then (if q then 3 else 2)
  else if q then 1 else 0

def usable (i : Bool) (s : Port) := !(i && s.val == 6)

inductive Kind where
  | tip
  | one (z : Turn)
  | fork

structure Bits where
  a : Bool
  b : Bool
  c : Bool
  d : Bool

def Bits.weight (v : Bits) : Nat :=
  v.a.toNat + v.b.toNat + v.c.toNat + v.d.toNat

def x (s : Port) := s.val == 4 || s.val == 6
def y (s : Port) := s.val == 5 || s.val == 6

def fstPort (k : Kind) (s : Port) (v : Bits) : Port :=
  match k with
  | .tip => s
  | .one z =>
    if z.val == 0 then tag v.a v.b (x s) v.c
    else if z.val == 1 then tag v.b v.c v.a v.d
    else tag v.c v.d v.b (y s)
  | .fork => tag v.a v.b (x s) v.c

def sndPort (k : Kind) (s : Port) (v : Bits) : Port :=
  match k with
  | .fork => tag v.c v.d v.b (y s)
  | _ => s

-- Check every edge of this cell, and coverage of every vertex
-- except those whose final neighbor is in a child.
def here (k : Kind) (i : Bool) (s : Port) (v : Bits) : Bool :=
  let a := v.a
  let b := v.b
  let c := v.c
  let d := v.d
  let da := x s || a || b
  let db := a || b || c
  let dc := b || c || d
  let dd := c || d || y s
  usable i s &&
  (!(i && ((x s && a) || (a && b) || (b && c) || (c && d) || (d && y s)))) &&
  (a || !(s.val == 0 || s.val == 1)) &&
  (d || !(s.val == 0 || s.val == 2)) &&
  match k with
  | .tip => da && db && dc && dd
  | .one z =>
    if z.val == 0 then dc && dd
    else if z.val == 1 then da && dd
    else da && db
  | .fork => true

inductive Tree where
  | tip
  | one (z : Turn) (t : Tree)
  | fork (l r : Tree)

def Tree.size : Tree → Nat
  | .tip => 1
  | .one _ t => t.size + 1
  | .fork l r => l.size + r.size + 1

-- A choice is one bit per fresh vertex, recursively ordered by cells.
structure Piece where
  Choice : Type
  weight : Choice → Nat
  valid : Bool → Port → Choice → Prop

def dummy : Piece := ⟨Unit, fun _ => 0, fun _ _ _ => True⟩

def addCell (k : Kind) (P Q : Piece) : Piece where
  Choice := Bits × P.Choice × Q.Choice
  weight f := f.1.weight + P.weight f.2.1 + Q.weight f.2.2
  valid i s f :=
    here k i s f.1 = true ∧
    P.valid i (fstPort k s f.1) f.2.1 ∧
    Q.valid i (sndPort k s f.1) f.2.2

def Tree.piece : Tree → Piece
  | .tip => addCell .tip dummy dummy
  | .one z t => addCell (.one z) t.piece dummy
  | .fork l r => addCell .fork l.piece r.piece

def Minimum {α : Type} (valid : α → Prop) (weight : α → Nat) (n : Nat) :=
  (∃ f, valid f ∧ weight f = n) ∧ ∀ f, valid f → n ≤ weight f

def Profile (P : Piece) (i : Bool) (b : Nat) (r : Row) : Prop :=
  ∀ s, usable i s = true → Minimum (P.valid i s) P.weight (b + r s)

def Exact (t : Tree) (i : Bool) (n : Nat) : Prop :=
  Minimum (α := Bool × Bool × t.piece.Choice)
    (fun f => t.piece.valid i (tag f.1 f.2.1 false false) f.2.2)
    (fun f => f.1.toNat + f.2.1.toNat + t.piece.weight f.2.2) n

theorem compatible (k : Kind) (i : Bool) (s : Port) (v : Bits)
    (h : here k i s v = true) :
    usable i (fstPort k s v) = true ∧ usable i (sndPort k s v) = true := by
  rcases v with ⟨a,b,c,d⟩
  cases k with
  | tip => revert i s a b c d; decide +kernel
  | one z => revert i s a b c d z; decide +kernel
  | fork => revert i s a b c d; decide +kernel

def score (k : Kind) (u w : Row) (s : Port) (v : Bits) : Nat :=
  v.weight + u (fstPort k s v) + w (sndPort k s v)

def Local (k : Kind) (i : Bool) (u w : Row) (e : Nat) (r : Row) :=
  ∀ s : Port, usable i s = true →
    (∃ a b c d : Bool, here k i s ⟨a,b,c,d⟩ = true ∧
        score k u w s ⟨a,b,c,d⟩ = e + r s) ∧
    (∀ a b c d : Bool, here k i s ⟨a,b,c,d⟩ = true →
        e + r s ≤ score k u w s ⟨a,b,c,d⟩)

def Finish (i : Bool) (r : Row) (e : Nat) :=
  (∃ a b : Bool, usable i (tag a b false false) = true ∧
    a.toNat + b.toNat + r (tag a b false false) = e) ∧
  (∀ a b : Bool, usable i (tag a b false false) = true →
    e ≤ a.toNat + b.toNat + r (tag a b false false))

theorem combine {k i u w e r} {P Q : Piece} {p q : Nat}
    (h : Local k i u w e r) (hp : Profile P i p u) (hq : Profile Q i q w) :
    Profile (addCell k P Q) i (p + q + e) r := by
  intro s hs
  rcases h s hs with ⟨⟨a,b,c,d,hv,he⟩,lo⟩
  constructor
  · obtain ⟨hu,hw⟩ := compatible _ _ _ _ hv
    obtain ⟨f,hf,ef⟩ := (hp _ hu).1
    obtain ⟨g,hg,eg⟩ := (hq _ hw).1
    refine ⟨(⟨a,b,c,d⟩,f,g),⟨hv,hf,hg⟩,?_⟩
    change Bits.weight ⟨a,b,c,d⟩ + P.weight f + Q.weight g = _
    unfold score at he
    omega
  · rintro ⟨⟨a',b',c',d'⟩,f,g⟩ ⟨hv',hf,hg⟩
    obtain ⟨hu,hw⟩ := compatible _ _ _ _ hv'
    have ef := (hp _ hu).2 _ hf
    have eg := (hq _ hw).2 _ hg
    have he' := lo a' b' c' d' hv'
    change _ ≤ Bits.weight ⟨a',b',c',d'⟩ + P.weight f + Q.weight g
    unfold score at he'
    dsimp only at ef eg
    omega

theorem nonemptyPort (t : Tree) (i : Bool) (s : Port) (f : t.piece.Choice)
    (h : t.piece.valid i s f) : usable i s = true := by
  have step : ∀ k v, here k i s v = true → usable i s = true := by
    intro k v hv
    simp only [here, Bool.and_eq_true] at hv
    exact hv.1.1.1.1
  cases t <;> exact step _ _ h.1

theorem close {t : Tree} {i b r e} (hp : Profile t.piece i b r)
    (h : Finish i r e) : Exact t i (b + e) := by
  constructor
  · obtain ⟨a,c,hu,he⟩ := h.1
    obtain ⟨f,hf,ef⟩ := (hp _ hu).1
    refine ⟨(a,c,f),hf,?_⟩
    change a.toNat + c.toNat + t.piece.weight f = _
    omega
  · rintro ⟨a,c,f⟩ hf
    have hu := nonemptyPort t _ _ _ hf
    have ef := (hp _ hu).2 _ hf
    have he := h.2 a c hu
    dsimp only at ef
    change _ ≤ a.toNat + c.toNat + t.piece.weight f
    omega

end HexTree
