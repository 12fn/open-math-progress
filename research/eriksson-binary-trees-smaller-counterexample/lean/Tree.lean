import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Tactic.Ring

namespace Eriksson

/-- Four counts in order 00, 01, 10, 11. -/
abbrev V := ℕ × ℕ × ℕ × ℕ

inductive Tree where
  | leaf
  | fork (l r : Tree)
open Eriksson.Tree

def Word : Tree → Type
  | leaf => Bool
  | fork l r => Bool × Word l × Word r

def root : (t : Tree) → Word t → Bool
  | leaf, s => s
  | fork _ _, s => s.1

def edges : Tree → ℕ
  | leaf => 0
  | fork l r => edges l + edges r + 2

def edge (p c : Bool) : V :=
  match p, c with
  | false, false => (1,0,0,0)
  | false, true => (0,1,0,0)
  | true, false => (0,0,1,0)
  | true, true => (0,0,0,1)

def col : (t : Tree) → Word t → V
  | leaf, _ => (0,0,0,0)
  | fork l r, (s,a,b) =>
      edge s (root l a) + edge s (root r b) + col l a + col r b

def internals : (t : Tree) → Word t → ℕ
  | leaf, _ => 0
  | fork l r, (s,a,b) => s.toNat + internals l a + internals r b

def tips : (t : Tree) → Word t → ℕ
  | leaf, s => s.toNat
  | fork l r, (_,a,b) => tips l a + tips r b

def total (a : V) := a.1 + a.2.1 + a.2.2.1 + a.2.2.2

theorem counts (t : Tree) (w : Word t) :
    total (col t w) = edges t ∧
    (col t w).2.2.1 + (col t w).2.2.2 = 2 * internals t w ∧
    (col t w).2.1 + (col t w).2.2.2 + (root t w).toNat = internals t w + tips t w := by
  induction t with
  | leaf => simp [total, col, edges, root, internals, tips]
  | fork l r il ir =>
    obtain ⟨s,a,b⟩ := w
    specialize il a
    specialize ir b
    unfold total at *
    rw [show root (fork l r) (s,a,b) = s from rfl]
    cases s <;> cases hl : root l a <;> cases hr : root r b <;>
      simp [col, edges, internals, tips, hl, hr, edge] at * <;> omega

def solid (s : Bool) : (t : Tree) → Word t
  | leaf => s
  | fork l r => (s,solid s l,solid s r)

@[simp] theorem root_solid (s : Bool) (t : Tree) : root t (solid s t) = s := by
  cases t <;> rfl

@[simp] theorem col_zero (t : Tree) : col t (solid false t) = (edges t,0,0,0) := by
  induction t with
  | leaf => rfl
  | fork l r il ir =>
    simp [solid, col, il, ir, edges, edge, Prod.mk_add_mk]
    omega

theorem noRise (t : Tree) (w : Word t) (h : (col t w).2.1 = 0)
    (hz : root t w = false) : internals t w = 0 ∧ tips t w = 0 := by
  induction t with
  | leaf => simp [root] at hz; simp [tips, internals, hz]
  | fork l r il ir =>
    obtain ⟨s,a,b⟩ := w
    simp [root] at hz
    subst s
    cases hl : root l a <;> cases hr : root r b <;>
      simp [col, hl, hr, edge] at h
    simp [tips, internals, (il a h.1 hl), (ir b h.2 hr)]

theorem children {l r : Tree} {s : Bool} {a : Word l} {b : Word r}
    (h : (col (fork l r) (s,a,b)).2.1 = 0) :
    (col l a).2.1 = 0 ∧ (col r b).2.1 = 0 := by
  simp only [col, Prod.snd_add, Prod.fst_add] at h
  omega

def perfect : ℕ → Tree
  | 0 => leaf
  | n+1 => fork (perfect n) (perfect n)

theorem deep (n : ℕ) (w : Word (perfect n)) (h : (col (perfect n) w).2.1 = 0)
    (hk : internals (perfect n) w < n) : tips (perfect n) w = 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨s,a,b⟩ := w
    cases s with
    | false => exact (noRise _ _ h rfl).2
    | true =>
      obtain ⟨ha,hb⟩ := children h
      simp only [perfect, internals, Bool.toNat_true] at hk
      exact Nat.add_eq_zero_iff.mpr ⟨ih a ha (by omega), ih b hb (by omega)⟩

/-- If a leaf is reached with at most n internal ones, it costs at least
j internal ones in addition to the number of reached leaves. -/
def Delay (t : Tree) (n j : ℕ) : Prop :=
  ∀ w : Word t, (col t w).2.1 = 0 → internals t w ≤ n →
    tips t w = 0 ∨ tips t w + j ≤ internals t w

theorem delayPerfect {h n : ℕ} (hn : n < h) (j : ℕ) : Delay (perfect h) n j :=
  fun w hx hk => Or.inl (deep h w hx (by omega))

theorem delayLeaf {t : Tree} {n : ℕ} (ht : Delay t n 0) : Delay (fork leaf t) n 0 := by
  rintro ⟨s,a,b⟩ hx hk
  cases s with
  | false => exact Or.inl (noRise _ _ hx rfl).2
  | true =>
    simp only [internals, Bool.toNat_true, tips] at hk ⊢
    have h := ht b (children hx).2 (by omega)
    have ha : a.toNat ≤ 1 := by cases a <;> decide
    omega

theorem delayBranch {t : Tree} {n j h : ℕ} (hn : n < h) (ht : Delay t n j) :
    Delay (fork (perfect h) t) n (j+1) := by
  rintro ⟨s,a,b⟩ hx hk
  cases s with
  | false => exact Or.inl (noRise _ _ hx rfl).2
  | true =>
    simp only [internals, Bool.toNat_true, tips] at hk ⊢
    have h₁ := deep h a (children hx).1 (by omega)
    have h₂ := ht b (children hx).2 (by omega)
    omega

def chain (side : Tree) (tail : Tree) : ℕ → Tree
  | 0 => tail
  | n+1 => fork side (chain side tail n)

def middle (h n : ℕ) : Tree :=
  chain (perfect h) (chain leaf (perfect h) n) n

theorem delayMiddle {h n : ℕ} (hn : n < h) (j : ℕ) : Delay (middle h j) n j := by
  have ht : Delay (chain leaf (perfect h) j) n 0 := by
    induction j with
    | zero => exact delayPerfect hn 0
    | succ _ ih => exact delayLeaf ih
  suffices ∀ i, Delay (chain (perfect h) (chain leaf (perfect h) j) i) n i from this j
  intro i
  induction i with
  | zero => exact ht
  | succ _ ih => exact delayBranch hn ih

def handle (t : Tree) := fork leaf (fork leaf t)

/-- Equality in c ≤ 3y for small columns is possible only for y = 0 or 1.
Here c is the 11 count, y the 10 count, and x the 01 count. -/
def Slope (a : V) (d : ℕ) :=
  a.2.1 = 0 → a.2.2.1 + a.2.2.2 ≤ 4 * (d-1) →
    a.2.2.2 ≤ 3 * a.2.2.1 ∧ (a.2.2.2 = 3 * a.2.2.1 → a.2.2.1 ≤ 1)

/-- At the endpoint there is one extra possible value of y. -/
theorem boundary {d q : ℕ} (hd : 3 ≤ d) (hq : q ≤ d) {t : Tree}
    (ht : Delay t (2*q-2) (d-1)) (w : Word (handle t)) :
    let a := col (handle t) w
    a.2.1 = 0 → a.2.2.1 + a.2.2.2 ≤ 4*q →
      a.2.2.2 ≤ 3*a.2.2.1 ∧ (a.2.2.2 = 3*a.2.2.1 → a.2.2.1 ≤ 1 ∨ a.2.2.1 = d) := by
  dsimp only
  intro hx hsize
  obtain ⟨_,hk,hl⟩ := counts (handle t) w
  have small : internals (handle t) w ≤ 2*q := by omega
  suffices h : internals (handle t) w = 0 ∨
      ((root (handle t) w).toNat = 1 ∧
        (tips (handle t) w ≤ 1 ∨
          (2 ≤ internals (handle t) w ∧ tips (handle t) w ≤ 2) ∨
          tips (handle t) w + d ≤ internals (handle t) w + 1)) by omega
  clear hk hl hsize
  obtain ⟨s,a,r,b,c⟩ := w
  cases s with
  | false => exact Or.inl (noRise _ _ hx rfl).1
  | true =>
    refine Or.inr ⟨rfl, ?_⟩
    have ha : a.toNat ≤ 1 := by cases a <;> decide
    have hb : b.toNat ≤ 1 := by cases b <;> decide
    cases r with
    | false =>
      have hz := (noRise _ _ (children hx).2 rfl).2
      left
      change a.toNat + tips (fork leaf t) (false,b,c) ≤ 1
      omega
    | true =>
      simp only [handle, internals, tips, Bool.toNat_true] at small ⊢
      have hc := ht c (children (children hx).2).2 (by omega)
      omega

theorem slopeHandle {d : ℕ} (hd : 3 ≤ d) {t : Tree}
    (ht : Delay t (2*d-4) (d-1)) (w : Word (handle t)) :
    Slope (col (handle t) w) d := by
  intro hx hsize
  rw [show 2*d-4 = 2*(d-1)-2 by omega] at ht
  have h := boundary hd (q:=d-1) (by omega) ht w hx hsize
  omega

/-- Start with w on the tail. Label the spine by ones, with side word a. -/
def along (s t : Tree) (a : Word s) (w : Word t) : (i : ℕ) → Word (chain s t i)
  | 0 => w
  | i+1 => (true, a, along s t a w i)

theorem alongStats {s t : Tree} {a : Word s} {w : Word t}
    (ha : (col s a).2.1 = 0) (hw : (col t w).2.1 = 0) (i : ℕ) :
    let v := along s t a w i
    (col (chain s t i) v).2.1 = 0 ∧
    internals (chain s t i) v = i * (1 + internals s a) + internals t w ∧
    tips (chain s t i) v = i * tips s a + tips t w := by
  induction i with
  | zero => simpa [along, chain]
  | succ i ih =>
    have no01 (b : Bool) : (edge true b).2.1 = 0 := by cases b <;> rfl
    obtain ⟨h₁,h₂,h₃⟩ := ih
    simp only [along, chain, col, Prod.snd_add, Prod.fst_add, no01, ha,
      h₁, internals, Bool.toNat_true, tips, h₂, h₃, Nat.add_mul, Nat.one_mul]
    exact ⟨trivial, by omega⟩

theorem zeroStats (t : Tree) : internals t (solid false t) = 0 ∧ tips t (solid false t) = 0 :=
  noRise _ _ (by simp) (by simp)

/-- The 19-vertex tree. -/
def smallTree := handle (perfect 3)

/-- The family for all d ≥ 3. -/
def family (d : ℕ) := handle (middle (2*d) (d-1))

def HasB (t : Tree) (d : ℕ) :=
  ∃ w : Word t, (col t w).2 = (0,d,3*d)

theorem smallB : HasB smallTree 3 := by
  let w : Word smallTree := (true,false,true,false,true,solid true (perfect 2),solid false (perfect 2))
  exact ⟨w,rfl⟩

theorem familyB (d : ℕ) (hd : 3 ≤ d) : HasB (family d) d := by
  let p := perfect (2*d)
  let j := d-1
  let u := along leaf p true (solid false p) j
  let v := along p (chain leaf p j) (solid false p) u j
  let w : Word (family d) := (true,true,true,true,v)
  have zu := alongStats (s:=leaf) (a:=true) (t:=p) (w:=solid false p) rfl (by simp) j
  have zv := alongStats (s:=p) (a:=solid false p) (t:=chain leaf p j) (w:=u)
    (by simp) zu.1 j
  have vv : (col (middle (2*d) (d-1)) v).2.1 = 0 ∧
      internals (middle (2*d) (d-1)) v = 2*j ∧ tips (middle (2*d) (d-1)) v = j := by
    refine ⟨zv.1, ?_, ?_⟩
    · change internals (chain p (chain leaf p j) j) v = 2*j
      rw [zv.2.1, (zeroStats p).1, zu.2.1, (zeroStats p).1]
      simp [internals]; omega
    · change tips (chain p (chain leaf p j) j) v = j
      rw [zv.2.2, (zeroStats p).2, zu.2.2, (zeroStats p).2]
      simp [tips]
  have hx : (col (family d) w).2.1 = 0 := by
    have no01 (b : Bool) : (edge true b).2.1 = 0 := by cases b <;> rfl
    simp only [family, handle, w, col, Prod.snd_add, Prod.fst_add, no01, vv.1, Nat.zero_add]
  have hk : internals (family d) w = 2*d := by
    simp only [family, handle, w, internals, Bool.toNat_true, vv.2.1]
    unfold j; omega
  have hl : tips (family d) w = d+1 := by
    simp only [family, handle, w, tips, Bool.toNat_true, vv.2.2]
    unfold j; omega
  have hr : (root (family d) w).toNat = 1 := rfl
  have h := counts (family d) w
  exact ⟨w,Prod.ext hx (Prod.ext (by simp only; omega) (by simp only; omega))⟩

theorem hasA (t : Tree) : ∃ w : Word (handle t), (col (handle t) w).2 = (0,1,3) := by
  refine ⟨(true,true,true,true,solid false t), ?_⟩
  simp only [handle, col, root_solid, col_zero]
  rfl
end Eriksson
