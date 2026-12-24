import Mathlib

/-!
# Switching checkerboards in one direction

A Lean 4 / Mathlib version of results of the draft paper *Switching checkerboards in one
direction: landscapes without pits*, on Conjecture 1 of D. Ellison, B. Jouve and L. Stone,
*Switching checkerboards*, arXiv:2212.07706v1.

Words used below, with the names in this file:

* a (0,1)-matrix with `p` rows and `q` columns: `ZeroOne p q`;
* one positive switch (`0 1 / 1 0` becomes `1 0 / 0 1`): `PositiveSwitch A B`;
* `A → A'`, reachable by positive switches: `Reach A A'`;
* the difference `A' - A`: `diff A A'`;
* the landscape: `height M x` for the cell `x`, a partial sum of `M` in the grid, `0` outside;
* condition (i), no negative height: `CondI M`; in the words of the authors: `CondIAuthors M`
  (`condIAuthors_iff` says how the two are related);
* cells that share an edge: `Neighbour`; connected sets of cells: `Connected`;
* no pits: `NoPits M`; condition (ii): `CondII M` (`condII_iff_noPits`: the same thing).

Main results: `theorem1`, `theorem1_authors`, `conjecture1If`, `theorem2a`,
`not_conjecture1OnlyIf`, `not_conjecture1OnlyIfFixedClass`, `corollary3`, `corollary4_negative`,
`condI_of_reach`.

The main theorem is `theorem1`: conditions (i) and (ii) are sufficient, for every size.  We found
no earlier proof of it.

Known before: the "only if" half is false.  This is due to Tony Newton, in three deposits on
Zenodo: 10.5281/zenodo.24486283 (24 November 2026, for fixed row and column sums),
10.5281/zenodo.24802353 (3 December 2026) and 10.5281/zenodo.24805177 (4 December 2026), the last
two with a 4 × 5 example over all row and column sums.  The two exceptional pairs of the 4 × 4
ring (`corollary4_negative`) are also Newton's.  The last abstract has "a constructive three-row
theorem" (compare `corollary3`) and says: "General hole-free sufficiency remains open."
`theorem1` answers this.  Our versions of the known facts were found without knowledge of these
deposits, and we have read only the abstracts.  The matrix `M45` is not Newton's: there the
minimum is five switches, and here four are always enough.  For fixed row and column sums the
refutation is also in the Lean version of the source by Google DeepMind.

Rows, columns and cells are numbered from `0` here, and from `1` in the paper.
-/

open Relation Finset

namespace Checkerboards

variable {p q : ℕ}

/-! ## 1. Definitions -/

/-- A `p × q` matrix with entries `0` and `1`. -/
abbrev ZeroOne (p q : ℕ) := Matrix (Fin p) (Fin q) (Fin 2)

/-- Put `1 0 / 0 1` into the rows `i, j` and the columns `k, l`; keep all other entries. -/
def switchAt (A : ZeroOne p q) (i j : Fin p) (k l : Fin q) : ZeroOne p q := fun a b =>
  if (a = i ∧ b = k) ∨ (a = j ∧ b = l) then 1
  else if (a = i ∧ b = l) ∨ (a = j ∧ b = k) then 0
  else A a b

/-- One positive switch: rows `i < j`, columns `k < l`, and the submatrix `0 1 / 1 0`
becomes `1 0 / 0 1`. -/
def PositiveSwitch (A B : ZeroOne p q) : Prop :=
  ∃ (i j : Fin p) (k l : Fin q), i < j ∧ k < l ∧
    A i k = 0 ∧ A i l = 1 ∧ A j k = 1 ∧ A j l = 0 ∧ B = switchAt A i j k l

/-- `A → A'`: some sequence of positive switches, possibly empty, leads from `A` to `A'`. -/
def Reach : ZeroOne p q → ZeroOne p q → Prop := ReflTransGen PositiveSwitch

/-- The difference `A' - A`, an integer matrix with entries `-1, 0, 1`. -/
def diff (A A' : ZeroOne p q) : Matrix (Fin p) (Fin q) ℤ := fun i k =>
  (((A' i k : Fin 2) : ℕ) : ℤ) - (((A i k : Fin 2) : ℕ) : ℤ)

/-- All row sums and all column sums of `M` are zero.  For `M = A' - A` this says that `A` and
`A'` have the same row sums and the same column sums. -/
def ZeroMargins (M : Matrix (Fin p) (Fin q) ℤ) : Prop :=
  (∀ i, ∑ k, M i k = 0) ∧ (∀ k, ∑ i, M i k = 0)

/-- The cells of the plane.  The cell `(i, k)` lies between the rows `i, i+1` and the columns
`k, k+1` (rows and columns are numbered from `0`). -/
abbrev Cell := ℤ × ℤ

/-- The `(p-1)(q-1)` cells of the grid. -/
def InGrid (p q : ℕ) (x : Cell) : Prop :=
  0 ≤ x.1 ∧ x.1 + 1 < p ∧ 0 ≤ x.2 ∧ x.2 + 1 < q

instance (p q : ℕ) (x : Cell) : Decidable (InGrid p q x) := by unfold InGrid; infer_instance

/-- The landscape: the height of the cell `(i, k)` of the grid is the partial sum of `M` over
the rows `≤ i` and the columns `≤ k`.  All other cells of the plane have height `0`. -/
def height (M : Matrix (Fin p) (Fin q) ℤ) (x : Cell) : ℤ :=
  if InGrid p q x then
    ∑ a : Fin p, ∑ b : Fin q, if ((a : ℕ) : ℤ) ≤ x.1 ∧ ((b : ℕ) : ℤ) ≤ x.2 then M a b else 0
  else 0

/-- Two cells are neighbours if they share an edge. -/
def Neighbour (x y : Cell) : Prop :=
  (x.1 = y.1 ∧ (y.2 = x.2 + 1 ∨ x.2 = y.2 + 1)) ∨
  (x.2 = y.2 ∧ (y.1 = x.1 + 1 ∨ x.1 = y.1 + 1))

/-- One can walk from `x` to `y` inside the set `S`, from neighbour to neighbour. -/
def Joined (S : Set Cell) : Cell → Cell → Prop :=
  ReflTransGen fun a b => a ∈ S ∧ b ∈ S ∧ Neighbour a b

/-- A set of cells is connected if one can walk in it between any two of its cells. -/
def Connected (S : Set Cell) : Prop := ∀ x ∈ S, ∀ y ∈ S, Joined S x y

/-- Condition (i): no height is negative. -/
def CondI (M : Matrix (Fin p) (Fin q) ℤ) : Prop := ∀ x, 0 ≤ height M x

/-- No pits: for every `L ≥ 0` the set of all cells of the plane with height `≤ L` is
connected ("rain water runs off everywhere"). -/
def NoPits (M : Matrix (Fin p) (Fin q) ℤ) : Prop :=
  ∀ L : ℤ, 0 ≤ L → Connected {x | height M x ≤ L}

/-- Condition (ii), close to the words of the authors: for all `L ≥ 1`, each connected component
of the set of the cells with height `≥ L` is simply connected.  For a connected set of cells,
"simply connected" is expressed by: the set of all cells of the plane outside it is
connected. -/
def CondII (M : Matrix (Fin p) (Fin q) ℤ) : Prop :=
  ∀ L : ℤ, 1 ≤ L → ∀ x : Cell, L ≤ height M x →
    Connected {y | ¬ Joined {z | L ≤ height M z} x y}

/-- `A → A'` for **all** pairs of (0,1)-matrices with the difference `A' - A = M`. -/
def AlwaysReach (M : Matrix (Fin p) (Fin q) ℤ) : Prop :=
  ∀ A A' : ZeroOne p q, diff A A' = M → Reach A A'

/-! ## 2. The 4 × 5 example

That there is an example of this size was known (Tony Newton, 2026); the matrix here is another one. -/

/-- The difference `M` of the 4 × 5 example. -/
def M45 : Matrix (Fin 4) (Fin 5) ℤ :=
  !![ 0,  1,  0,  0, -1;
      1, -1, -1,  1,  0;
     -1,  1,  1, -1,  0;
      0, -1,  0,  0,  1]

/-- The 256 starts of the 4 × 5 example. -/
def start45 (a b c d e f g h : Fin 2) : ZeroOne 4 5 :=
  !![a, 0, b, c, 1;
     0, 1, 1, 0, d;
     1, 0, 0, 1, e;
     f, 1, g, h, 0]

/-- The 256 targets of the 4 × 5 example. -/
def target45 (a b c d e f g h : Fin 2) : ZeroOne 4 5 :=
  !![a, 1, b, c, 0;
     1, 0, 0, 1, d;
     0, 1, 1, 0, e;
     f, 0, g, h, 1]

theorem eq_start45 (A A' : ZeroOne 4 5) (h : diff A A' = M45) :
    A = start45 (A 0 0) (A 0 2) (A 0 3) (A 1 4) (A 2 4) (A 3 0) (A 3 2) (A 3 3) ∧
    A' = target45 (A 0 0) (A 0 2) (A 0 3) (A 1 4) (A 2 4) (A 3 0) (A 3 2) (A 3 3) := by
  have key : ∀ i k, ((A' i k : ℕ) : ℤ) - ((A i k : ℕ) : ℤ) = M45 i k := fun i k =>
    congrFun (congrFun h i) k
  have one : ∀ i k, M45 i k = 1 → A i k = 0 ∧ A' i k = 1 := by
    intro i k e; have := key i k; rw [e] at this; constructor <;> apply Fin.ext <;> simp <;> omega
  have neg : ∀ i k, M45 i k = -1 → A i k = 1 ∧ A' i k = 0 := by
    intro i k e; have := key i k; rw [e] at this; constructor <;> apply Fin.ext <;> simp <;> omega
  have zer : ∀ i k, M45 i k = 0 → A' i k = A i k := by
    intro i k e; have := key i k; rw [e] at this; apply Fin.ext; omega
  constructor
  · funext i k
    fin_cases i <;> fin_cases k <;>
      first | rfl | exact (one _ _ (by rfl)).1 | exact (neg _ _ (by rfl)).1
  · funext i k
    fin_cases i <;> fin_cases k <;>
      first | exact zer _ _ (by rfl) | exact (one _ _ (by rfl)).2 | exact (neg _ _ (by rfl)).2

/-- One switch, given by its rows and columns, and the test whether it is possible. -/
def canSwitch (A : ZeroOne p q) (s : Fin p × Fin p × Fin q × Fin q) : Prop :=
  s.1 < s.2.1 ∧ s.2.2.1 < s.2.2.2 ∧ A s.1 s.2.2.1 = 0 ∧ A s.1 s.2.2.2 = 1 ∧
    A s.2.1 s.2.2.1 = 1 ∧ A s.2.1 s.2.2.2 = 0

instance (A : ZeroOne p q) (s) : Decidable (canSwitch A s) := by
  unfold canSwitch; infer_instance

/-- The switches of a list, one after the other, are possible and lead from `A` to `B`. -/
def Leads (B : ZeroOne p q) : ZeroOne p q → List (Fin p × Fin p × Fin q × Fin q) → Prop
  | A, [] => ∀ i k, A i k = B i k
  | A, s :: l => canSwitch A s ∧ Leads B (switchAt A s.1 s.2.1 s.2.2.1 s.2.2.2) l

instance decLeads (B : ZeroOne p q) : ∀ A l, Decidable (Leads B A l)
  | A, [] => @Nat.decidableForallFin _ _ fun _ => @Nat.decidableForallFin _ _ fun _ =>
      instDecidableEqFin _ _ _
  | A, s :: l => by
      have := decLeads B (switchAt A s.1 s.2.1 s.2.2.1 s.2.2.2) l
      unfold Leads; infer_instance

theorem Leads.reach {B : ZeroOne p q} : ∀ {l A}, Leads B A l → Reach A B
  | [], A, h => by
      have : A = B := funext fun i => funext fun k => h i k
      rw [this]; exact .refl
  | s :: l, A, h => by
      obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, h'⟩ := h
      exact .head ⟨_, _, _, _, h1, h2, h3, h4, h5, h6, rfl⟩ (Leads.reach h')

/-- The four switches (rows and columns from `0`).  The first one is always the same; the order
of the other three (top, mid, bot) depends on the entries `d = a₂₅` and `e = a₃₅`. -/
def order45 (d e : Fin 2) : List (Fin 4 × Fin 4 × Fin 5 × Fin 5) :=
  let first := (1, 2, 0, 2)
  let top := (0, 1, 1, 4)
  let mid := (1, 2, 3, 4)
  let bot := (2, 3, 1, 4)
  first :: (if d = 0 then (if e = 0 then [top, mid, bot] else [bot, top, mid])
    else (if e = 0 then [mid, top, bot] else [bot, mid, top]))

set_option maxRecDepth 100000 in
theorem leads45 : ∀ d e a b c f g h : Fin 2,
    Leads (target45 a b c d e f g h) (start45 a b c d e f g h) (order45 d e) := by
  decide +kernel

/-- **Theorem 2(a), first part.**  `A → A'` for all (0,1)-matrices with `A' - A = M45`. -/
theorem alwaysReach_M45 : AlwaysReach M45 := by
  intro A A' h
  obtain ⟨h1, h2⟩ := eq_start45 A A' h
  rw [h1, h2]
  exact (leads45 _ _ _ _ _ _ _ _).reach

/-! ## 3. Condition (i) is necessary -/

theorem height_add (M N : Matrix (Fin p) (Fin q) ℤ) (x : Cell) :
    height (M + N) x = height M x + height N x := by
  unfold height
  split_ifs
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> simp
  · rfl

theorem diff_trans (A B C : ZeroOne p q) : diff A C = diff A B + diff B C := by
  funext i k; simp only [diff, Matrix.add_apply]; ring

theorem diff_self (A : ZeroOne p q) : diff A A = 0 := by
  funext i k; simp [diff]

theorem height_zero (x : Cell) : height (0 : Matrix (Fin p) (Fin q) ℤ) x = 0 := by
  unfold height; split_ifs <;> simp

theorem diff_switch {A B : ZeroOne p q} {i j : Fin p} {k l : Fin q} (hij : i < j) (hkl : k < l)
    (h1 : A i k = 0) (h2 : A i l = 1) (h3 : A j k = 1) (h4 : A j l = 0)
    (hB : B = switchAt A i j k l) (a : Fin p) (b : Fin q) :
    diff A B a b = ((if a = i then 1 else 0) - (if a = j then 1 else 0)) *
      ((if b = k then 1 else 0) - (if b = l then 1 else 0)) := by
  have e1 := hij.ne
  have e2 := hkl.ne
  subst hB
  unfold diff switchAt
  by_cases ha : a = i
  · subst ha
    by_cases hb : b = k
    · subst hb; simp [h1, e1, e2]
    · by_cases hb' : b = l
      · subst hb'; simp [h2, e1, e2.symm]
      · simp [hb, hb']
  · by_cases ha' : a = j
    · subst ha'
      by_cases hb : b = k
      · subst hb; simp [h3, e1.symm, e2]
      · by_cases hb' : b = l
        · subst hb'; simp [h4, e1.symm, e2.symm]
        · simp [hb, hb']
    · simp [ha, ha']

/-- A switch lowers the landscape by one on a rectangle of cells, and nowhere else.  In
particular the difference made by a switch has no negative height. -/
theorem condI_switch {A B : ZeroOne p q} (h : PositiveSwitch A B) : CondI (diff A B) := by
  obtain ⟨i, j, k, l, hij, hkl, h1, h2, h3, h4, hB⟩ := h
  intro x
  unfold height
  split_ifs with hx
  · have : ∀ (a : Fin p) (b : Fin q), (if ((a : ℕ) : ℤ) ≤ x.1 ∧ ((b : ℕ) : ℤ) ≤ x.2 then diff A B a b else 0) =
        ((if a = i then (if ((i : ℕ) : ℤ) ≤ x.1 then 1 else 0) else 0) -
          (if a = j then (if ((j : ℕ) : ℤ) ≤ x.1 then 1 else 0) else 0)) *
        ((if b = k then (if ((k : ℕ) : ℤ) ≤ x.2 then 1 else 0) else 0) -
          (if b = l then (if ((l : ℕ) : ℤ) ≤ x.2 then 1 else 0) else 0)) := by
      intro a b
      rw [diff_switch hij hkl h1 h2 h3 h4 hB]
      by_cases ha : ((a : ℕ) : ℤ) ≤ x.1 <;> by_cases hb : ((b : ℕ) : ℤ) ≤ x.2 <;>
        by_cases a1 : a = i <;> by_cases a2 : a = j <;> by_cases b1 : b = k <;>
        by_cases b2 : b = l <;> simp_all <;> split_ifs <;> first | rfl | omega
    simp_rw [this, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_sub_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have hij' : (i : ℕ) < j := hij
    have hkl' : (k : ℕ) < l := hkl
    apply mul_nonneg <;> split_ifs <;> omega
  · exact le_rfl

/-- **Condition (i) is necessary**, for every size: if `A → A'`, then no height of the
landscape of `A' - A` is negative. -/
theorem condI_of_reach {A A' : ZeroOne p q} (h : Reach A A') : CondI (diff A A') := by
  induction h with
  | refl => intro x; rw [diff_self, height_zero]
  | tail _ h2 ih =>
      intro x
      rw [diff_trans _ _ _, height_add]
      exact add_nonneg (ih x) (condI_switch h2 x)

/-! ## 4. The conjecture and the refuted half -/

/-- Conjecture 1 of Ellison, Jouve and Stone (arXiv:2212.07706v1), for all sizes and all
differences `M` with entries `-1, 0, 1` and zero row and column sums. -/
def Conjecture1 : Prop :=
  ∀ (p q : ℕ) (M : Matrix (Fin p) (Fin q) ℤ), (∀ i k, M i k = -1 ∨ M i k = 0 ∨ M i k = 1) →
    ZeroMargins M → (AlwaysReach M ↔ CondI M ∧ CondII M)

/-- The "only if" half of Conjecture 1. -/
def Conjecture1OnlyIf : Prop :=
  ∀ (p q : ℕ) (M : Matrix (Fin p) (Fin q) ℤ), (∀ i k, M i k = -1 ∨ M i k = 0 ∨ M i k = 1) →
    ZeroMargins M → AlwaysReach M → CondI M ∧ CondII M

/-- The "if" half of Conjecture 1. -/
def Conjecture1If : Prop :=
  ∀ (p q : ℕ) (M : Matrix (Fin p) (Fin q) ℤ), (∀ i k, M i k = -1 ∨ M i k = 0 ∨ M i k = 1) →
    ZeroMargins M → CondI M ∧ CondII M → AlwaysReach M

/-- A cell of height `≤ L` whose four neighbours are higher than `L` is a pit. -/
theorem not_noPits_of_pit {M : Matrix (Fin p) (Fin q) ℤ} (L : ℤ) (hL : 0 ≤ L) (i k : ℤ)
    (h0 : height M (i, k) ≤ L) (h1 : L < height M (i, k + 1)) (h2 : L < height M (i, k - 1))
    (h3 : L < height M (i + 1, k)) (h4 : L < height M (i - 1, k)) : ¬ NoPits M := by
  intro h
  have out : height M (-1, k) ≤ L := by simp [height, InGrid, hL]
  have hi : 0 ≤ i := by
    by_contra hi
    have : height M (i, k + 1) = 0 := by simp [height, InGrid, hi]
    omega
  have key : ∀ y, Joined {x | height M x ≤ L} (i, k) y → y = (i, k) := by
    intro y hy
    induction hy with
    | refl => rfl
    | @tail b c _ hs ih =>
        exfalso
        obtain ⟨-, hc, hn⟩ := hs
        obtain ⟨c1, c2⟩ := c
        subst ih
        simp only [Set.mem_ofPred_eq] at hc
        rcases hn with ⟨e1, e2 | e2⟩ | ⟨e1, e2 | e2⟩ <;> simp only at e1 e2
        · subst e1 e2; omega
        · obtain rfl : c2 = k - 1 := by omega
          subst e1; omega
        · subst e1 e2; omega
        · obtain rfl : c1 = i - 1 := by omega
          subst e1; omega
  have := key _ (h L hL _ h0 _ out)
  simp only [Prod.mk.injEq] at this
  omega

theorem zeroMargins_M45 : ZeroMargins M45 := by constructor <;> decide

theorem entries_M45 : ∀ i k, M45 i k = -1 ∨ M45 i k = 0 ∨ M45 i k = 1 := by
  intro i k; fin_cases i <;> fin_cases k <;> decide

theorem condI_M45 : CondI M45 := by
  rintro ⟨i, k⟩
  by_cases h : InGrid 4 5 (i, k)
  · obtain ⟨h1, h2, h3, h4⟩ := h
    simp only [Nat.cast_ofNat] at h1 h2 h3 h4
    have : i ≤ 2 := by omega
    have : k ≤ 3 := by omega
    interval_cases i <;> interval_cases k <;> decide
  · simp [height, h]

/-- The cell in the third column of the middle row is a pit. -/
theorem not_noPits_M45 : ¬ NoPits M45 :=
  not_noPits_of_pit 0 le_rfl 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Condition (ii) fails for the 4 × 5 example. -/
theorem not_condII_M45 : ¬ CondII M45 := by
  intro h
  have st : ∀ x y : Cell, 1 ≤ height M45 x → 1 ≤ height M45 y → Neighbour x y →
      Joined {z | 1 ≤ height M45 z} x y := fun x y hx hy hn => .single ⟨hx, hy, hn⟩
  have a1 := st (0, 2) (0, 1) (by decide) (by decide) (by simp [Neighbour])
  have a2 := st (0, 1) (1, 1) (by decide) (by decide) (by simp [Neighbour])
  have a3 := st (0, 2) (0, 3) (by decide) (by decide) (by simp [Neighbour])
  have a4 := st (0, 3) (1, 3) (by decide) (by decide) (by simp [Neighbour])
  have a5 := st (1, 3) (2, 3) (by decide) (by decide) (by simp [Neighbour])
  have a6 := st (2, 3) (2, 2) (by decide) (by decide) (by simp [Neighbour])
  have n0 : ∀ y : Cell, height M45 y = 0 → ¬ Joined {z | 1 ≤ height M45 z} (0, 2) y := by
    intro y hy hj
    rcases Relation.ReflTransGen.cases_tail hj with e | ⟨c, -, hc⟩
    · subst e; revert hy; decide
    · have := hc.2.1
      simp only [Set.mem_ofPred_eq] at this; omega
  have con := h 1 le_rfl (0, 2) (by decide) (1, 2) (n0 _ (by decide)) (-1, 0) (n0 _ (by decide))
  have key : ∀ y, Joined {y | ¬ Joined {z | 1 ≤ height M45 z} (0, 2) y} (1, 2) y →
      y = (1, 2) := by
    intro y hy
    induction hy with
    | refl => rfl
    | @tail b c _ hs ih =>
        exfalso
        obtain ⟨-, hc, hn⟩ := hs
        obtain ⟨c1, c2⟩ := c
        subst ih
        apply hc
        rcases hn with ⟨e1, e2 | e2⟩ | ⟨e1, e2 | e2⟩ <;> simp only at e1 e2
        · subst e1 e2; exact a3.trans a4
        · obtain rfl : c2 = 1 := by omega
          subst e1; exact a1.trans a2
        · subst e1 e2; exact ((a3.trans a4).trans a5).trans a6
        · obtain rfl : c1 = 0 := by omega
          subst e1; exact .refl
  simpa using key _ con

/-- **Theorem 2(a).**  The 4 × 5 difference `M45` has zero row and column sums, satisfies (i),
violates (ii), and still `A → A'` for all pairs with `A' - A = M45`.  That there is an example of
this size was known before: Tony Newton, 2026. -/
theorem theorem2a : ZeroMargins M45 ∧ CondI M45 ∧ ¬ CondII M45 ∧ ¬ NoPits M45 ∧
    AlwaysReach M45 :=
  ⟨zeroMargins_M45, condI_M45, not_condII_M45, not_noPits_M45, alwaysReach_M45⟩

/-- **The "only if" half of Conjecture 1 is false.**  Known before: Tony Newton, 2026. -/
theorem not_conjecture1OnlyIf : ¬ Conjecture1OnlyIf := fun h =>
  not_condII_M45 (h 4 5 M45 entries_M45 zeroMargins_M45 alwaysReach_M45).2

/-- **Conjecture 1 is false as stated.**  Known before: Tony Newton, 2026. -/
theorem not_conjecture1 : ¬ Conjecture1 := fun h =>
  not_condII_M45 ((h 4 5 M45 entries_M45 zeroMargins_M45).1 alwaysReach_M45).2

/-! ## 5. The two exceptional 4 × 4 pairs

Known before: by Tony Newton (2026) exactly 254 of the 256 pairs of this ring are reachable. -/

/-- Example 3 of the authors. -/
def A₀ : ZeroOne 4 4 := !![0, 0, 0, 1; 1, 1, 0, 1; 1, 0, 1, 1; 1, 0, 0, 0]
def A₀' : ZeroOne 4 4 := !![1, 0, 0, 0; 1, 0, 1, 1; 1, 1, 0, 1; 0, 0, 0, 1]
/-- The second pair: exchange `0` and `1`, and exchange the two matrices. -/
def A₁ : ZeroOne 4 4 := !![0, 1, 1, 1; 0, 1, 0, 0; 0, 0, 1, 0; 1, 1, 1, 0]
def A₁' : ZeroOne 4 4 := !![1, 1, 1, 0; 0, 0, 1, 0; 0, 1, 0, 0; 0, 1, 1, 1]

/-- The common difference of the two pairs: the landscape is `111/101/111`. -/
def M44 : Matrix (Fin 4) (Fin 4) ℤ := !![1, 0, 0, -1; 0, -1, 1, 0; 0, 1, -1, 0; -1, 0, 0, 1]

theorem diff_A₀ : diff A₀ A₀' = M44 := by decide
theorem diff_A₁ : diff A₁ A₁' = M44 := by decide

/-- In `A₀` and in `A₁` only one switch is possible: rows 1, 4 and columns 1, 4. -/
theorem only_switch_A₀ : ∀ i j k l, canSwitch A₀ (i, j, k, l) ↔ (i, j, k, l) = (0, 3, 0, 3) := by
  decide +kernel
theorem only_switch_A₁ : ∀ i j k l, canSwitch A₁ (i, j, k, l) ↔ (i, j, k, l) = (0, 3, 0, 3) := by
  decide +kernel

theorem condI_M44 : CondI M44 := by
  rintro ⟨i, k⟩
  by_cases h : InGrid 4 4 (i, k)
  · obtain ⟨h1, h2, h3, h4⟩ := h
    simp only [Nat.cast_ofNat] at h1 h2 h3 h4
    have : i ≤ 2 := by omega
    have : k ≤ 2 := by omega
    interval_cases i <;> interval_cases k <;> decide
  · simp [height, h]

/-- The cell in the centre is a pit. -/
theorem not_noPits_M44 : ¬ NoPits M44 :=
  not_noPits_of_pit 0 le_rfl 1 1 (by decide) (by decide) (by decide) (by decide) (by decide)

/-- After this switch the height of the cell in the centre is `-1`. -/
theorem centre_A₀ : height (diff (switchAt A₀ 0 3 0 3) A₀') (1, 1) = -1 := by decide
theorem centre_A₁ : height (diff (switchAt A₁ 0 3 0 3) A₁') (1, 1) = -1 := by decide

theorem not_reach_of_only_switch {A A' : ZeroOne p q} {s : Fin p × Fin p × Fin q × Fin q}
    (hne : A ≠ A') (h : ∀ i j k l, canSwitch A (i, j, k, l) → (i, j, k, l) = s) (x : Cell)
    (hx : height (diff (switchAt A s.1 s.2.1 s.2.2.1 s.2.2.2) A') x < 0) : ¬ Reach A A' := by
  intro hr
  rcases ReflTransGen.cases_head hr with e | ⟨B, ⟨i, j, k, l, h1, h2, h3, h4, h5, h6, hB⟩, hr'⟩
  · exact hne e
  · have e := h i j k l ⟨h1, h2, h3, h4, h5, h6⟩
    subst e
    have := condI_of_reach hr' x
    rw [hB] at this
    exact absurd hx (not_lt.mpr this)

/-- **Corollary 4, negative part** (known before: Tony Newton, 2026).  For both pairs condition (i) holds, but `A → A'` fails. -/
theorem corollary4_negative :
    (CondI (diff A₀ A₀') ∧ ¬ Reach A₀ A₀') ∧ (CondI (diff A₁ A₁') ∧ ¬ Reach A₁ A₁') := by
  refine ⟨⟨by rw [diff_A₀]; exact condI_M44, ?_⟩, ⟨by rw [diff_A₁]; exact condI_M44, ?_⟩⟩
  · exact not_reach_of_only_switch (by decide) (fun i j k l => (only_switch_A₀ i j k l).1)
      (1, 1) (by rw [centre_A₀]; norm_num)
  · exact not_reach_of_only_switch (by decide) (fun i j k l => (only_switch_A₁ i j k l).1)
      (1, 1) (by rw [centre_A₁]; norm_num)

/-! ## 6. Tools for the plane -/

section Plane

/-- `bd f` at the vertex `(i, k)`: the heights of the cells NW and SE minus those of NE and SW. -/
def bd (f : ℤ → ℤ → ℤ) (i k : ℤ) : ℤ := f (i - 1) (k - 1) + f i k - f (i - 1) k - f i (k - 1)

theorem const_line {β : Type*} (g : ℤ → β) (h : ∀ k, g (k + 1) = g k) (k l : ℤ) : g k = g l := by
  have : ∀ k, g k = g 0 := by
    intro k
    induction k using Int.induction_on with
    | zero => rfl
    | succ n ih => rw [h, ih]
    | pred n ih => rw [← ih, ← h (-(n : ℤ) - 1)]; congr 1; ring
  rw [this k, this l]

theorem antideriv (g : ℤ → ℤ) : ∃ G : ℤ → ℤ, ∀ n, G (n + 1) - G n = g n := by
  refine ⟨fun n => (∑ m ∈ Finset.range n.toNat, g m) -
    ∑ m ∈ Finset.range (-n).toNat, g (-(m : ℤ) - 1), fun n => ?_⟩
  rcases lt_or_ge n 0 with h | h
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -(m : ℤ) - 1 := ⟨(-n - 1).toNat, by omega⟩
    have e1 : (-(m : ℤ) - 1 + 1).toNat = 0 := by omega
    have e2 : (-(m : ℤ) - 1).toNat = 0 := by omega
    have e3 : (-(-(m : ℤ) - 1 + 1)).toNat = m := by omega
    have e4 : (-(-(m : ℤ) - 1)).toNat = m + 1 := by omega
    simp only [e1, e2, e3, e4, Finset.sum_range_succ]
    ring
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (m : ℤ) := ⟨n.toNat, by omega⟩
    have e1 : ((m : ℤ) + 1).toNat = m + 1 := by omega
    have e2 : (m : ℤ).toNat = m := by omega
    have e3 : (-((m : ℤ) + 1)).toNat = 0 := by omega
    have e4 : (-(m : ℤ)).toNat = 0 := by omega
    simp only [e1, e2, e3, e4, Finset.sum_range_succ]
    ring

/-- Prescribed differences between neighbouring cells, which add up to zero around every vertex,
come from a function on the cells.  This replaces all arguments with closed curves. -/
theorem potential (H V : ℤ → ℤ → ℤ)
    (h : ∀ i k, H (i - 1) (k - 1) + V (i - 1) k - V (i - 1) (k - 1) - H i (k - 1) = 0) :
    ∃ f : ℤ → ℤ → ℤ, (∀ i k, f i (k + 1) - f i k = H i k) ∧
      (∀ i k, f (i + 1) k - f i k = V i k) := by
  obtain ⟨G, hG⟩ := antideriv fun i => V i 0
  choose K hK using fun i => antideriv (H i)
  refine ⟨fun i k => G i + (K i k - K i 0), fun i k => ?_, fun i k => ?_⟩
  · have := hK i k
    simp only; omega
  · have := const_line (fun k => G (i + 1) + (K (i + 1) k - K (i + 1) 0) -
      (G i + (K i k - K i 0)) - V i k) (fun k => by
        have h1 := h (i + 1) (k + 1)
        have h2 := hK i k
        have h3 := hK (i + 1) k
        simp only [add_sub_cancel_right] at h1
        omega) k 0
    have h4 := hG i
    simp only at this ⊢
    omega

theorem Neighbour.symm {x y : Cell} (h : Neighbour x y) : Neighbour y x := by
  unfold Neighbour at *; omega

theorem Joined.symm {S : Set Cell} {x y : Cell} (h : Joined S x y) : Joined S y x := by
  induction h with
  | refl => exact .refl
  | tail _ h2 ih => exact .head ⟨h2.2.1, h2.1, h2.2.2.symm⟩ ih

theorem Joined.mono {S S' : Set Cell} (hS : S ⊆ S') {x y : Cell} (h : Joined S x y) :
    Joined S' x y := by
  induction h with
  | refl => exact .refl
  | tail _ h2 ih => exact ih.tail ⟨hS h2.1, hS h2.2.1, h2.2.2⟩

theorem joined_line {S : Set Cell} (g : ℤ → Cell) (h : ∀ k, g k ∈ S)
    (hn : ∀ k, Neighbour (g k) (g (k + 1))) (k l : ℤ) : Joined S (g k) (g l) := by
  have : ∀ k, Joined S (g 0) (g k) := by
    intro k
    induction k using Int.induction_on with
    | zero => exact .refl
    | succ n ih => exact ih.tail ⟨h _, h _, hn _⟩
    | pred n ih =>
        have := hn (-(n : ℤ) - 1)
        rw [sub_add_cancel] at this
        exact ih.tail ⟨h _, h _, this.symm⟩
  exact (this k).symm.trans (this l)

/-- All cells outside the grid are joined outside the grid. -/
theorem outside_joined (p q : ℕ) (x : Cell) (hx : ¬ InGrid p q x) :
    Joined {z | ¬ InGrid p q z} x (-1, -1) := by
  obtain ⟨i, k⟩ := x
  have col : ∀ k k' : ℤ, Joined {z | ¬ InGrid p q z} (-1, k) (-1, k') :=
    joined_line (fun k => ((-1 : ℤ), k)) (fun k => by simp [InGrid])
      (fun k => by simp [Neighbour])
  have row : ∀ i i' : ℤ, Joined {z | ¬ InGrid p q z} (i, -1) (i', -1) :=
    joined_line (fun i => (i, (-1 : ℤ))) (fun k => by simp [InGrid])
      (fun k => by simp [Neighbour])
  by_cases h : 0 ≤ i ∧ i + 1 < p
  · have : Joined {z | ¬ InGrid p q z} (i, k) (-1, k) :=
      joined_line (fun i => (i, k)) (fun j => by
        simp only [InGrid, Set.mem_ofPred_eq] at hx ⊢; omega) (fun k => by simp [Neighbour]) i (-1)
    exact this.trans (col _ _)
  · have : Joined {z | ¬ InGrid p q z} (i, k) (i, -1) :=
      joined_line (fun k => (i, k)) (fun j => by
        simp only [InGrid, Set.mem_ofPred_eq] at hx ⊢; omega) (fun k => by simp [Neighbour]) k (-1)
    exact this.trans (row _ _)

/-- The cells of the grid as a finite set. -/
noncomputable def gridF (p q : ℕ) : Finset Cell :=
  ((Finset.Icc (0 : ℤ) p) ×ˢ (Finset.Icc (0 : ℤ) q)).filter (InGrid p q)

theorem mem_gridF {p q : ℕ} {x : Cell} : x ∈ gridF p q ↔ InGrid p q x := by
  simp only [gridF, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, InGrid]
  omega

/-- Water runs off to the outside from every cell (a form of "no pits"). -/
def Drains (T : ℤ → ℤ → ℤ) : Prop :=
  ∀ L : ℤ, 0 ≤ L → ∀ x : Cell, T x.1 x.2 ≤ L → Joined {z | T z.1 z.2 ≤ L} x (-1, -1)

/-- If there are no pits, then there is no nonempty set of cells of the grid all of whose
neighbours outside the set are higher. -/
theorem no_basin {p q : ℕ} {T : ℤ → ℤ → ℤ} (h0 : ∀ i k, 0 ≤ T i k) (hT : Drains T)
    (U : Set Cell) (hU : ∀ x ∈ U, InGrid p q x)
    (hb : ∀ x ∈ U, ∀ y, y ∉ U → Neighbour x y → T x.1 x.2 < T y.1 y.2) : ∀ x, x ∉ U := by
  classical
  intro x hx
  obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image ((gridF p q).filter (· ∈ U))
    (fun z => T z.1 z.2) ⟨x, by simp [mem_gridF, hU x hx, hx]⟩
  simp only [Finset.mem_filter, mem_gridF, and_imp] at hm hmin
  have key : ∀ y, Joined {z | T z.1 z.2 ≤ T m.1 m.2} m y → y ∈ U := by
    intro y hy
    induction hy with
    | refl => exact hm.2
    | @tail b c _ hs ih =>
        by_contra hc
        have h1 := hb b ih c hc hs.2.2
        have h2 := hmin b (hU b ih) ih
        have h3 := hs.2.1
        simp only [Set.mem_ofPred_eq] at h3
        omega
  have := hU _ (key _ (hT _ (h0 _ _) m le_rfl))
  simp [InGrid] at this

/-- In a finite set where every element has a successor there is a nonempty subset in which every
element has exactly one successor and exactly one predecessor (take a minimal subset). -/
theorem chordless {α : Type*} [DecidableEq α] (R : α → α → Prop) (X : Finset α)
    (hne : X.Nonempty) (h : ∀ a ∈ X, ∃ b ∈ X, R a b) :
    ∃ S ⊆ X, S.Nonempty ∧ (∀ a ∈ S, ∃ b ∈ S, R a b) ∧
      (∀ a ∈ S, ∀ b ∈ S, ∀ b' ∈ S, R a b → R a b' → b = b') ∧
      (∀ b ∈ S, ∃ a ∈ S, R a b) ∧
      (∀ a ∈ S, ∀ a' ∈ S, ∀ b ∈ S, R a b → R a' b → a = a') := by
  classical
  obtain ⟨S, hS, hmin⟩ := Finset.exists_min_image
    (X.powerset.filter fun S => S.Nonempty ∧ ∀ a ∈ S, ∃ b ∈ S, R a b) Finset.card
    ⟨X, by simp [hne]; exact h⟩
  simp only [Finset.mem_filter, Finset.mem_powerset, and_imp] at hS hmin
  obtain ⟨hSX, hSne, hsucc⟩ := hS
  have im : ∀ σ : α → α, (∀ a ∈ S, σ a ∈ S ∧ R a (σ a)) → S.image σ = S := by
    intro σ hσ
    have sub : S.image σ ⊆ S := by
      intro b hb
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
      exact (hσ a ha).1
    refine Finset.eq_of_subset_of_card_le sub (hmin _ (sub.trans hSX) (hSne.image σ) ?_)
    intro b hb
    exact ⟨σ b, Finset.mem_image_of_mem σ (sub hb), (hσ b (sub hb)).2⟩
  have inj : ∀ σ : α → α, (∀ a ∈ S, σ a ∈ S ∧ R a (σ a)) → Set.InjOn σ S := by
    intro σ hσ
    exact Finset.card_image_iff.mp (by rw [im σ hσ])
  have hex : ∀ a, ∃ b, a ∈ S → b ∈ S ∧ R a b := by
    intro a
    by_cases ha : a ∈ S
    · obtain ⟨b, hb⟩ := hsucc a ha; exact ⟨b, fun _ => hb⟩
    · exact ⟨a, fun h => absurd h ha⟩
  choose σ hσ using hex
  have uniq : ∀ a ∈ S, ∀ b ∈ S, R a b → b = σ a := by
    intro a ha b hb hab
    by_contra hne'
    have hσ' : ∀ c ∈ S, Function.update σ a b c ∈ S ∧ R c (Function.update σ a b c) := by
      intro c hc
      by_cases e : c = a
      · subst e; simp [hb, hab]
      · simpa [Function.update_of_ne e] using hσ c hc
    have : σ a ∈ S.image (Function.update σ a b) := by rw [im _ hσ']; exact (hσ a ha).1
    obtain ⟨c, hc, e⟩ := Finset.mem_image.mp this
    by_cases e' : c = a
    · subst e'; simp at e; exact hne' e
    · rw [Function.update_of_ne e'] at e
      exact e' (inj σ hσ hc ha e)
  refine ⟨S, hSX, hSne, hsucc, ?_, ?_, ?_⟩
  · intro a ha b hb b' hb' h1 h2
    rw [uniq a ha b hb h1, uniq a ha b' hb' h2]
  · intro b hb
    rw [← im σ hσ] at hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    exact ⟨a, ha, (hσ a ha).2⟩
  · intro a ha a' ha' b hb h1 h2
    exact inj σ hσ ha ha' ((uniq a ha b hb h1).symm.trans (uniq a' ha' b hb h2))

/-! ## 7. Finding a region -/

/-- The four directions of an arc. -/
inductive Dir | E | N | W | S
  deriving DecidableEq

/-- An arc: a vertex where it starts, and a direction. -/
abbrev Arc := (ℤ × ℤ) × Dir

/-- The end of an arc. -/
def Arc.head : Arc → ℤ × ℤ
  | ((i, k), .E) => (i, k + 1)
  | ((i, k), .N) => (i - 1, k)
  | ((i, k), .W) => (i, k - 1)
  | ((i, k), .S) => (i + 1, k)

/-- The cell on the left of the arc is higher than the cell on its right. -/
def Uphill (T : ℤ → ℤ → ℤ) : Arc → Prop
  | ((i, k), .E) => T i k < T (i - 1) k
  | ((i, k), .N) => T (i - 1) k < T (i - 1) (k - 1)
  | ((i, k), .W) => T (i - 1) (k - 1) < T i (k - 1)
  | ((i, k), .S) => T i (k - 1) < T i k

def Dir.hor : Dir → Prop
  | .E => True
  | .N => False
  | .W => True
  | .S => False

/-- The value `a` at a vertex allows to arrive in direction `d` and to leave in direction `d'`:
either straight on, or with a good turn. -/
def Turn (a : ℤ) (d d' : Dir) : Prop := d' = d ∨ (d.hor ∧ a = 0) ∨ (¬ d.hor ∧ a = 1)

/-- `b` can follow `a`. -/
def Follows (A : ℤ → ℤ → ℤ) (a b : Arc) : Prop :=
  b.1 = a.head ∧ Turn (A b.1.1 b.1.2) a.2 b.2

/-- The rule of the walk: every arc can be continued. -/
theorem exists_follow {T A : ℤ → ℤ → ℤ} (hA : ∀ i k, A i k = 0 ∨ A i k = 1)
    (hAT : ∀ i k, A i k + bd T i k = 0 ∨ A i k + bd T i k = 1) (a : Arc) (ha : Uphill T a) :
    ∃ b, Uphill T b ∧ Follows A a b := by
  obtain ⟨⟨i, k⟩, d⟩ := a
  have key : ∀ j l, (Arc.head ((i, k), d)) = (j, l) →
      (∃ d', Uphill T ((j, l), d') ∧ Turn (A j l) d d') → ∃ b, Uphill T b ∧
        Follows A ((i, k), d) b := by
    intro j l e ⟨d', h1, h2⟩
    exact ⟨((j, l), d'), h1, e.symm, h2⟩
  have aux : ∀ j l, ((Uphill T ((j, l), .E) ∧ Turn (A j l) d .E) ∨
      (Uphill T ((j, l), .N) ∧ Turn (A j l) d .N) ∨ (Uphill T ((j, l), .W) ∧ Turn (A j l) d .W) ∨
      (Uphill T ((j, l), .S) ∧ Turn (A j l) d .S)) →
      ∃ d', Uphill T ((j, l), d') ∧ Turn (A j l) d d' := by
    rintro j l (h | h | h | h) <;> exact ⟨_, h⟩
  cases d
  · refine key i (k + 1) rfl (aux _ _ ?_)
    have h1 := hA i (k + 1); have h2 := hAT i (k + 1)
    simp only [Uphill, Turn, Dir.hor, bd, add_sub_cancel_right] at *
    simp only [reduceCtorEq, true_and, false_or, not_true_eq_false, false_and, or_false, true_or,
      and_true]
    omega
  · refine key (i - 1) k rfl (aux _ _ ?_)
    have h1 := hA (i - 1) k; have h2 := hAT (i - 1) k
    simp only [Uphill, Turn, Dir.hor, bd] at *
    simp only [reduceCtorEq, true_and, false_or, not_false_eq_true, false_and, true_or, and_true]
    omega
  · refine key i (k - 1) rfl (aux _ _ ?_)
    have h1 := hA i (k - 1); have h2 := hAT i (k - 1)
    simp only [Uphill, Turn, Dir.hor, bd] at *
    simp only [reduceCtorEq, true_and, false_or, not_true_eq_false, false_and, or_false, true_or,
      and_true]
    omega
  · refine key (i + 1) k rfl (aux _ _ ?_)
    have h1 := hA (i + 1) k; have h2 := hAT (i + 1) k
    simp only [Uphill, Turn, Dir.hor, bd, add_sub_cancel_right] at *
    simp only [reduceCtorEq, true_and, false_or, not_false_eq_true, false_and, true_or, and_true]
    omega

/-- Two different arcs that arrive at the same vertex can exchange their continuations in at
least one of the two ways. -/
theorem exchange {T A : ℤ → ℤ → ℤ} (hA : ∀ i k, A i k = 0 ∨ A i k = 1)
    (hAT : ∀ i k, A i k + bd T i k = 0 ∨ A i k + bd T i k = 1) {a a' b b' : Arc}
    (ha : Uphill T a) (ha' : Uphill T a') (hb : Uphill T b) (hb' : Uphill T b')
    (h : Follows A a b) (h' : Follows A a' b') (hh : a.head = a'.head) (hne : a ≠ a') :
    Follows A a b' ∨ Follows A a' b := by
  obtain ⟨⟨j, l⟩, o⟩ := b
  obtain ⟨⟨j', l'⟩, o'⟩ := b'
  obtain ⟨e, t⟩ := h
  obtain ⟨e', t'⟩ := h'
  simp only at e e' t t'
  have ee : (j', l') = (j, l) := by rw [e, e', hh]
  simp only [Prod.mk.injEq] at ee
  obtain ⟨rfl, rfl⟩ := ee
  suffices Turn (A j' l') a.2 o' ∨ Turn (A j' l') a'.2 o from
    this.imp (fun t => ⟨e, t⟩) (fun t => ⟨e', t⟩)
  have h1 := hA j' l'
  have h2 := hAT j' l'
  obtain ⟨⟨i, k⟩, d⟩ := a
  obtain ⟨⟨i', k'⟩, d'⟩ := a'
  cases d <;> cases d' <;> simp only [Arc.head, Prod.mk.injEq] at e e' <;>
    obtain ⟨e1, e2⟩ := e <;> obtain ⟨e3, e4⟩ := e'
  all_goals first
    | (exfalso; apply hne; simp only [Prod.mk.injEq, and_true]; omega)
    | (rcases h1 with h1 | h1 <;> simp [Turn, Dir.hor, h1]; done)
    | skip
  · obtain rfl : k = l' - 1 := by omega
    obtain rfl : k' = l' + 1 := by omega
    subst e1; subst e3
    cases o <;> cases o' <;> simp [Turn, Dir.hor, Uphill, bd] at * <;> omega
  · obtain rfl : i = j' + 1 := by omega
    obtain rfl : i' = j' - 1 := by omega
    subst e2; subst e4
    cases o <;> cases o' <;> simp [Turn, Dir.hor, Uphill, bd] at * <;> omega
  · obtain rfl : k = l' + 1 := by omega
    obtain rfl : k' = l' - 1 := by omega
    subst e1; subst e3
    cases o <;> cases o' <;> simp [Turn, Dir.hor, Uphill, bd] at * <;> omega
  · obtain rfl : i = j' - 1 := by omega
    obtain rfl : i' = j' + 1 := by omega
    subst e2; subst e4
    cases o <;> cases o' <;> simp [Turn, Dir.hor, Uphill, bd] at * <;> omega

end Plane
section Plane2

/-- The indicator function of a finite set of cells. -/
def ind (D : Finset Cell) (i k : ℤ) : ℤ := if (i, k) ∈ D then 1 else 0

/-- The cells with height `≥ 1` lie in the grid. -/
def Supp (p q : ℕ) (T : ℤ → ℤ → ℤ) : Prop := ∀ i k, ¬ InGrid p q (i, k) → T i k = 0

/-- The counting at one vertex: as many arcs of the walk leave as arrive. -/
theorem vertex_balance {iE iN iW iS oE oN oW oS a : ℤ}
    (c1 : iE = 0 ∨ iE = 1) (c2 : iN = 0 ∨ iN = 1) (c3 : iW = 0 ∨ iW = 1) (c4 : iS = 0 ∨ iS = 1)
    (b1 : oE = 0 ∨ oE = 1) (b2 : oN = 0 ∨ oN = 1) (b3 : oW = 0 ∨ oW = 1) (b4 : oS = 0 ∨ oS = 1)
    (d1 : iE + iN + iW + iS ≤ 1) (d2 : oE + oN + oW + oS ≤ 1)
    (e1 : iE = 1 → oE = 1 ∨ (a = 0 ∧ (oN = 1 ∨ oW = 1 ∨ oS = 1)))
    (e2 : iN = 1 → oN = 1 ∨ (a = 1 ∧ (oE = 1 ∨ oW = 1 ∨ oS = 1)))
    (e3 : iW = 1 → oW = 1 ∨ (a = 0 ∧ (oE = 1 ∨ oN = 1 ∨ oS = 1)))
    (e4 : iS = 1 → oS = 1 ∨ (a = 1 ∧ (oE = 1 ∨ oN = 1 ∨ oW = 1)))
    (g1 : oE = 1 → iE = 1 ∨ iN = 1 ∨ iW = 1 ∨ iS = 1)
    (g2 : oN = 1 → iE = 1 ∨ iN = 1 ∨ iW = 1 ∨ iS = 1)
    (g3 : oW = 1 → iE = 1 ∨ iN = 1 ∨ iW = 1 ∨ iS = 1)
    (g4 : oS = 1 → iE = 1 ∨ iN = 1 ∨ iW = 1 ∨ iS = 1) :
    iE + iN + iW + iS = oE + oN + oW + oS := by
  rcases c1 with rfl | rfl <;> rcases c2 with rfl | rfl <;> rcases c3 with rfl | rfl <;>
    rcases c4 with rfl | rfl <;> rcases b1 with rfl | rfl <;> rcases b2 with rfl | rfl <;>
    rcases b3 with rfl | rfl <;> rcases b4 with rfl | rfl <;>
    first | rfl | (exfalso; revert d1 d2; decide) | simp at e1 e2 e3 e4 g1 g2 g3 g4

/-- At every vertex the level set `f ≥ 1` has a corner only where the walk makes a good turn. -/
theorem vertex_binary {iE iN iW iS oE oN oW oS a w x y z w' x' y' z' : ℤ} (ha : a = 0 ∨ a = 1)
    (c1 : iE = 0 ∨ iE = 1) (c2 : iN = 0 ∨ iN = 1) (c3 : iW = 0 ∨ iW = 1) (c4 : iS = 0 ∨ iS = 1)
    (b1 : oE = 0 ∨ oE = 1) (b2 : oN = 0 ∨ oN = 1) (b3 : oW = 0 ∨ oW = 1) (b4 : oS = 0 ∨ oS = 1)
    (d1 : iE + iN + iW + iS ≤ 1)
    (d2 : iE + iN + iW + iS = oE + oN + oW + oS)
    (e1 : iE = 1 → oE = 1 ∨ (a = 0 ∧ (oN = 1 ∨ oW = 1 ∨ oS = 1)))
    (e2 : iN = 1 → oN = 1 ∨ (a = 1 ∧ (oE = 1 ∨ oW = 1 ∨ oS = 1)))
    (e3 : iW = 1 → oW = 1 ∨ (a = 0 ∧ (oE = 1 ∨ oN = 1 ∨ oS = 1)))
    (e4 : iS = 1 → oS = 1 ∨ (a = 1 ∧ (oE = 1 ∨ oN = 1 ∨ oW = 1)))
    (g1 : x - w = iS - oN) (g2 : z - y = oS - iN) (g3 : y - w = oW - iE) (g4 : z - x = iW - oE)
    (j1 : (w' = 1 ∧ 1 ≤ w) ∨ (w' = 0 ∧ w ≤ 0)) (j2 : (x' = 1 ∧ 1 ≤ x) ∨ (x' = 0 ∧ x ≤ 0))
    (j3 : (y' = 1 ∧ 1 ≤ y) ∨ (y' = 0 ∧ y ≤ 0)) (j4 : (z' = 1 ∧ 1 ≤ z) ∨ (z' = 0 ∧ z ≤ 0)) :
    a + (w' + z' - x' - y') = 0 ∨ a + (w' + z' - x' - y') = 1 := by
  obtain rfl : x = w + (iS - oN) := by omega
  obtain rfl : y = w + (oW - iE) := by omega
  obtain rfl : z = w + (iS - oN) + (iW - oE) := by omega
  rcases c1 with rfl | rfl <;> rcases c2 with rfl | rfl <;> rcases c3 with rfl | rfl <;>
    rcases c4 with rfl | rfl <;> rcases b1 with rfl | rfl <;> rcases b2 with rfl | rfl <;>
    rcases b3 with rfl | rfl <;> rcases b4 with rfl | rfl <;>
    first
    | (exfalso; revert d1 d2; decide)
    | (exfalso; revert g2; clear * -; omega)
    | (rcases ha with rfl | rfl <;> simp at e1 e2 e3 e4 <;> omega)

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 1000000 in
/-- **Finding a region.**  A landscape without pits that is not flat has a nonempty region `D`
that can be lowered by one: at the border of `D` the inner cell is higher than the outer cell,
and `A + bd D` is again a (0,1)-matrix. -/
theorem find_region {p q : ℕ} {T A : ℤ → ℤ → ℤ} (hA : ∀ i k, A i k = 0 ∨ A i k = 1)
    (hAT : ∀ i k, A i k + bd T i k = 0 ∨ A i k + bd T i k = 1) (h0 : ∀ i k, 0 ≤ T i k)
    (hs : Supp p q T) (hT : Drains T) (hne : ∃ i k, T i k ≠ 0) :
    ∃ D : Finset Cell, D.Nonempty ∧ (∀ x ∈ D, InGrid p q x) ∧ (∀ x ∈ D, 1 ≤ T x.1 x.2) ∧
      (∀ x ∈ D, ∀ y, y ∉ D → Neighbour x y → T y.1 y.2 < T x.1 x.2) ∧
      ∀ i k, A i k + bd (ind D) i k = 0 ∨ A i k + bd (ind D) i k = 1 := by
  classical
  have hs' : ∀ i k, T i k ≠ 0 → 0 ≤ i ∧ i + 1 < p ∧ 0 ≤ k ∧ k + 1 < q := by
    intro i k h
    by_contra h'
    exact h (hs i k h')
  -- the finite set of all arcs
  let X : Finset Arc := ((Finset.Icc (0 : ℤ) p ×ˢ Finset.Icc (0 : ℤ) q) ×ˢ
    ({.E, .N, .W, .S} : Finset Dir)).filter (Uphill T)
  have hX : ∀ a, a ∈ X ↔ Uphill T a := by
    rintro ⟨⟨i, k⟩, d⟩
    simp only [X, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_insert,
      Finset.mem_singleton, and_iff_right_iff_imp]
    intro h
    refine ⟨?_, by cases d <;> simp⟩
    cases d <;> simp only [Uphill] at h
    · have := hs' (i - 1) k (by have := h0 i k; omega); omega
    · have := hs' (i - 1) (k - 1) (by have := h0 (i - 1) k; omega); omega
    · have := hs' i (k - 1) (by have := h0 (i - 1) (k - 1); omega); omega
    · have := hs' i k (by have := h0 i (k - 1); omega); omega
  have hXne : X.Nonempty := by
    by_contra hX0
    have hno : ∀ a, ¬ Uphill T a := fun a ha => hX0 ⟨a, (hX a).mpr ha⟩
    obtain ⟨i, k, h⟩ := hne
    have hstep : ∀ m, T i (m + 1) = T i m := by
      intro m
      have h1 := hno ((i, m + 1), .S)
      have h2 := hno ((i + 1, m + 1), .N)
      simp only [Uphill, add_sub_cancel_right] at h1 h2
      omega
    rw [const_line (T i) hstep k (-1)] at h
    exact h (hs i (-1) (by simp [InGrid]))
  obtain ⟨S, hSX, hSne, hsucc, usucc, hpred, upred⟩ := chordless (Follows A) X hXne (by
    intro a ha
    obtain ⟨b, hb, hf⟩ := exists_follow hA hAT a ((hX a).mp ha)
    exact ⟨b, (hX b).mpr hb, hf⟩)
  have hup : ∀ a ∈ S, Uphill T a := fun a ha => (hX a).mp (hSX ha)
  -- at every vertex at most one arc of `S` arrives and at most one leaves
  have uin : ∀ a ∈ S, ∀ a' ∈ S, a.head = a'.head → a = a' := by
    intro a ha a' ha' hh
    by_contra hn
    obtain ⟨b, hb, hf⟩ := hsucc a ha
    obtain ⟨b', hb', hf'⟩ := hsucc a' ha'
    rcases exchange hA hAT (hup a ha) (hup a' ha') (hup b hb) (hup b' hb') hf hf' hh hn with h | h
    · exact hn (upred a ha a' ha' b' hb' h hf')
    · exact hn (upred a ha a' ha' b hb hf h)
  have uout : ∀ b ∈ S, ∀ b' ∈ S, b.1 = b'.1 → b = b' := by
    intro b hb b' hb' hh
    obtain ⟨a, ha, hf⟩ := hpred b hb
    obtain ⟨a', ha', hf'⟩ := hpred b' hb'
    have : a = a' := uin a ha a' ha' (by rw [← hf.1, ← hf'.1, hh])
    subst this
    exact usucc a ha b hb b' hb' hf hf'
  obtain ⟨χ, χ01, χmem⟩ : ∃ χ : Arc → ℤ, (∀ a, χ a = 0 ∨ χ a = 1) ∧ ∀ a, χ a = 1 ↔ a ∈ S :=
    ⟨fun a => if a ∈ S then 1 else 0, fun a => by by_cases h : a ∈ S <;> simp [h],
      fun a => by by_cases h : a ∈ S <;> simp [h]⟩
  -- what happens at a vertex
  have fgen : ∀ i k d j l, χ ((i, k), d) = 1 → Arc.head ((i, k), d) = (j, l) →
      ∃ d', χ ((j, l), d') = 1 ∧ Turn (A j l) d d' := by
    intro i k d j l h e
    obtain ⟨⟨⟨j', l'⟩, d'⟩, hb, hf1, hf2⟩ := hsucc _ ((χmem _).mp h)
    rw [e] at hf1
    simp only [Prod.mk.injEq] at hf1
    obtain ⟨rfl, rfl⟩ := hf1
    exact ⟨d', (χmem _).mpr hb, hf2⟩
  have fE : ∀ i k, χ ((i, k - 1), .E) = 1 → χ ((i, k), .E) = 1 ∨
      (A i k = 0 ∧ (χ ((i, k), .N) = 1 ∨ χ ((i, k), .W) = 1 ∨ χ ((i, k), .S) = 1)) := by
    intro i k h
    obtain ⟨d', h1, h2⟩ := fgen _ _ _ i k h (by simp [Arc.head])
    clear * - h1 h2
    cases d' <;> simp only [Turn, Dir.hor, reduceCtorEq, false_or, true_and, false_and, or_false,
      not_true_eq_false, not_false_eq_true] at h2 <;> simp only [h1, true_or, or_true, and_true] <;>
      exact Or.inr h2
  have fN : ∀ i k, χ ((i + 1, k), .N) = 1 → χ ((i, k), .N) = 1 ∨
      (A i k = 1 ∧ (χ ((i, k), .E) = 1 ∨ χ ((i, k), .W) = 1 ∨ χ ((i, k), .S) = 1)) := by
    intro i k h
    obtain ⟨d', h1, h2⟩ := fgen _ _ _ i k h (by simp [Arc.head])
    clear * - h1 h2
    cases d' <;> simp only [Turn, Dir.hor, reduceCtorEq, false_or, true_and, false_and, or_false,
      not_true_eq_false, not_false_eq_true] at h2 <;> simp only [h1, true_or, or_true, and_true] <;>
      exact Or.inr h2
  have fW : ∀ i k, χ ((i, k + 1), .W) = 1 → χ ((i, k), .W) = 1 ∨
      (A i k = 0 ∧ (χ ((i, k), .E) = 1 ∨ χ ((i, k), .N) = 1 ∨ χ ((i, k), .S) = 1)) := by
    intro i k h
    obtain ⟨d', h1, h2⟩ := fgen _ _ _ i k h (by simp [Arc.head])
    clear * - h1 h2
    cases d' <;> simp only [Turn, Dir.hor, reduceCtorEq, false_or, true_and, false_and, or_false,
      not_true_eq_false, not_false_eq_true] at h2 <;> simp only [h1, true_or, or_true, and_true] <;>
      exact Or.inr h2
  have fS : ∀ i k, χ ((i - 1, k), .S) = 1 → χ ((i, k), .S) = 1 ∨
      (A i k = 1 ∧ (χ ((i, k), .E) = 1 ∨ χ ((i, k), .N) = 1 ∨ χ ((i, k), .W) = 1)) := by
    intro i k h
    obtain ⟨d', h1, h2⟩ := fgen _ _ _ i k h (by simp [Arc.head])
    clear * - h1 h2
    cases d' <;> simp only [Turn, Dir.hor, reduceCtorEq, false_or, true_and, false_and, or_false,
      not_true_eq_false, not_false_eq_true] at h2 <;> simp only [h1, true_or, or_true, and_true] <;>
      exact Or.inr h2
  have fin1 : ∀ i k, χ ((i, k - 1), .E) + χ ((i + 1, k), .N) + χ ((i, k + 1), .W) +
      χ ((i - 1, k), .S) ≤ 1 := by
    intro i k
    have n1 : ∀ a a' : Arc, a.head = a'.head → a ≠ a' → χ a = 0 ∨ χ a' = 0 := by
      intro a a' h h'
      by_contra hc
      push Not at hc
      exact h' (uin a ((χmem a).mp ((χ01 a).resolve_left hc.1)) a'
        ((χmem a').mp ((χ01 a').resolve_left hc.2)) h)
    have a1 := n1 ((i, k - 1), .E) ((i + 1, k), .N) (by simp [Arc.head]) (by simp)
    have a2 := n1 ((i, k - 1), .E) ((i, k + 1), .W) (by simp [Arc.head]) (by simp)
    have a3 := n1 ((i, k - 1), .E) ((i - 1, k), .S) (by simp [Arc.head]) (by simp)
    have a4 := n1 ((i + 1, k), .N) ((i, k + 1), .W) (by simp [Arc.head]) (by simp)
    have a5 := n1 ((i + 1, k), .N) ((i - 1, k), .S) (by simp [Arc.head]) (by simp)
    have a6 := n1 ((i, k + 1), .W) ((i - 1, k), .S) (by simp [Arc.head]) (by simp)
    have b1 := χ01 ((i, k - 1), .E)
    have b2 := χ01 ((i + 1, k), .N)
    have b3 := χ01 ((i, k + 1), .W)
    have b4 := χ01 ((i - 1, k), .S)
    omega
  have fout1 : ∀ i k, χ ((i, k), .E) + χ ((i, k), .N) + χ ((i, k), .W) + χ ((i, k), .S) ≤ 1 := by
    intro i k
    have n1 : ∀ d d' : Dir, d ≠ d' → χ ((i, k), d) = 0 ∨ χ ((i, k), d') = 0 := by
      intro d d' h'
      by_contra hc
      push Not at hc
      have := uout _ ((χmem _).mp ((χ01 _).resolve_left hc.1)) _
        ((χmem _).mp ((χ01 _).resolve_left hc.2)) rfl
      simp only [Prod.mk.injEq, true_and] at this
      exact h' this
    have a1 := n1 .E .N (by simp)
    have a2 := n1 .E .W (by simp)
    have a3 := n1 .E .S (by simp)
    have a4 := n1 .N .W (by simp)
    have a5 := n1 .N .S (by simp)
    have a6 := n1 .W .S (by simp)
    have b1 := χ01 ((i, k), .E)
    have b2 := χ01 ((i, k), .N)
    have b3 := χ01 ((i, k), .W)
    have b4 := χ01 ((i, k), .S)
    omega
  have fpred : ∀ i k d, χ ((i, k), d) = 1 → χ ((i, k - 1), .E) = 1 ∨ χ ((i + 1, k), .N) = 1 ∨
      χ ((i, k + 1), .W) = 1 ∨ χ ((i - 1, k), .S) = 1 := by
    intro i k d h
    obtain ⟨⟨⟨j, l⟩, d'⟩, hb, hf1, hf2⟩ := hpred _ ((χmem _).mp h)
    rw [← χmem] at hb
    cases d' <;> simp only [Arc.head, Prod.mk.injEq] at hf1 <;> obtain ⟨e1, e2⟩ := hf1
    · left; rw [e1, e2, add_sub_cancel_right]; exact hb
    · right; left; rw [e1, e2, sub_add_cancel]; exact hb
    · right; right; left; rw [e1, e2, sub_add_cancel]; exact hb
    · right; right; right; rw [e1, e2, add_sub_cancel_right]; exact hb
  have bal : ∀ i k, χ ((i, k - 1), .E) + χ ((i + 1, k), .N) + χ ((i, k + 1), .W) +
      χ ((i - 1, k), .S) =
      χ ((i, k), .E) + χ ((i, k), .N) + χ ((i, k), .W) + χ ((i, k), .S) := fun i k =>
    vertex_balance (χ01 _) (χ01 _) (χ01 _) (χ01 _) (χ01 _) (χ01 _) (χ01 _) (χ01 _)
      (fin1 i k) (fout1 i k) (fE i k) (fN i k) (fW i k) (fS i k)
      (fpred i k .E) (fpred i k .N) (fpred i k .W) (fpred i k .S)
  -- the function with these steps
  obtain ⟨f', hH', hV'⟩ := potential
    (fun i k => χ ((i, k + 1), .S) - χ ((i + 1, k + 1), .N))
    (fun i k => χ ((i + 1, k + 1), .W) - χ ((i + 1, k), .E)) (by
      intro i k
      have := bal i k
      simp only [sub_add_cancel]
      omega)
  obtain ⟨f, hf⟩ : ∃ f : ℤ → ℤ → ℤ, ∀ i k, f i k = f' i k - f' (-1) (-1) := ⟨_, fun _ _ => rfl⟩
  have hH : ∀ i k, f i (k + 1) - f i k = χ ((i, k + 1), .S) - χ ((i + 1, k + 1), .N) := by
    intro i k; have := hH' i k; rw [hf, hf]; omega
  have hV : ∀ i k, f (i + 1) k - f i k = χ ((i + 1, k + 1), .W) - χ ((i + 1, k), .E) := by
    intro i k; have := hV' i k; rw [hf, hf]; omega
  have upH : ∀ i k, (f i k < f i (k + 1) → T i k < T i (k + 1)) ∧
      (f i (k + 1) < f i k → T i (k + 1) < T i k) := by
    intro i k
    have h1 := hH i k
    have a1 := χ01 ((i, k + 1), .S)
    have a2 := χ01 ((i + 1, k + 1), .N)
    constructor <;> intro h
    · have := hup _ ((χmem ((i, k + 1), .S)).mp (by omega))
      simpa [Uphill] using this
    · have := hup _ ((χmem ((i + 1, k + 1), .N)).mp (by omega))
      simpa [Uphill] using this
  have upV : ∀ i k, (f i k < f (i + 1) k → T i k < T (i + 1) k) ∧
      (f (i + 1) k < f i k → T (i + 1) k < T i k) := by
    intro i k
    have h1 := hV i k
    have a1 := χ01 ((i + 1, k + 1), .W)
    have a2 := χ01 ((i + 1, k), .E)
    constructor <;> intro h
    · have := hup _ ((χmem ((i + 1, k + 1), .W)).mp (by omega))
      simpa [Uphill] using this
    · have := hup _ ((χmem ((i + 1, k), .E)).mp (by omega))
      simpa [Uphill] using this
  have up : ∀ x y : Cell, Neighbour x y → f x.1 x.2 < f y.1 y.2 → T x.1 x.2 < T y.1 y.2 := by
    rintro ⟨i, k⟩ ⟨j, l⟩ hn h
    simp only [Neighbour] at hn h ⊢
    rcases hn with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
    · exact (upH _ _).1 h
    · exact (upH _ _).2 h
    · exact (upV _ _).1 h
    · exact (upV _ _).2 h
  -- it is zero outside the grid
  have fout : ∀ x : Cell, ¬ InGrid p q x → f x.1 x.2 = 0 := by
    intro x hx
    have key : ∀ y, Joined {z | ¬ InGrid p q z} x y → f x.1 x.2 = f y.1 y.2 := by
      intro y hy
      induction hy with
      | refl => rfl
      | @tail b c _ hs2 ih =>
          have h1 := up b c hs2.2.2
          have h2 := up c b hs2.2.2.symm
          rw [hs b.1 b.2 hs2.1, hs c.1 c.2 hs2.2.1] at h1 h2
          omega
    rw [key _ (outside_joined p q x hx), hf]; simp
  -- it is not negative
  have fnn : ∀ x : Cell, 0 ≤ f x.1 x.2 := by
    intro x
    have := no_basin (p := p) (q := q) h0 hT {z | f z.1 z.2 < 0}
      (fun z hz => by
        by_contra hc
        have := fout z hc
        simp only [Set.mem_ofPred_eq] at hz; omega)
      (fun z hz y hy hn => up z y hn (by simp only [Set.mem_ofPred_eq] at hz hy; omega)) x
    simpa using this
  let D : Finset Cell := (gridF p q).filter fun x => 1 ≤ f x.1 x.2
  have hD : ∀ x : Cell, x ∈ D ↔ 1 ≤ f x.1 x.2 := by
    intro x
    simp only [D, Finset.mem_filter, mem_gridF, and_iff_right_iff_imp]
    intro h
    by_contra hc
    have := fout x hc; omega
  have hDg : ∀ x ∈ D, InGrid p q x := fun x hx => mem_gridF.mp (Finset.mem_filter.mp hx).1
  have hDb : ∀ x ∈ D, ∀ y, y ∉ D → Neighbour x y → T y.1 y.2 < T x.1 x.2 := by
    intro x hx y hy hn
    rw [hD] at hx hy
    exact up y x hn.symm (by omega)
  refine ⟨D, ?_, hDg, ?_, hDb, ?_⟩
  · by_contra hc
    have hz : ∀ i k, f i k = 0 := by
      intro i k
      have h1 := fnn (i, k)
      have h2 : ¬ (1 ≤ f i k) := fun h => hc ⟨(i, k), (hD _).mpr h⟩
      simp only at h1; omega
    obtain ⟨⟨⟨i, k⟩, d⟩, ha⟩ := hSne
    have hn := hup _ ha
    rw [← χmem] at ha
    cases d
    · have h1 := hV (i - 1) k
      have h2 := χ01 ((i, k + 1), .W)
      simp only [sub_add_cancel, hz] at h1
      have h3 := hup ((i, k + 1), .W) ((χmem _).mp (by omega))
      simp only [Uphill, add_sub_cancel_right] at hn h3; omega
    · have h1 := hH (i - 1) (k - 1)
      have h2 := χ01 ((i - 1, k), .S)
      simp only [sub_add_cancel, hz] at h1
      have h3 := hup ((i - 1, k), .S) ((χmem _).mp (by omega))
      simp only [Uphill] at hn h3; omega
    · have h1 := hV (i - 1) (k - 1)
      have h2 := χ01 ((i, k - 1), .E)
      simp only [sub_add_cancel, hz] at h1
      have h3 := hup ((i, k - 1), .E) ((χmem _).mp (by omega))
      simp only [Uphill] at hn h3; omega
    · have h1 := hH i (k - 1)
      have h2 := χ01 ((i + 1, k), .N)
      simp only [sub_add_cancel, hz] at h1
      have h3 := hup ((i + 1, k), .N) ((χmem _).mp (by omega))
      simp only [Uphill, add_sub_cancel_right] at hn h3; omega
  · intro x hx
    have := no_basin (p := p) (q := q) h0 hT {z | z ∈ D ∧ T z.1 z.2 ≤ 0}
      (fun z hz => hDg z hz.1)
      (fun z hz y hy hn => by
        by_cases hyD : y ∈ D
        · have : ¬ T y.1 y.2 ≤ 0 := fun h => hy ⟨hyD, h⟩
          have := hz.2
          omega
        · have h1 := hDb z hz.1 y hyD hn
          have h2 := hz.2
          have h3 := h0 y.1 y.2
          omega) x
    simp only [Set.mem_ofPred_eq, not_and] at this
    have := this hx
    omega
  · intro i k
    have g1 := hH (i - 1) (k - 1)
    have g2 := hH i (k - 1)
    have g3 := hV (i - 1) (k - 1)
    have g4 := hV (i - 1) k
    simp only [sub_add_cancel] at g1 g2 g3 g4
    have i0 : ∀ j l, (ind D j l = 1 ∧ 1 ≤ f j l) ∨ (ind D j l = 0 ∧ f j l ≤ 0) := by
      intro j l
      have := hD (j, l)
      simp only at this
      unfold ind
      split_ifs with h
      · exact Or.inl ⟨rfl, this.mp h⟩
      · exact Or.inr ⟨rfl, by have := mt this.mpr h; omega⟩
    exact vertex_binary (hA i k) (χ01 _) (χ01 _) (χ01 _) (χ01 _) (χ01 _) (χ01 _) (χ01 _) (χ01 _)
      (fin1 i k) (bal i k) (fE i k) (fN i k) (fW i k) (fS i k) g1 g2 g3 g4
      (i0 _ _) (i0 _ _) (i0 _ _) (i0 _ _)

end Plane2
/-! ## 8. Cutting a region into rectangles -/

section Plane3

/-- One positive switch for matrices on the whole plane, inside the rows `0 … p-1` and the
columns `0 … q-1`. -/
def StepZ (p q : ℕ) (B B' : ℤ → ℤ → ℤ) : Prop :=
  ∃ i j k l : ℤ, 0 ≤ i ∧ i < j ∧ j < p ∧ 0 ≤ k ∧ k < l ∧ l < q ∧
    B i k = 0 ∧ B i l = 1 ∧ B j k = 1 ∧ B j l = 0 ∧
    B' = fun a b => if (a = i ∧ b = k) ∨ (a = j ∧ b = l) then 1
      else if (a = i ∧ b = l) ∨ (a = j ∧ b = k) then 0 else B a b

def ReachZ (p q : ℕ) : (ℤ → ℤ → ℤ) → (ℤ → ℤ → ℤ) → Prop := ReflTransGen (StepZ p q)

/-- From every cell outside `D` one can walk to the outside without entering `D`. -/
def HoleFree (D : Finset Cell) : Prop := ∀ x, x ∉ D → Joined {z | z ∉ D} x (-1, -1)

theorem HoleFree.sub {p q : ℕ} {D D' : Finset Cell} (h : HoleFree D)
    (hg : ∀ x ∈ D, InGrid p q x) (hs : D' ⊆ D)
    (hh : ∀ i k, (i, k) ∈ D → (i, k) ∉ D' → (i, k + 1) ∉ D') : HoleFree D' := by
  have mono : ∀ x, x ∉ D → Joined {z | z ∉ D'} x (-1, -1) := fun x hx =>
    (h x hx).mono (S := {z | z ∉ D}) (S' := {z | z ∉ D'}) fun _ hz hz' => hz (hs hz')
  have key : ∀ n : ℕ, ∀ i k : ℤ, (q : ℤ) ≤ k + n → (i, k) ∉ D' →
      Joined {z | z ∉ D'} (i, k) (-1, -1) := by
    intro n
    induction n with
    | zero =>
        intro i k hk _
        refine mono _ fun hD => ?_
        have := hg _ hD
        simp only [InGrid] at this; omega
    | succ n ih =>
        intro i k hk hx
        by_cases hD : (i, k) ∈ D
        · have h1 := hh i k hD hx
          exact .head ⟨hx, h1, by simp [Neighbour]⟩ (ih i (k + 1) (by push_cast at hk; omega) h1)
        · exact mono _ hD
  rintro ⟨i, k⟩ hx
  exact key (q - k).toNat i k (by omega) hx

/-- Two vertices are linked along the borders of cells outside `D`. -/
def Linked (D : Finset Cell) (v w : ℤ × ℤ) : Prop :=
  ∃ H V : ℤ → ℤ → ℤ, (∀ i k, (i, k) ∈ D → (i, k + 1) ∈ D → H i k = 0) ∧
    (∀ i k, (i, k) ∈ D → (i + 1, k) ∈ D → V i k = 0) ∧
    ∀ i k, H (i - 1) (k - 1) + V (i - 1) k - V (i - 1) (k - 1) - H i (k - 1) =
      (if i = w.1 ∧ k = w.2 then 1 else 0) - (if i = v.1 ∧ k = v.2 then 1 else 0)

theorem Linked.refl (D : Finset Cell) (v : ℤ × ℤ) : Linked D v v :=
  ⟨fun _ _ => 0, fun _ _ => 0, by simp, by simp, by simp⟩

theorem Linked.symm {D : Finset Cell} {v w : ℤ × ℤ} (h : Linked D v w) : Linked D w v := by
  obtain ⟨H, V, h1, h2, h3⟩ := h
  refine ⟨fun i k => - H i k, fun i k => - V i k, fun i k a b => by simp [h1 i k a b],
    fun i k a b => by simp [h2 i k a b], fun i k => ?_⟩
  have := h3 i k
  simp only; omega

theorem Linked.trans {D : Finset Cell} {u v w : ℤ × ℤ} (h : Linked D u v) (h' : Linked D v w) :
    Linked D u w := by
  obtain ⟨H, V, h1, h2, h3⟩ := h
  obtain ⟨H', V', h1', h2', h3'⟩ := h'
  refine ⟨fun i k => H i k + H' i k, fun i k => V i k + V' i k,
    fun i k a b => by simp [h1 i k a b, h1' i k a b],
    fun i k a b => by simp [h2 i k a b, h2' i k a b], fun i k => ?_⟩
  have := h3 i k
  have := h3' i k
  simp only; omega

theorem linked_top {D : Finset Cell} {i k : ℤ} (h : (i, k) ∉ D) : Linked D (i, k + 1) (i, k) := by
  refine ⟨fun _ _ => 0, fun a b => if a = i - 1 ∧ b = k then 1 else 0, by simp, ?_, ?_⟩
  · intro a b _ h2
    simp only [ite_eq_right_iff]
    rintro ⟨rfl, rfl⟩
    rw [sub_add_cancel] at h2; exact absurd h2 h
  · intro a b; simp only; split_ifs <;> omega

theorem linked_bottom {D : Finset Cell} {i k : ℤ} (h : (i, k) ∉ D) :
    Linked D (i + 1, k + 1) (i + 1, k) := by
  refine ⟨fun _ _ => 0, fun a b => if a = i ∧ b = k then 1 else 0, by simp, ?_, ?_⟩
  · intro a b h2 _
    simp only [ite_eq_right_iff]
    rintro ⟨rfl, rfl⟩
    exact absurd h2 h
  · intro a b; simp only; split_ifs <;> omega

theorem linked_left {D : Finset Cell} {i k : ℤ} (h : (i, k) ∉ D) : Linked D (i, k) (i + 1, k) := by
  refine ⟨fun a b => if a = i ∧ b = k - 1 then 1 else 0, fun _ _ => 0, ?_, by simp, ?_⟩
  · intro a b _ h2
    simp only [ite_eq_right_iff]
    rintro ⟨rfl, rfl⟩
    rw [sub_add_cancel] at h2; exact absurd h2 h
  · intro a b; simp only; split_ifs <;> omega

theorem linked_of_joined {D : Finset Cell} {x y : Cell} (h : Joined {z | z ∉ D} x y) :
    Linked D x y := by
  induction h with
  | refl => exact .refl _ _
  | @tail b c _ hs ih =>
      refine ih.trans ?_
      obtain ⟨h1, h2, h3⟩ := hs
      obtain ⟨i, k⟩ := b
      obtain ⟨j, l⟩ := c
      simp only [Neighbour] at h3
      simp only [Set.mem_ofPred_eq] at h1 h2
      rcases h3 with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
      · exact (linked_top h1).symm
      · exact linked_top h2
      · exact linked_left h1
      · exact (linked_left h2).symm

/-- A maximal interval of integers with the property `P`. -/
theorem max_interval (P : ℤ → Prop) (q : ℤ) (hP : ∀ m, P m → 0 ≤ m ∧ m < q) (m : ℤ) (hm : P m) :
    ∃ k l, k ≤ m ∧ m < l ∧ (∀ n, k ≤ n → n < l → P n) ∧ ¬ P (k - 1) ∧ ¬ P l := by
  classical
  have e1 : ∃ n : ℕ, ¬ P (m + n) := ⟨(q - m).toNat, fun h => by have := hP _ h; omega⟩
  have e2 : ∃ n : ℕ, ¬ P (m - n) := ⟨(m + 1).toNat, fun h => by have := hP _ h; omega⟩
  have a1 := Nat.find_spec e1
  have a2 := Nat.find_spec e2
  have b1 : Nat.find e1 ≠ 0 := fun h => by rw [h] at a1; simp [hm] at a1
  have b2 : Nat.find e2 ≠ 0 := fun h => by rw [h] at a2; simp [hm] at a2
  refine ⟨m - Nat.find e2 + 1, m + Nat.find e1, by omega, by omega, ?_, ?_, a1⟩
  · intro n h1 h2
    rcases le_or_gt m n with h | h
    · have := Nat.find_min e1 (m := (n - m).toNat) (by omega)
      rw [not_not] at this
      convert this using 1; omega
    · have := Nat.find_min e2 (m := (m - n).toNat) (by omega)
      rw [not_not] at this
      convert this using 1; omega
  · rw [add_sub_cancel_right]; exact a2

theorem ind01 (D : Finset Cell) (i k : ℤ) :
    ((i, k) ∈ D ∧ ind D i k = 1) ∨ ((i, k) ∉ D ∧ ind D i k = 0) := by
  unfold ind; by_cases h : (i, k) ∈ D <;> simp [h]

/-- The chord: a line `i`, columns `k ≤ m < l`, with cells of `D` on both sides, which cannot be
prolonged.  It cuts `D` into two parts which touch only along the chord. -/
theorem cut {D : Finset Cell} (hD : HoleFree D) {i k l : ℤ} (hkl : k < l)
    (hP : ∀ m, k ≤ m → m < l → (i - 1, m) ∈ D ∧ (i, m) ∈ D)
    (hk : ¬ ((i - 1, k - 1) ∈ D ∧ (i, k - 1) ∈ D)) (hl : ¬ ((i - 1, l) ∈ D ∧ (i, l) ∈ D)) :
    ∃ (f : ℤ → ℤ → ℤ) (α : ℤ), (∀ a b, (a, b) ∈ D → (a, b + 1) ∈ D → f a (b + 1) = f a b) ∧
      (∀ a b, (a, b) ∈ D → (a + 1, b) ∈ D →
        f (a + 1) b = f a b + if a = i - 1 ∧ k ≤ b ∧ b < l then 1 else 0) ∧
      ∀ m, k ≤ m → m < l → f (i - 1) m = α ∧ f i m = α + 1 := by
  have c1 : ∃ x, x ∉ D ∧ Linked D (i, k) x := by
    rw [not_and_or] at hk
    rcases hk with h | h
    · refine ⟨_, h, Linked.symm ?_⟩
      have h1 := (linked_left h).trans (linked_bottom h).symm
      simpa using h1
    · refine ⟨_, h, ?_⟩
      simpa using linked_top h
  have c2 : ∃ x, x ∉ D ∧ Linked D x (i, l) := by
    rw [not_and_or] at hl
    rcases hl with h | h
    · refine ⟨_, h, ?_⟩
      simpa using linked_left h
    · exact ⟨_, h, .refl _ _⟩
  obtain ⟨x, hx, hx'⟩ := c1
  obtain ⟨y, hy, hy'⟩ := c2
  obtain ⟨H, V, h1, h2, h3⟩ :=
    (hx'.trans (linked_of_joined ((hD x hx).trans (hD y hy).symm))).trans hy'
  obtain ⟨f, f1, f2⟩ := potential H
    (fun a b => V a b + if a = i - 1 ∧ k ≤ b ∧ b < l then 1 else 0) (by
      intro a b
      have := h3 a b
      simp only at this ⊢
      split_ifs at this ⊢ <;> omega)
  have g1 : ∀ a b, (a, b) ∈ D → (a, b + 1) ∈ D → f a (b + 1) = f a b := by
    intro a b ha hb
    have e1 := f1 a b; rw [h1 a b ha hb] at e1; omega
  have g2 : ∀ a b, (a, b) ∈ D → (a + 1, b) ∈ D →
        f (a + 1) b = f a b + if a = i - 1 ∧ k ≤ b ∧ b < l then 1 else 0 := by
    intro a b ha hb
    have e1 := f2 a b; simp only [h2 a b ha hb] at e1; omega
  have g3 : ∀ m, k ≤ m → m < l → f (i - 1) m = f (i - 1) k := by
    intro m hm
    induction m, hm using Int.leInduction with
    | base => intro _; rfl
    | succ m hm ih =>
        intro hl'
        rw [g1 _ _ (hP m hm (by omega)).1 (hP (m + 1) (by omega) hl').1, ih (by omega)]
  refine ⟨f, f (i - 1) k, g1, g2, fun m hm hm' => ⟨g3 m hm hm', ?_⟩⟩
  have := g2 (i - 1) m (hP m hm hm').1 (by rw [sub_add_cancel]; exact (hP m hm hm').2)
  rw [sub_add_cancel, g3 m hm hm'] at this
  rw [this]; simp [hm, hm']

/-- What the cut does at one vertex.  `w x y z` are the indicators of `D` at the four cells,
`c, c'` say whether the chord passes on the left and on the right. -/
theorem cut_vertex {w x y z w₁ x₁ y₁ z₁ w₂ x₂ y₂ z₂ fw fx fy fz α c c' : ℤ}
    (t1 : (w = 1 ∧ fw ≤ α ∧ w₁ = 1 ∧ w₂ = 0) ∨ (w = 1 ∧ α < fw ∧ w₁ = 0 ∧ w₂ = 1) ∨
      (w = 0 ∧ w₁ = 0 ∧ w₂ = 0))
    (t2 : (x = 1 ∧ fx ≤ α ∧ x₁ = 1 ∧ x₂ = 0) ∨ (x = 1 ∧ α < fx ∧ x₁ = 0 ∧ x₂ = 1) ∨
      (x = 0 ∧ x₁ = 0 ∧ x₂ = 0))
    (t3 : (y = 1 ∧ fy ≤ α ∧ y₁ = 1 ∧ y₂ = 0) ∨ (y = 1 ∧ α < fy ∧ y₁ = 0 ∧ y₂ = 1) ∨
      (y = 0 ∧ y₁ = 0 ∧ y₂ = 0))
    (t4 : (z = 1 ∧ fz ≤ α ∧ z₁ = 1 ∧ z₂ = 0) ∨ (z = 1 ∧ α < fz ∧ z₁ = 0 ∧ z₂ = 1) ∨
      (z = 0 ∧ z₁ = 0 ∧ z₂ = 0))
    (u1 : w = 1 → x = 1 → fx = fw) (u2 : y = 1 → z = 1 → fz = fy)
    (u3 : w = 1 → y = 1 → fy = fw + c) (u4 : x = 1 → z = 1 → fz = fx + c')
    (hc : c = 0 ∨ (c = 1 ∧ w = 1 ∧ y = 1 ∧ fw = α ∧ fy = α + 1))
    (hc' : c' = 0 ∨ (c' = 1 ∧ x = 1 ∧ z = 1 ∧ fx = α ∧ fz = α + 1))
    (hb : -1 ≤ w + z - x - y) (hb' : w + z - x - y ≤ 1) :
    (w₁ + z₁ - x₁ - y₁ = 0 ∧ w₂ + z₂ - x₂ - y₂ = w + z - x - y) ∨
    (w₂ + z₂ - x₂ - y₂ = 0 ∧ w₁ + z₁ - x₁ - y₁ = w + z - x - y) ∨
    (((c = 1 ∧ c' = 0 ∧ x = 0 ∧ z = 0) ∨ (c = 0 ∧ c' = 1 ∧ w = 0 ∧ y = 0)) ∧
      w + z - x - y = 0 ∧
      ((w₁ + z₁ - x₁ - y₁ = 1 ∧ w₂ + z₂ - x₂ - y₂ = -1) ∨
       (w₁ + z₁ - x₁ - y₁ = -1 ∧ w₂ + z₂ - x₂ - y₂ = 1))) := by
  rcases hc with rfl | ⟨rfl, hc⟩ <;> rcases hc' with rfl | ⟨rfl, hc'⟩ <;>
  rcases t1 with ⟨rfl, t1, rfl, rfl⟩ | ⟨rfl, t1, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  (try (exfalso; revert hc; simp; done)) <;>
  rcases t2 with ⟨rfl, t2, rfl, rfl⟩ | ⟨rfl, t2, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  (try (exfalso; revert hc'; simp; done)) <;>
  rcases t3 with ⟨rfl, t3, rfl, rfl⟩ | ⟨rfl, t3, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  (try (exfalso; revert hc; simp; done)) <;>
  rcases t4 with ⟨rfl, t4, rfl, rfl⟩ | ⟨rfl, t4, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  first
  | (exfalso; clear * - hb hb'; revert hb hb'; decide)
  | (simp; done)
  | (exfalso; simp only [zero_ne_one, true_imp_iff, false_imp_iff] at u1 u2 u3 u4; omega)

/-- A nonempty region without reflex corners contains a rectangle none of whose neighbours lies
in the region. -/
theorem take_rectangle {p q : ℕ} {D : Finset Cell} (hg : ∀ x ∈ D, InGrid p q x)
    (hDne : D.Nonempty) (h3 : ∀ i k : ℤ, ind D (i - 1) (k - 1) + ind D (i - 1) k +
      ind D i (k - 1) + ind D i k ≠ 3)
    (hdiag : ∀ a b, -1 ≤ bd (ind D) a b ∧ bd (ind D) a b ≤ 1) :
    ∃ i j k l : ℤ, 0 ≤ i ∧ i < j ∧ j < p ∧ 0 ≤ k ∧ k < l ∧ l < q ∧
      (∀ a, i ≤ a → a < j → (∀ b, k ≤ b → b < l → ind D a b = 1) ∧
        ind D a (k - 1) = 0 ∧ ind D a l = 0) ∧
      (∀ b, k ≤ b → b < l → ind D j b = 0) ∧ ∀ b, ind D (i - 1) b = 0 := by
  classical
  obtain ⟨⟨i, m⟩, hx, hmin⟩ := Finset.exists_min_image D (fun x => x.1)
    hDne
  obtain ⟨k, l, hkm, hml, hP, hk, hl⟩ := max_interval (fun m => (i, m) ∈ D) q (fun m h => by
    have := hg _ h; simp only [InGrid] at this; omega) m hx
  obtain ⟨i', j, hii', hij, hR, hi', hj⟩ := max_interval (fun a => (a, k) ∈ D) p (fun a h => by
    have := hg _ h; simp only [InGrid] at this; omega) i (hP k le_rfl (by omega))
  have hkl : k < l := by omega
  have mem1 : ∀ a b, ind D a b = 1 ↔ (a, b) ∈ D := by
    intro a b; unfold ind; split_ifs with h <;> simp [h]
  -- the four cells at a vertex
  have four : ∀ a b, let w := ind D a b; let x := ind D a (b + 1); let y := ind D (a + 1) b
      let z := ind D (a + 1) (b + 1)
      (w = 0 ∨ w = 1) ∧ (x = 0 ∨ x = 1) ∧ (y = 0 ∨ y = 1) ∧ (z = 0 ∨ z = 1) ∧
      w + x + y + z ≠ 3 ∧ -1 ≤ w + z - x - y ∧ w + z - x - y ≤ 1 := by
    intro a b
    have e1 := h3 (a + 1) (b + 1)
    have e2 := hdiag (a + 1) (b + 1)
    unfold bd at e2
    simp only [add_sub_cancel_right] at e1 e2
    have a1 := ind01 D a b
    have a2 := ind01 D a (b + 1)
    have a3 := ind01 D (a + 1) b
    have a4 := ind01 D (a + 1) (b + 1)
    simp only
    omega
  have zero1 : ∀ a b, ind D a b = 0 ↔ (a, b) ∉ D := by
    intro a b; unfold ind; split_ifs with h <;> simp [h]
  simp only [← mem1] at hP hk hl hR hi' hj
  have hrow : ∀ a, i ≤ a → a < j → (∀ b, k ≤ b → b < l → ind D a b = 1) ∧
      ind D a (k - 1) = 0 ∧ ind D a l = 0 := by
    intro a ha
    induction a, ha using Int.leInduction with
    | base =>
        intro _
        refine ⟨hP, ?_, ?_⟩
        · have := ind01 D i (k - 1); omega
        · have := ind01 D i l; omega
    | succ a ha ih =>
        intro haj
        obtain ⟨g1, g2, g3⟩ := ih (by omega)
        have c0 := hR (a + 1) (by omega) haj
        have g4 : ∀ b, k ≤ b → b < l → ind D (a + 1) b = 1 := by
          intro b hb
          induction b, hb using Int.leInduction with
          | base => intro _; exact c0
          | succ b hb ihb =>
              intro hbl
              have r1 := ihb (by omega)
              have r2 := g1 b hb (by omega)
              have r3 := g1 (b + 1) (by omega) hbl
              have r4 := four a b
              simp only at r4; omega
        refine ⟨g4, ?_, ?_⟩
        · have r1 := g1 k le_rfl hkl
          have r4 := four a (k - 1)
          simp only [sub_add_cancel] at r4; omega
        · have r1 := g1 (l - 1) (by omega) (by omega)
          have r2 := g4 (l - 1) (by omega) (by omega)
          have r4 := four a (l - 1)
          simp only [sub_add_cancel] at r4; omega
  have hbot : ∀ b, k ≤ b → b < l → ind D j b = 0 := by
    have g1 := (hrow (j - 1) (by omega) (by omega)).1
    intro b hb
    induction b, hb using Int.leInduction with
    | base => intro _; have := ind01 D j k; omega
    | succ b hb ihb =>
        intro hbl
        have r1 := ihb (by omega)
        have r2 := g1 b hb (by omega)
        have r3 := g1 (b + 1) (by omega) hbl
        have r4 := four (j - 1) b
        simp only [sub_add_cancel] at r4; omega
  have htop : ∀ b, ind D (i - 1) b = 0 := by
    intro b
    rw [zero1]
    intro h
    have := hmin _ h
    simp only at this; omega
  have e1 := hg _ ((mem1 _ _).mp ((hrow i le_rfl (by omega)).1 k le_rfl hkl))
  have e2 := hg _ ((mem1 _ _).mp ((hrow (j - 1) (by omega) (by omega)).1 (l - 1)
    (by omega) (by omega)))
  simp only [InGrid] at e1 e2
  exact ⟨i, j, k, l, by omega, by omega, by omega, by omega, by omega, by omega, hrow, hbot, htop⟩

/-- The rectangle found by `take_rectangle` can be switched, and what remains is the rest. -/
theorem rectangle_vertex {D Q : Finset Cell} {i j k l : ℤ} (hij : i < j) (hkl : k < l)
    (hdiag : ∀ a b, -1 ≤ bd (ind D) a b ∧ bd (ind D) a b ≤ 1)
    (hrow : ∀ a, i ≤ a → a < j → (∀ b, k ≤ b → b < l → ind D a b = 1) ∧
        ind D a (k - 1) = 0 ∧ ind D a l = 0)
    (hbot : ∀ b, k ≤ b → b < l → ind D j b = 0) (htop : ∀ b, ind D (i - 1) b = 0)
    (hQ1 : ∀ a b, i ≤ a → a < j → k ≤ b → b < l → ind Q a b = 1)
    (hQ0 : ∀ a b, ¬ (i ≤ a ∧ a < j ∧ k ≤ b ∧ b < l) → ind Q a b = 0) (a b : ℤ) :
    (bd (ind Q) a b = 0 ∨ bd (ind Q) a b = bd (ind D) a b) ∧
    bd (ind Q) a b = if (a = i ∧ b = k) ∨ (a = j ∧ b = l) then 1
      else if (a = i ∧ b = l) ∨ (a = j ∧ b = k) then -1 else 0 := by
  have val : ∀ a b, ind Q a b = if i ≤ a ∧ a < j ∧ k ≤ b ∧ b < l then 1 else 0 := by
    intro a b
    split_ifs with h
    · exact hQ1 a b h.1 h.2.1 h.2.2.1 h.2.2.2
    · exact hQ0 a b h
  have form : bd (ind Q) a b = if (a = i ∧ b = k) ∨ (a = j ∧ b = l) then 1
      else if (a = i ∧ b = l) ∨ (a = j ∧ b = k) then -1 else 0 := by
    have p1 : ∀ a b, (if i ≤ a ∧ a < j ∧ k ≤ b ∧ b < l then (1 : ℤ) else 0) =
        (if i ≤ a ∧ a < j then 1 else 0) * (if k ≤ b ∧ b < l then 1 else 0) := by
      intro a b
      by_cases h : i ≤ a ∧ a < j <;> by_cases h' : k ≤ b ∧ b < l <;> simp [h, h']
    have p2 : (if i ≤ a ∧ a < j then (1 : ℤ) else 0) - (if i ≤ a - 1 ∧ a - 1 < j then 1 else 0) =
        (if a = i then 1 else 0) - (if a = j then 1 else 0) := by split_ifs <;> omega
    have p3 : (if k ≤ b ∧ b < l then (1 : ℤ) else 0) - (if k ≤ b - 1 ∧ b - 1 < l then 1 else 0) =
        (if b = k then 1 else 0) - (if b = l then 1 else 0) := by split_ifs <;> omega
    have p4 : bd (ind Q) a b = ((if a = i then 1 else 0) - (if a = j then 1 else 0)) *
        ((if b = k then 1 else 0) - (if b = l then 1 else 0)) := by
      rw [← p2, ← p3]; simp only [bd, val, p1]; ring
    rw [p4]
    by_cases a1 : a = i
    · have a2 : a ≠ j := by omega
      by_cases b1 : b = k
      · have b2 : b ≠ l := by omega
        simp [a1, b1, hij.ne, hkl.ne]
      · by_cases b2 : b = l <;> simp [a1, b1, b2, hij.ne, hkl.ne']
    · by_cases a2 : a = j
      · by_cases b1 : b = k
        · simp [a2, b1, hij.ne', hkl.ne]
        · by_cases b2 : b = l <;> simp [a2, b1, b2, hij.ne', hkl.ne']
      · simp [a1, a2]
  refine ⟨?_, form⟩
  rw [form]
  have hd := hdiag a b
  split_ifs with h h'
  · right
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have e1 := (hrow a le_rfl hij).1 b le_rfl hkl
      have e2 := (hrow a le_rfl hij).2.1
      have e3 := htop b
      have e4 := htop (b - 1)
      unfold bd; omega
    · have e1 := (hrow (a - 1) (by omega) (by omega)).1 (b - 1) (by omega) (by omega)
      have e2 := (hrow (a - 1) (by omega) (by omega)).2.2
      have e3 := hbot (b - 1) (by omega) (by omega)
      have e4 := ind01 D a b
      unfold bd at hd ⊢; omega
  · right
    rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have e1 := (hrow a le_rfl hij).1 (b - 1) (by omega) (by omega)
      have e2 := (hrow a le_rfl hij).2.2
      have e3 := htop b
      have e4 := htop (b - 1)
      unfold bd; omega
    · have e1 := (hrow (a - 1) (by omega) (by omega)).1 b le_rfl hkl
      have e2 := (hrow (a - 1) (by omega) (by omega)).2.1
      have e3 := hbot b le_rfl hkl
      have e4 := ind01 D a (b - 1)
      unfold bd at hd ⊢; omega
  · left; rfl

/-- `B + bd f` is a (0,1)-matrix. -/
def Bin (B : ℤ → ℤ → ℤ) : Prop := ∀ i k, B i k = 0 ∨ B i k = 1

set_option maxHeartbeats 1000000 in
/-- **One region.**  If `D` has no holes and `B` and `B + bd D` are (0,1)-matrices, then
positive switches lead from `B` to `B + bd D`. -/
theorem reach_region (p q : ℕ) : ∀ (n : ℕ) (D : Finset Cell), D.card ≤ n → ∀ B : ℤ → ℤ → ℤ,
    (∀ x ∈ D, InGrid p q x) → HoleFree D → Bin B → Bin (fun i k => B i k + bd (ind D) i k) →
    ReachZ p q B (fun i k => B i k + bd (ind D) i k) := by
  classical
  intro n
  induction n with
  | zero =>
      intro D hn B _ _ _ _
      obtain rfl : D = ∅ := Finset.card_eq_zero.mp (by omega)
      have : (fun i k => B i k + bd (ind ∅) i k) = B := by
        funext i k; simp [bd, ind]
      rw [this]; exact .refl
  | succ n ih =>
  intro D hn B hg hD hB hBD
  by_cases hDne : D = ∅
  · exact ih D (by simp [hDne]) B hg hD hB hBD
  -- splitting D into two parts
  have split : ∀ D₁ D₂ : Finset Cell, D₁.Nonempty → D₂.Nonempty →
      (∀ x, (x ∈ D ↔ x ∈ D₁ ∨ x ∈ D₂) ∧ ¬ (x ∈ D₁ ∧ x ∈ D₂)) →
      (∀ i k, (i, k) ∈ D₁ → (i, k + 1) ∉ D₂) → (∀ i k, (i, k) ∈ D₂ → (i, k + 1) ∉ D₁) →
      Bin (fun i k => B i k + bd (ind D₁) i k) →
      ReachZ p q B (fun i k => B i k + bd (ind D) i k) := by
    intro D₁ D₂ ne1 ne2 hu hr1 hr2 hB1
    have s1 : D₁ ⊆ D := fun x hx => (hu x).1.mpr (Or.inl hx)
    have s2 : D₂ ⊆ D := fun x hx => (hu x).1.mpr (Or.inr hx)
    have dis : Disjoint D₁ D₂ := Finset.disjoint_left.mpr fun x h1 h2 => (hu x).2 ⟨h1, h2⟩
    have eqD : D = D₁ ∪ D₂ := by ext x; simp [(hu x).1]
    have hc : D₁.card + D₂.card = D.card := by rw [eqD, Finset.card_union_of_disjoint dis]
    have p1 := ne1.card_pos
    have p2 := ne2.card_pos
    have hf1 : HoleFree D₁ := hD.sub hg s1 fun i k h1 h2 =>
      hr2 i k (((hu _).1.mp h1).resolve_left h2)
    have hf2 : HoleFree D₂ := hD.sub hg s2 fun i k h1 h2 =>
      hr1 i k (((hu _).1.mp h1).resolve_right h2)
    have hbd : ∀ i k, bd (ind D) i k = bd (ind D₁) i k + bd (ind D₂) i k := by
      have : ∀ i k, ind D i k = ind D₁ i k + ind D₂ i k := by
        intro i k
        have h := hu (i, k)
        have a0 := ind01 D i k
        have a1 := ind01 D₁ i k
        have a2 := ind01 D₂ i k
        rw [h.1] at a0
        rcases a1 with a1 | a1 <;> rcases a2 with a2 | a2
        · exact absurd ⟨a1.1, a2.1⟩ h.2
        · have := a0.resolve_right fun h => h.1 (Or.inl a1.1); omega
        · have := a0.resolve_right fun h => h.1 (Or.inr a2.1); omega
        · have := a0.resolve_left fun h => h.1.elim a1.1 a2.1; omega
      intro i k; simp only [bd, this]; ring
    have r1 := ih D₁ (by omega) B (fun x hx => hg x (s1 hx)) hf1 hB hB1
    have e : (fun i k => B i k + bd (ind D₁) i k + bd (ind D₂) i k) =
        fun i k => B i k + bd (ind D) i k := by funext i k; rw [hbd]; ring
    have r2 := ih D₂ (by omega) (fun i k => B i k + bd (ind D₁) i k)
      (fun x hx => hg x (s2 hx)) hf2 hB1 (by rw [e]; exact hBD)
    rw [e] at r2
    exact r1.trans r2
  by_cases h3 : ∃ i k : ℤ, ind D (i - 1) (k - 1) + ind D (i - 1) k + ind D i (k - 1) +
      ind D i k = 3
  · -- a reflex corner: cut along a chord
    obtain ⟨i, c, h3⟩ := h3
    have m0 : ∃ m, (m = c - 1 ∨ m = c) ∧ (i - 1, m) ∈ D ∧ (i, m) ∈ D := by
      have a1 := ind01 D (i - 1) (c - 1)
      have a2 := ind01 D (i - 1) c
      have a3 := ind01 D i (c - 1)
      have a4 := ind01 D i c
      by_cases h : (i - 1, c - 1) ∈ D ∧ (i, c - 1) ∈ D
      · exact ⟨_, Or.inl rfl, h⟩
      · exact ⟨_, Or.inr rfl, by
          rcases a1 with a1 | a1 <;> rcases a2 with a2 | a2 <;> rcases a3 with a3 | a3 <;>
          rcases a4 with a4 | a4 <;> first | exact ⟨a2.1, a4.1⟩ | omega | (exact absurd ⟨a1.1, a3.1⟩ h)⟩
    obtain ⟨m, hm, hmD⟩ := m0
    obtain ⟨k, l, hkm, hml, hP, hk, hl⟩ := max_interval
      (fun m => (i - 1, m) ∈ D ∧ (i, m) ∈ D) q (fun m h => by
        have := hg _ h.2; simp only [InGrid] at this; omega) m hmD
    -- one end of the chord is the reflex corner
    have hend : (k = c ∨ l = c) := by
      have a1 := ind01 D (i - 1) (c - 1)
      have a2 := ind01 D (i - 1) c
      have a3 := ind01 D i (c - 1)
      have a4 := ind01 D i c
      by_contra hc
      push Not at hc
      have b1 := hP (c - 1)
      have b2 := hP c
      have b1 := b1 (by omega) (by omega)
      have b2 := b2 (by omega) (by omega)
      have := a1.resolve_right (fun h => h.1 b1.1)
      have := a2.resolve_right (fun h => h.1 b2.1)
      have := a3.resolve_right (fun h => h.1 b1.2)
      have := a4.resolve_right (fun h => h.1 b2.2)
      omega
    obtain ⟨f, α, f1, f2, f3⟩ := cut hD (hkm.trans_lt hml) hP hk hl
    let D₁ := D.filter fun x => f x.1 x.2 ≤ α
    let D₂ := D.filter fun x => ¬ f x.1 x.2 ≤ α
    have hD1 : ∀ x : Cell, x ∈ D₁ ↔ x ∈ D ∧ f x.1 x.2 ≤ α := fun x => Finset.mem_filter
    have hD2 : ∀ x : Cell, x ∈ D₂ ↔ x ∈ D ∧ ¬ f x.1 x.2 ≤ α := fun x => Finset.mem_filter
    have hu : ∀ x, (x ∈ D ↔ x ∈ D₁ ∨ x ∈ D₂) ∧ ¬ (x ∈ D₁ ∧ x ∈ D₂) := by
      intro x; rw [hD1, hD2]; tauto
    have ne1 : D₁.Nonempty := ⟨(i - 1, k), (hD1 _).mpr
      ⟨(hP k le_rfl (by omega)).1, by have := f3 k le_rfl (by omega); simp only; omega⟩⟩
    have ne2 : D₂.Nonempty := ⟨(i, k), (hD2 _).mpr
      ⟨(hP k le_rfl (by omega)).2, by have := f3 k le_rfl (by omega); simp only; omega⟩⟩
    have hr1 : ∀ i k, (i, k) ∈ D₁ → (i, k + 1) ∉ D₂ := by
      intro a b h1 h2
      rw [hD1] at h1; rw [hD2] at h2
      have := f1 a b h1.1 h2.1
      simp only at h1 h2; omega
    have hr2 : ∀ i k, (i, k) ∈ D₂ → (i, k + 1) ∉ D₁ := by
      intro a b h1 h2
      rw [hD2] at h1; rw [hD1] at h2
      have := f1 a b h1.1 h2.1
      simp only at h1 h2; omega
    -- the values of the indicators
    have i3 : ∀ a b, (ind D a b = 1 ∧ f a b ≤ α ∧ ind D₁ a b = 1 ∧ ind D₂ a b = 0) ∨
        (ind D a b = 1 ∧ α < f a b ∧ ind D₁ a b = 0 ∧ ind D₂ a b = 1) ∨
        (ind D a b = 0 ∧ ind D₁ a b = 0 ∧ ind D₂ a b = 0) := by
      intro a b
      have h1 := hD1 (a, b)
      have h2 := hD2 (a, b)
      unfold ind
      by_cases h : (a, b) ∈ D
      · by_cases h' : f a b ≤ α
        · left
          rw [if_pos h, if_pos (h1.mpr ⟨h, h'⟩), if_neg fun h'' => (h2.mp h'').2 h']
          exact ⟨rfl, h', rfl, rfl⟩
        · right; left
          rw [if_pos h, if_neg fun h'' => h' (h1.mp h'').2, if_pos (h2.mpr ⟨h, h'⟩)]
          exact ⟨rfl, not_le.mp h', rfl, rfl⟩
      · right; right
        rw [if_neg h, if_neg fun h'' => h (h1.mp h'').1, if_neg fun h'' => h (h2.mp h'').1]
        exact ⟨rfl, rfl, rfl⟩
    have mem1 : ∀ a b, ind D a b = 1 ↔ (a, b) ∈ D := by
      intro a b; unfold ind; split_ifs with h <;> simp [h]
    -- what happens at a vertex
    have local1 : ∀ a b, (bd (ind D₁) a b = 0 ∧ bd (ind D₂) a b = bd (ind D) a b) ∨
        (bd (ind D₂) a b = 0 ∧ bd (ind D₁) a b = bd (ind D) a b) ∨
        (a = i ∧ ((b = k ∧ ind D (i - 1) (k - 1) = 0 ∧ ind D i (k - 1) = 0) ∨
          (b = l ∧ ind D (i - 1) l = 0 ∧ ind D i l = 0)) ∧ bd (ind D) a b = 0 ∧
          ((bd (ind D₁) a b = 1 ∧ bd (ind D₂) a b = -1) ∨
           (bd (ind D₁) a b = -1 ∧ bd (ind D₂) a b = 1))) := by
      intro a b
      have hbin : -1 ≤ bd (ind D) a b ∧ bd (ind D) a b ≤ 1 := by
        have := hB a b; have := hBD a b; simp only at this; omega
      have u1 := f1 (a - 1) (b - 1)
      have u2 := f1 a (b - 1)
      have u3 := f2 (a - 1) (b - 1)
      have u4 := f2 (a - 1) b
      simp only [sub_add_cancel, sub_left_inj, ← mem1] at u1 u2 u3 u4
      have hc : ∀ b, (if a = i ∧ k ≤ b ∧ b < l then (1 : ℤ) else 0) = 0 ∨
          ((if a = i ∧ k ≤ b ∧ b < l then (1 : ℤ) else 0) = 1 ∧ ind D (a - 1) b = 1 ∧
            ind D a b = 1 ∧ f (a - 1) b = α ∧ f a b = α + 1) := by
        intro b
        split_ifs with h
        · right
          obtain ⟨rfl, h1, h2⟩ := h
          have := hP b h1 h2
          simp only [← mem1] at this
          exact ⟨rfl, this.1, this.2, f3 b h1 h2⟩
        · exact Or.inl rfl
      have := cut_vertex (i3 (a - 1) (b - 1)) (i3 (a - 1) b) (i3 a (b - 1)) (i3 a b)
        u1 u2 u3 u4 (hc (b - 1)) (hc b) (by unfold bd at hbin; exact hbin.1)
        (by unfold bd at hbin; exact hbin.2)
      refine this.imp id (Or.imp id ?_)
      rintro ⟨h1, h2, h5⟩
      have hab : a = i ∧ (b = k ∧ ind D (a - 1) (b - 1) = 0 ∧ ind D a (b - 1) = 0 ∨
          b = l ∧ ind D (a - 1) b = 0 ∧ ind D a b = 0) := by
        rcases h1 with ⟨c1, c2, z1, z2⟩ | ⟨c1, c2, z1, z2⟩
        · by_cases g1 : a = i ∧ k ≤ b - 1 ∧ b - 1 < l
          · refine ⟨g1.1, Or.inr ⟨?_, z1, z2⟩⟩
            by_contra hbl
            rw [if_pos ⟨g1.1, by omega, by omega⟩] at c2; omega
          · rw [if_neg g1] at c1; omega
        · by_cases g1 : a = i ∧ k ≤ b ∧ b < l
          · refine ⟨g1.1, Or.inl ⟨?_, z1, z2⟩⟩
            by_contra hbl
            rw [if_pos ⟨g1.1, by omega, by omega⟩] at c1; omega
          · rw [if_neg g1] at c2; omega
      obtain ⟨rfl, hab⟩ := hab
      refine ⟨rfl, ?_, h2, h5⟩
      rcases hab with ⟨rfl, z⟩ | ⟨rfl, z⟩
      · exact Or.inl ⟨rfl, z⟩
      · exact Or.inr ⟨rfl, z⟩
    -- at most one end is free
    have hfree : ¬ ((ind D (i - 1) (k - 1) = 0 ∧ ind D i (k - 1) = 0) ∧
        (ind D (i - 1) l = 0 ∧ ind D i l = 0)) := by
      rintro ⟨h1, h2⟩
      have a1 := ind01 D (i - 1) (c - 1)
      have a2 := ind01 D (i - 1) c
      have a3 := ind01 D i (c - 1)
      have a4 := ind01 D i c
      rcases hend with rfl | rfl <;> omega
    by_cases hb1 : Bin (fun i k => B i k + bd (ind D₁) i k)
    · exact split D₁ D₂ ne1 ne2 hu hr1 hr2 hb1
    · refine split D₂ D₁ ne2 ne1 (fun x => ⟨(hu x).1.trans or_comm, fun h => (hu x).2 h.symm⟩)
        hr2 hr1 ?_
      -- the first order fails at some free end; it is the only free end
      simp only [Bin, not_forall] at hb1
      obtain ⟨a, b, hab⟩ := hb1
      intro a' b'
      have l1 := local1 a b
      have l2 := local1 a' b'
      have q1 := hB a b
      have q2 := hB a' b'
      have q3 := hBD a b
      have q4 := hBD a' b'
      simp only at hab q3 q4 ⊢
      rcases l1 with l1 | l1 | ⟨rfl, l1, l1', l1''⟩
      · omega
      · omega
      · rcases l2 with l2 | l2 | ⟨rfl, l2, l2', l2''⟩
        · omega
        · omega
        · have : b = b' := by
            rcases l1 with ⟨e, l1⟩ | ⟨e, l1⟩ <;> rcases l2 with ⟨e', l2⟩ | ⟨e', l2⟩
            · rw [e, e']
            · exact absurd ⟨l1, l2⟩ hfree
            · exact absurd ⟨l2, l1⟩ hfree
            · rw [e, e']
          subst this
          omega
  · -- no reflex corner: take a rectangle
    push Not at h3
    have hdiag : ∀ a b, -1 ≤ bd (ind D) a b ∧ bd (ind D) a b ≤ 1 := by
      intro a b
      have := hB a b; have := hBD a b; simp only at this; omega
    obtain ⟨i, j, k, l, hi, hij, hj, hk, hkl, hl, hrow, hbot, htop⟩ :=
      take_rectangle hg (Finset.nonempty_iff_ne_empty.mpr hDne) h3 hdiag
    have mem1 : ∀ a b, ind D a b = 1 ↔ (a, b) ∈ D := by
      intro a b; unfold ind; split_ifs with h <;> simp [h]
    let Q := D.filter fun x => i ≤ x.1 ∧ x.1 < j ∧ k ≤ x.2 ∧ x.2 < l
    let R := D.filter fun x => ¬ (i ≤ x.1 ∧ x.1 < j ∧ k ≤ x.2 ∧ x.2 < l)
    have hQ1 : ∀ a b, i ≤ a → a < j → k ≤ b → b < l → ind Q a b = 1 := by
      intro a b h1 h2 h3 h4
      have hd := (mem1 _ _).mp ((hrow a h1 h2).1 b h3 h4)
      simp only [ind, Q, Finset.mem_filter]
      rw [if_pos ⟨hd, h1, h2, h3, h4⟩]
    have hQ0 : ∀ a b, ¬ (i ≤ a ∧ a < j ∧ k ≤ b ∧ b < l) → ind Q a b = 0 := by
      intro a b h
      simp only [ind, Q, Finset.mem_filter]
      rw [if_neg fun h' => h h'.2]
    have hQR : ∀ a b, ind D a b = ind Q a b + ind R a b := by
      intro a b
      by_cases h : i ≤ a ∧ a < j ∧ k ≤ b ∧ b < l
      · rw [hQ1 a b h.1 h.2.1 h.2.2.1 h.2.2.2, (hrow a h.1 h.2.1).1 b h.2.2.1 h.2.2.2]
        simp only [ind, R, Finset.mem_filter]
        rw [if_neg fun h' => h'.2 h]; rfl
      · rw [hQ0 a b h, zero_add]
        simp only [ind, R, Finset.mem_filter]
        by_cases h' : (a, b) ∈ D
        · rw [if_pos h', if_pos ⟨h', h⟩]
        · rw [if_neg h', if_neg fun h'' => h' h''.1]
    have hv := rectangle_vertex hij hkl hdiag hrow hbot htop hQ1 hQ0
    have hB1 : Bin (fun a b => B a b + bd (ind Q) a b) := by
      intro a b
      have h1 := (hv a b).1
      have h2 := hB a b
      have h3 := hBD a b
      simp only at h3 ⊢
      rcases h1 with h1 | h1 <;> rw [h1]
      · rw [add_zero]; exact h2
      · exact h3
    have hstep : StepZ p q B (fun a b => B a b + bd (ind Q) a b) := by
      have w1 := (hv i k).2
      have w2 := (hv i l).2
      have w3 := (hv j k).2
      have w4 := (hv j l).2
      simp only [hij.ne, hij.ne', hkl.ne, hkl.ne', and_true, and_false, or_true, or_false,
        if_true, if_false] at w1 w2 w3 w4
      have v1 := hB i k; have v2 := hB i l; have v3 := hB j k; have v4 := hB j l
      have x1 := hB1 i k; have x2 := hB1 i l; have x3 := hB1 j k; have x4 := hB1 j l
      simp only [w1, w2, w3, w4] at x1 x2 x3 x4
      have y1 : B i k = 0 := by omega
      have y2 : B i l = 1 := by omega
      have y3 : B j k = 1 := by omega
      have y4 : B j l = 0 := by omega
      refine ⟨i, j, k, l, hi, hij, hj, hk, hkl, hl, y1, y2, y3, y4, ?_⟩
      funext a b
      rw [(hv a b).2]
      split_ifs with h h'
      · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [y1]; rfl
        · rw [y4]; rfl
      · rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [y2]; rfl
        · rw [y3]; rfl
      · rw [add_zero]
    have hik : (i, k) ∈ D := (mem1 _ _).mp ((hrow i le_rfl hij).1 k le_rfl hkl)
    have hcard : R.card < D.card := Finset.card_lt_card (Finset.filter_ssubset.mpr
      ⟨(i, k), hik, by simp only [not_not]; exact ⟨le_rfl, hij, le_rfl, hkl⟩⟩)
    have hRf : HoleFree R := by
      refine hD.sub hg (Finset.filter_subset _ _) fun a b h1 h2 h3 => ?_
      simp only [R, Finset.mem_filter] at h2 h3
      have h4 := not_not.mp fun h => h2 ⟨h1, h⟩
      have h5 := h3.2
      have h6 : b + 1 = l := by omega
      have h7 := (hrow a h4.1 h4.2.1).2.2
      have h8 := (mem1 _ _).mpr h3.1
      rw [h6] at h8; omega
    have e : (fun a b => B a b + bd (ind Q) a b + bd (ind R) a b) =
        fun a b => B a b + bd (ind D) a b := by
      funext a b; simp only [bd, hQR]; ring
    have r2 := ih R (by omega) (fun a b => B a b + bd (ind Q) a b)
      (fun x hx => hg x (Finset.mem_filter.mp hx).1) hRf hB1 (by rw [e]; exact hBD)
    rw [e] at r2
    exact .head hstep r2

end Plane3
/-! ## 9. Theorem 1 on the whole plane -/

section Main

theorem holeFree_of_drains {p q : ℕ} {T : ℤ → ℤ → ℤ} (h0 : ∀ i k, 0 ≤ T i k) (hT : Drains T)
    {D : Finset Cell} (hg : ∀ x ∈ D, InGrid p q x)
    (hb : ∀ x ∈ D, ∀ y, y ∉ D → Neighbour x y → T y.1 y.2 < T x.1 x.2) : HoleFree D := by
  intro x hx
  by_contra hj
  refine no_basin (p := p) (q := q) h0 hT {z | z ∉ D ∧ ¬ Joined {z | z ∉ D} z (-1, -1)}
    ?_ ?_ x ⟨hx, hj⟩
  · rintro z ⟨h1, h2⟩
    by_contra hz
    exact h2 ((outside_joined p q z hz).mono (S := {z | ¬ InGrid p q z}) (S' := {z | z ∉ D})
      fun w hw hw' => hw (hg w hw'))
  · rintro z ⟨h1, h2⟩ y hy hn
    by_cases hyD : y ∈ D
    · exact hb y hyD z h1 hn.symm
    · exact absurd (Relation.ReflTransGen.head ⟨h1, hyD, hn⟩
        (not_not.mp fun h => hy ⟨hyD, h⟩)) h2

theorem drains_lower {p q : ℕ} {T : ℤ → ℤ → ℤ} (h0 : ∀ i k, 0 ≤ T i k) (hT : Drains T)
    (hs : Supp p q T) {D : Finset Cell} (hg : ∀ x ∈ D, InGrid p q x)
    (hb : ∀ x ∈ D, ∀ y, y ∉ D → Neighbour x y → T y.1 y.2 < T x.1 x.2) :
    Drains fun i k => T i k - ind D i k := by
  intro L hL x hx
  by_contra hj
  refine no_basin (p := p) (q := q) h0 hT
    {z | T z.1 z.2 - ind D z.1 z.2 ≤ L ∧
      ¬ Joined {z | T z.1 z.2 - ind D z.1 z.2 ≤ L} z (-1, -1)} ?_ ?_ x ⟨hx, hj⟩
  · rintro z ⟨h1, h2⟩
    by_contra hz
    refine h2 ((outside_joined p q z hz).mono (S := {z | ¬ InGrid p q z}) fun w hw => ?_)
    have e1 := hs w.1 w.2 hw
    have e2 := (ind01 D w.1 w.2).resolve_left fun h => hw (hg w h.1)
    simp only [Set.mem_ofPred_eq, e1, e2.2]; omega
  · rintro z ⟨h1, h2⟩ y hy hn
    have h3 : L < T y.1 y.2 - ind D y.1 y.2 := by
      by_contra h3
      have h3 := not_lt.mp h3
      exact h2 (Relation.ReflTransGen.head ⟨h1, h3, hn⟩ (not_not.mp fun h => hy ⟨h3, h⟩))
    rcases ind01 D z.1 z.2 with ⟨d1, e1⟩ | ⟨d1, e1⟩ <;>
      rcases ind01 D y.1 y.2 with ⟨d2, e2⟩ | ⟨d2, e2⟩ <;> rw [e1] at h1 <;> rw [e2] at h3
    · omega
    · have := hb z d1 y d2 hn; omega
    · omega
    · omega

/-- Theorem 1 for matrices and landscapes on the whole plane. -/
theorem reach_plane (p q : ℕ) : ∀ (n : ℕ) (A T : ℤ → ℤ → ℤ),
    ∑ x ∈ gridF p q, (T x.1 x.2).toNat ≤ n → Bin A → Bin (fun i k => A i k + bd T i k) →
    (∀ i k, 0 ≤ T i k) → Supp p q T → Drains T →
    ReachZ p q A (fun i k => A i k + bd T i k) := by
  intro n
  induction n with
  | zero =>
      intro A T hn _ _ h0 hs _
      have hz : ∀ i k, T i k = 0 := by
        intro i k
        by_cases h : InGrid p q (i, k)
        · have h1 := Finset.sum_eq_zero_iff.mp (Nat.le_zero.mp hn) (i, k) (mem_gridF.mpr h)
          have := h0 i k
          simp only at h1; omega
        · exact hs i k h
      have : (fun i k => A i k + bd T i k) = A := by funext i k; simp [bd, hz]
      rw [this]; exact .refl
  | succ n ih =>
      intro A T hn hA hAT h0 hs hT
      by_cases hne : ∃ i k, T i k ≠ 0
      · obtain ⟨D, hDne, hg, h1, hb, hbin⟩ := find_region hA hAT h0 hs hT hne
        have r1 := reach_region p q D.card D le_rfl A hg (holeFree_of_drains h0 hT hg hb) hA hbin
        have e : (fun i k => A i k + bd (ind D) i k + bd (fun i k => T i k - ind D i k) i k) =
            fun i k => A i k + bd T i k := by
          funext i k; simp only [bd]; ring
        have r2 := ih (fun i k => A i k + bd (ind D) i k) (fun i k => T i k - ind D i k) ?_ hbin
          (by rw [e]; exact hAT) ?_ ?_ (drains_lower h0 hT hs hg hb)
        · rw [e] at r2; exact r1.trans r2
        · have : ∑ x ∈ gridF p q, (T x.1 x.2 - ind D x.1 x.2).toNat <
              ∑ x ∈ gridF p q, (T x.1 x.2).toNat := by
            refine Finset.sum_lt_sum (fun x _ => ?_) ?_
            · rcases ind01 D x.1 x.2 with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> omega
            · obtain ⟨x, hx⟩ := hDne
              refine ⟨x, mem_gridF.mpr (hg x hx), ?_⟩
              have h2 := h1 x hx
              rcases ind01 D x.1 x.2 with ⟨_, h⟩ | ⟨h', _⟩
              · rw [h]; omega
              · exact absurd hx h'
          omega
        · intro i k
          have := h0 i k
          rcases ind01 D i k with ⟨h, h'⟩ | ⟨_, h'⟩
          · have := h1 _ h; simp only at this; omega
          · omega
        · intro i k hik
          have := hs i k hik
          rcases ind01 D i k with ⟨h, h'⟩ | ⟨_, h'⟩
          · exact absurd (hg _ h) hik
          · simp only; omega
      · push Not at hne
        have : (fun i k => A i k + bd T i k) = A := by funext i k; simp [bd, hne]
        rw [this]; exact .refl

/-! ## 10. Back to `p × q` matrices -/

/-- A matrix as a function on the whole plane, `0` outside. -/
def ext (A : ZeroOne p q) (i k : ℤ) : ℤ :=
  if h : (0 ≤ i ∧ i < p) ∧ (0 ≤ k ∧ k < q) then
    (((A ⟨i.toNat, by omega⟩ ⟨k.toNat, by omega⟩ : Fin 2) : ℕ) : ℤ) else 0

theorem ext_coe (A : ZeroOne p q) (a : Fin p) (b : Fin q) :
    ext A ((a : ℕ) : ℤ) ((b : ℕ) : ℤ) = (((A a b : Fin 2) : ℕ) : ℤ) := by
  have h : (0 ≤ ((a : ℕ) : ℤ) ∧ ((a : ℕ) : ℤ) < p) ∧ (0 ≤ ((b : ℕ) : ℤ) ∧ ((b : ℕ) : ℤ) < q) := by
    have := a.2; have := b.2; omega
  unfold ext
  rw [dif_pos h]
  congr 2

theorem exists_fin {n : ℕ} {i : ℤ} (h : 0 ≤ i ∧ i < n) : ∃ a : Fin n, i = ((a : ℕ) : ℤ) :=
  ⟨⟨i.toNat, by omega⟩, by simp only; omega⟩

theorem ext_bin (A : ZeroOne p q) : Bin (ext A) := by
  intro i k
  unfold ext
  split_ifs with h
  · have := (A ⟨i.toNat, by omega⟩ ⟨k.toNat, by omega⟩).2; omega
  · exact Or.inl rfl

theorem ext_injective {A B : ZeroOne p q} (h : ext A = ext B) : A = B := by
  funext a b
  have := congrFun (congrFun h ((a : ℕ) : ℤ)) ((b : ℕ) : ℤ)
  rw [ext_coe, ext_coe] at this
  exact Fin.ext (by omega)

theorem step_back {A : ZeroOne p q} {B : ℤ → ℤ → ℤ} (h : StepZ p q (ext A) B) :
    ∃ A₁, PositiveSwitch A A₁ ∧ B = ext A₁ := by
  obtain ⟨i, j, k, l, h1, h2, h3, h4, h5, h6, e1, e2, e3, e4, hB⟩ := h
  obtain ⟨i, rfl⟩ := exists_fin (n := p) (i := i) (by omega)
  obtain ⟨j, rfl⟩ := exists_fin (n := p) (i := j) (by omega)
  obtain ⟨k, rfl⟩ := exists_fin (n := q) (i := k) (by omega)
  obtain ⟨l, rfl⟩ := exists_fin (n := q) (i := l) (by omega)
  rw [ext_coe] at e1 e2 e3 e4
  refine ⟨switchAt A i j k l, ⟨i, j, k, l, Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega),
    Fin.ext (by simp; omega), Fin.ext (by simp; omega), Fin.ext (by simp; omega),
    Fin.ext (by simp; omega), rfl⟩, ?_⟩
  rw [hB]
  funext a b
  by_cases h : (0 ≤ a ∧ a < p) ∧ (0 ≤ b ∧ b < q)
  · obtain ⟨a, rfl⟩ := exists_fin h.1
    obtain ⟨b, rfl⟩ := exists_fin h.2
    rw [ext_coe, ext_coe]
    unfold switchAt
    simp only [Nat.cast_inj, ← Fin.ext_iff]
    split_ifs <;> simp
  · have := i.2; have := j.2; have := k.2; have := l.2
    rw [if_neg (by omega), if_neg (by omega)]
    unfold ext
    rw [dif_neg h, dif_neg h]

theorem reach_back {A A' : ZeroOne p q} (h : ReachZ p q (ext A) (ext A')) : Reach A A' := by
  have key : ∀ B, ReachZ p q (ext A) B → ∃ A₁, Reach A A₁ ∧ B = ext A₁ := by
    intro B hB
    induction hB with
    | refl => exact ⟨A, .refl, rfl⟩
    | tail _ hs ih =>
        obtain ⟨A₁, hr, rfl⟩ := ih
        obtain ⟨A₂, hs', e⟩ := step_back hs
        exact ⟨A₂, hr.tail hs', e⟩
  obtain ⟨A₁, hr, e⟩ := key _ h
  rw [ext_injective e]; exact hr

/-- With zero row and column sums the partial sums are zero outside the grid. -/
theorem height_eq_sum {M : Matrix (Fin p) (Fin q) ℤ} (hM : ZeroMargins M) (i k : ℤ) :
    height M (i, k) = ∑ a : Fin p, ∑ b : Fin q,
      if ((a : ℕ) : ℤ) ≤ i ∧ ((b : ℕ) : ℤ) ≤ k then M a b else 0 := by
  unfold height
  split_ifs with h
  · rfl
  · symm
    by_cases hi : 0 ≤ i
    · by_cases hk : 0 ≤ k
      · by_cases hi' : i + 1 < p
        · have hk' : ¬ k + 1 < q := fun h' => h ⟨hi, hi', hk, h'⟩
          refine Finset.sum_eq_zero fun a _ => ?_
          by_cases ha : ((a : ℕ) : ℤ) ≤ i
          · rw [← hM.1 a]
            refine Finset.sum_congr rfl fun b _ => if_pos ⟨ha, ?_⟩
            have := b.2; omega
          · exact Finset.sum_eq_zero fun b _ => if_neg fun h => ha h.1
        · rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun b _ => ?_
          by_cases hb : ((b : ℕ) : ℤ) ≤ k
          · rw [← hM.2 b]
            refine Finset.sum_congr rfl fun a _ => if_pos ⟨?_, hb⟩
            have := a.2; omega
          · exact Finset.sum_eq_zero fun a _ => if_neg fun h => hb h.2
      · exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => if_neg (by omega)
    · exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => if_neg (by omega)

/-- Equation (1) of the paper: `M` at a vertex is the alternating sum of the four heights. -/
theorem bd_height {M : Matrix (Fin p) (Fin q) ℤ} (hM : ZeroMargins M) (i k : ℤ) :
    bd (fun i k => height M (i, k)) i k = ∑ a : Fin p, ∑ b : Fin q,
      if ((a : ℕ) : ℤ) = i ∧ ((b : ℕ) : ℤ) = k then M a b else 0 := by
  simp only [bd, height_eq_sum hM, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> omega

theorem bd_height_coe {M : Matrix (Fin p) (Fin q) ℤ} (hM : ZeroMargins M) (a : Fin p)
    (b : Fin q) : bd (fun i k => height M (i, k)) ((a : ℕ) : ℤ) ((b : ℕ) : ℤ) = M a b := by
  rw [bd_height hM, Finset.sum_eq_single a, Finset.sum_eq_single b]
  · simp
  · intro b' _ h; rw [if_neg]; rintro ⟨_, h'⟩; exact h (Fin.ext (by omega))
  · simp
  · intro a' _ h; refine Finset.sum_eq_zero fun b' _ => if_neg ?_
    rintro ⟨h', _⟩; exact h (Fin.ext (by omega))
  · simp

theorem bd_height_out {M : Matrix (Fin p) (Fin q) ℤ} (hM : ZeroMargins M) {i k : ℤ}
    (h : ¬ ((0 ≤ i ∧ i < p) ∧ (0 ≤ k ∧ k < q))) :
    bd (fun i k => height M (i, k)) i k = 0 := by
  rw [bd_height hM]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => if_neg ?_
  have := a.2; have := b.2; omega

theorem ext_add_bd {A A' : ZeroOne p q} (hM : ZeroMargins (diff A A')) :
    (fun i k => ext A i k + bd (fun i k => height (diff A A') (i, k)) i k) = ext A' := by
  funext i k
  by_cases h : (0 ≤ i ∧ i < p) ∧ (0 ≤ k ∧ k < q)
  · obtain ⟨a, rfl⟩ := exists_fin h.1
    obtain ⟨b, rfl⟩ := exists_fin h.2
    simp only [bd_height_coe hM, ext_coe, diff]; ring
  · simp only [bd_height_out hM h]
    unfold ext
    rw [dif_neg h, dif_neg h]; rfl

/-- **Theorem 1 (landscapes without pits).**  Let `A` and `A'` be (0,1)-matrices of any size
with equal row sums and equal column sums.  If no height of `A' - A` is negative and there are
no pits, then `A → A'`. -/
theorem theorem1_noPits {A A' : ZeroOne p q} (hM : ZeroMargins (diff A A'))
    (h1 : CondI (diff A A')) (h2 : NoPits (diff A A')) : Reach A A' := by
  refine reach_back ?_
  rw [← ext_add_bd hM]
  refine reach_plane p q _ (ext A) (fun i k => height (diff A A') (i, k)) le_rfl (ext_bin A)
    (by rw [ext_add_bd hM]; exact ext_bin A') (fun i k => h1 _) ?_ ?_
  · intro i k h; exact if_neg h
  · intro L hL x hx
    exact h2 L hL x hx _ (by simp [height, InGrid, hL])

/-- `A → A'` implies that `A` and `A'` have the same row sums and the same column sums. -/
theorem zeroMargins_of_reach {A A' : ZeroOne p q} (h : Reach A A') :
    ZeroMargins (diff A A') := by
  induction h with
  | refl => rw [diff_self]; constructor <;> intro <;> simp
  | @tail B C _ hs ih =>
      obtain ⟨i, j, k, l, hij, hkl, a1, a2, a3, a4, hB⟩ := hs
      rw [diff_trans A B C]
      constructor
      · intro a
        simp only [Matrix.add_apply, Finset.sum_add_distrib, ih.1 a, zero_add,
          diff_switch hij hkl a1 a2 a3 a4 hB, ← Finset.mul_sum, Finset.sum_sub_distrib]
        simp
      · intro b
        simp only [Matrix.add_apply, Finset.sum_add_distrib, ih.2 b, zero_add,
          diff_switch hij hkl a1 a2 a3 a4 hB, ← Finset.sum_mul, Finset.sum_sub_distrib]
        simp

/-- At most three rows or at most three columns: there are no pits, because every cell of the
grid has a neighbour outside. -/
theorem noPits_of_small (h : p ≤ 3 ∨ q ≤ 3) (M : Matrix (Fin p) (Fin q) ℤ) : NoPits M := by
  intro L hL
  have out : ∀ z, ¬ InGrid p q z → height M z ≤ L := fun z hz => by
    unfold height; rw [if_neg hz]; exact hL
  have key : ∀ x, height M x ≤ L → Joined {x | height M x ≤ L} x (-1, -1) := by
    intro x hx
    have o : ∀ z, ¬ InGrid p q z → Joined {x | height M x ≤ L} z (-1, -1) := fun z hz =>
      (outside_joined p q z hz).mono (S := {z | ¬ InGrid p q z}) fun w hw => out w hw
    by_cases hg : InGrid p q x
    · obtain ⟨i, k⟩ := x
      have : ∃ y, ¬ InGrid p q y ∧ Neighbour (i, k) y := by
        simp only [InGrid] at hg
        rcases h with h | h
        · by_cases hi : i = 0
          · exact ⟨(i - 1, k), by simp only [InGrid]; omega, by simp [Neighbour]⟩
          · exact ⟨(i + 1, k), by simp only [InGrid]; omega, by simp [Neighbour]⟩
        · by_cases hi : k = 0
          · exact ⟨(i, k - 1), by simp only [InGrid]; omega, by simp [Neighbour]⟩
          · exact ⟨(i, k + 1), by simp only [InGrid]; omega, by simp [Neighbour]⟩
      obtain ⟨y, hy, hn⟩ := this
      exact .head ⟨hx, out y hy, hn⟩ (o y hy)
    · exact o x hg
  intro x hx y hy
  exact (key x hx).trans (key y hy).symm

/-- **Corollary 3.**  With at most three rows or at most three columns, `A → A'` holds if and only
if the row and column sums agree and no height is negative: the Bruhat order and the secondary
Bruhat order coincide. -/
theorem corollary3 (h : p ≤ 3 ∨ q ≤ 3) (A A' : ZeroOne p q) :
    Reach A A' ↔ ZeroMargins (diff A A') ∧ CondI (diff A A') :=
  ⟨fun hr => ⟨zeroMargins_of_reach hr, condI_of_reach hr⟩,
    fun ⟨h1, h2⟩ => theorem1_noPits h1 h2 (noPits_of_small h _)⟩

/-! ## 11. Condition (ii) and pits -/

/-- One half of the paper's Lemma 5: if there are no pits, then (ii) holds. -/
theorem condII_of_noPits {M : Matrix (Fin p) (Fin q) ℤ} (h : NoPits M) : CondII M := by
  intro L hL x hx
  have hK : ∀ y, Joined {z | L ≤ height M z} x y → L ≤ height M y := by
    intro y hy
    rcases Relation.ReflTransGen.cases_tail hy with e | ⟨c, -, hc⟩
    · rw [e]; exact hx
    · exact hc.2.1
  have low : ∀ y, height M y ≤ L - 1 →
      Joined {y | ¬ Joined {z | L ≤ height M z} x y} y (-1, -1) := by
    intro y hy
    refine (h (L - 1) (by omega) y hy (-1, -1) (by simp [height, InGrid]; omega)).mono ?_
    intro z hz hz'
    have := hK z hz'
    simp only [Set.mem_ofPred_eq] at hz; omega
  have key : ∀ n : ℕ, ∀ i k : ℤ, (q : ℤ) ≤ k + n → ¬ Joined {z | L ≤ height M z} x (i, k) →
      Joined {y | ¬ Joined {z | L ≤ height M z} x y} (i, k) (-1, -1) := by
    intro n
    induction n with
    | zero =>
        intro i k hk _
        refine low _ ?_
        have : ¬ InGrid p q (i, k) := by simp only [InGrid]; push_cast at hk; omega
        unfold height; rw [if_neg this]; omega
    | succ n ih =>
        intro i k hk hx'
        by_cases hD : L ≤ height M (i, k)
        · have h1 : ¬ Joined {z | L ≤ height M z} x (i, k + 1) := fun hj =>
            hx' (hj.tail ⟨hK _ hj, hD, by simp [Neighbour]⟩)
          exact .head ⟨hx', h1, by simp [Neighbour]⟩ (ih i (k + 1) (by push_cast at hk; omega) h1)
        · exact low _ (by omega)
  have key' : ∀ y, ¬ Joined {z | L ≤ height M z} x y →
      Joined {y | ¬ Joined {z | L ≤ height M z} x y} y (-1, -1) := by
    rintro ⟨i, k⟩ hy
    exact key (q - k).toNat i k (by omega) hy
  intro y hy z hz
  exact (key' y hy).trans (key' z hz).symm

/-- Two sets of cells which do not touch, not even at a corner, and which both leave the rest of
the plane connected, leave it connected together. -/
theorem union_of_two {X K : Set Cell} {o : Cell} (hX : ∀ x, x ∉ X → Joined Xᶜ x o)
    (hK : ∀ x, x ∉ K → Joined Kᶜ x o) 
    (hXK : ∀ x ∈ X, ∀ y ∈ K, ¬ (|x.1 - y.1| ≤ 1 ∧ |x.2 - y.2| ≤ 1)) :
    ∀ x, x ∉ X ∪ K → Joined (X ∪ K)ᶜ x o := by
  classical
  intro x hx
  by_contra hj
  let u : ℤ → ℤ → ℤ := fun i k =>
    if (i, k) ∉ X ∪ K ∧ ¬ Joined (X ∪ K)ᶜ (i, k) o then 1 else 0
  have hu : ∀ a b : Cell, a ∉ X ∪ K → b ∉ X ∪ K → Neighbour a b → u a.1 a.2 = u b.1 b.2 := by
    intro a b ha hb hn
    have : Joined (X ∪ K)ᶜ a o ↔ Joined (X ∪ K)ᶜ b o :=
      ⟨fun h => .head ⟨hb, ha, hn.symm⟩ h, fun h => .head ⟨ha, hb, hn⟩ h⟩
    simp only [u, ha, hb, this]
  let H : ℤ → ℤ → ℤ := fun i k =>
    if (i, k) ∈ K ∨ (i, k + 1) ∈ K then u i (k + 1) - u i k else 0
  let V : ℤ → ℤ → ℤ := fun i k =>
    if (i, k) ∈ K ∨ (i + 1, k) ∈ K then u (i + 1) k - u i k else 0
  -- `H, V` are the differences of `u` at all edges of cells not in `X`
  have eH : ∀ i k, (i, k) ∉ X → (i, k + 1) ∉ X → H i k = u i (k + 1) - u i k := by
    intro i k h1 h2
    simp only [H]
    split_ifs with h
    · rfl
    · rw [not_or] at h
      have := hu (i, k) (i, k + 1) (by simp [h1, h.1]) (by simp [h2, h.2]) (by simp [Neighbour])
      simp only at this; omega
  have eV : ∀ i k, (i, k) ∉ X → (i + 1, k) ∉ X → V i k = u (i + 1) k - u i k := by
    intro i k h1 h2
    simp only [V]
    split_ifs with h
    · rfl
    · rw [not_or] at h
      have := hu (i, k) (i + 1, k) (by simp [h1, h.1]) (by simp [h2, h.2]) (by simp [Neighbour])
      simp only at this; omega
  obtain ⟨φ, f1, f2⟩ := potential H V (by
    intro i k
    by_cases h : (i - 1, k - 1) ∈ K ∨ (i - 1, k) ∈ K ∨ (i, k - 1) ∈ K ∨ (i, k) ∈ K
    · have hnX : ∀ a b : ℤ, (a = i - 1 ∨ a = i) → (b = k - 1 ∨ b = k) → (a, b) ∉ X := by
        intro a b ha hb hab
        rcases h with h | h | h | h <;> refine hXK _ hab _ h ?_ <;> simp only [abs_le] <;> omega
      have a1 := eH (i - 1) (k - 1) (hnX _ _ (by simp) (by simp)) (hnX _ _ (by simp) (by simp))
      have a2 := eH i (k - 1) (hnX _ _ (by simp) (by simp)) (hnX _ _ (by simp) (by simp))
      have a3 := eV (i - 1) (k - 1) (hnX _ _ (by simp) (by simp)) (hnX _ _ (by simp) (by simp))
      have a4 := eV (i - 1) k (hnX _ _ (by simp) (by simp)) (hnX _ _ (by simp) (by simp))
      simp only [sub_add_cancel] at a1 a2 a3 a4
      rw [a1, a2, a3, a4]; ring
    · simp only [not_or] at h
      simp [H, V, h.1, h.2.1, h.2.2.1, h.2.2.2])
  have c1 : ∀ x, x ∉ K → φ x.1 x.2 = φ o.1 o.2 := by
    intro x hx
    have := hK x hx
    clear hj
    induction this using Relation.ReflTransGen.head_induction_on with
    | refl => rfl
    | @head a c h' _ ih =>
        rw [← ih h'.2.1]
        obtain ⟨h1, h2, hn⟩ := h'
        obtain ⟨i, k⟩ := a
        obtain ⟨j, l⟩ := c
        simp only [Neighbour] at hn
        rcases hn with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
        · have := f1 i k; have e : H i k = 0 := if_neg (not_or.mpr ⟨h1, h2⟩)
          simp only; omega
        · have := f1 i l; have e : H i l = 0 := if_neg (not_or.mpr ⟨h2, h1⟩)
          simp only; omega
        · have := f2 i k; have e : V i k = 0 := if_neg (not_or.mpr ⟨h1, h2⟩)
          simp only; omega
        · have := f2 j k; have e : V j k = 0 := if_neg (not_or.mpr ⟨h2, h1⟩)
          simp only; omega
  have c2 : ∀ x, x ∉ X → u x.1 x.2 - φ x.1 x.2 = u o.1 o.2 - φ o.1 o.2 := by
    intro x hx
    have := hX x hx
    clear hj
    induction this using Relation.ReflTransGen.head_induction_on with
    | refl => rfl
    | @head a c h' _ ih =>
        rw [← ih h'.2.1]
        obtain ⟨h1, h2, hn⟩ := h'
        obtain ⟨i, k⟩ := a
        obtain ⟨j, l⟩ := c
        simp only [Neighbour] at hn
        rcases hn with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
        · have := f1 i k; have := eH i k h1 h2
          simp only; omega
        · have := f1 i l; have := eH i l h2 h1
          simp only; omega
        · have := f2 i k; have := eV i k h1 h2
          simp only; omega
        · have := f2 j k; have := eV j k h2 h1
          simp only; omega
  have d1 := c1 x fun h => hx (Or.inr h)
  have d2 := c2 x fun h => hx (Or.inl h)
  have d3 : u o.1 o.2 = 0 := if_neg fun h => h.2 .refl
  have d4 : u x.1 x.2 = 1 := if_pos ⟨hx, hj⟩
  omega

/-- The other half of the paper's Lemma 5: (ii) implies that there are no pits. -/
theorem noPits_of_condII {M : Matrix (Fin p) (Fin q) ℤ}
    (he : ∀ i k, M i k = -1 ∨ M i k = 0 ∨ M i k = 1) (hM : ZeroMargins M) (h : CondII M) :
    NoPits M := by
  classical
  intro L hL
  let P : Set Cell := {z | L + 1 ≤ height M z}
  have hPg : ∀ z ∈ P, InGrid p q z := by
    intro z hz
    by_contra hg
    have : height M z = 0 := if_neg hg
    simp only [P, Set.mem_ofPred_eq] at hz; omega
  have ho : ((-1, -1) : Cell) ∉ P := fun hz => by have := hPg _ hz; simp [InGrid] at this
  have hKP : ∀ x ∈ P, ∀ y, Joined P x y → y ∈ P := by
    intro x hx y hy
    rcases Relation.ReflTransGen.cases_tail hy with e | ⟨c, -, hc⟩
    · rw [e]; exact hx
    · exact hc.2.1
  have hbd : ∀ i k, -1 ≤ bd (fun i k => height M (i, k)) i k ∧
      bd (fun i k => height M (i, k)) i k ≤ 1 := by
    intro i k
    by_cases h : (0 ≤ i ∧ i < p) ∧ (0 ≤ k ∧ k < q)
    · obtain ⟨a, rfl⟩ := exists_fin h.1
      obtain ⟨b, rfl⟩ := exists_fin h.2
      rw [bd_height_coe hM]; have := he a b; omega
    · rw [bd_height_out hM h]; omega
  -- cells of `P` that touch at a corner are joined in `P`
  have hdiag : ∀ x ∈ P, ∀ y ∈ P, |x.1 - y.1| ≤ 1 ∧ |x.2 - y.2| ≤ 1 → Joined P x y := by
    rintro ⟨i, k⟩ hx ⟨j, l⟩ hy ⟨h1, h2⟩
    simp only [abs_le] at h1 h2
    by_cases hi : i = j
    · subst hi
      by_cases hk : k = l
      · subst hk; exact .refl
      · exact .single ⟨hx, hy, by simp only [Neighbour, true_and]; omega⟩
    · by_cases hk : k = l
      · exact .single ⟨hx, hy, by simp only [Neighbour]; omega⟩
      · have : (i, l) ∈ P ∨ (j, k) ∈ P := by
          by_contra hc
          rw [not_or] at hc
          have e := hbd (max i j) (max k l)
          simp only [P, Set.mem_ofPred_eq, bd] at *
          rcases (by omega : j = i + 1 ∨ i = j + 1) with rfl | rfl <;>
            rcases (by omega : l = k + 1 ∨ k = l + 1) with rfl | rfl <;>
            simp at e <;> omega
        rcases this with hz | hz
        · exact .head ⟨hx, hz, by simp only [Neighbour, true_and]; omega⟩
            (.single ⟨hz, hy, by simp only [Neighbour, true_and]; omega⟩)
        · exact .head ⟨hx, hz, by simp only [Neighbour, true_and]; omega⟩
            (.single ⟨hz, hy, by simp only [Neighbour, true_and]; omega⟩)
  -- add the components one after the other
  have key : ∀ s : Finset Cell, (∀ x ∈ s, x ∈ P) →
      ∀ y, y ∉ {z | ∃ x ∈ s, Joined P x z} → Joined {z | ∃ x ∈ s, Joined P x z}ᶜ y (-1, -1) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        intro _ y _
        exact (outside_joined 0 0 y (by simp only [InGrid]; push_cast; omega)).mono
          fun z _ => by simp
    | @insert x s _ ih =>
        intro hs
        have ih := ih fun z hz => hs z (Finset.mem_insert_of_mem hz)
        have hxP := hs x (Finset.mem_insert_self x s)
        have e : {z | ∃ x' ∈ insert x s, Joined P x' z} =
            {z | ∃ x ∈ s, Joined P x z} ∪ {z | Joined P x z} := by
          ext z
          simp only [Finset.mem_insert, exists_eq_or_imp, Set.mem_ofPred_eq, Set.mem_union]
          exact or_comm
        by_cases hx : ∃ x' ∈ s, Joined P x' x
        · have : {z | ∃ x' ∈ insert x s, Joined P x' z} = {z | ∃ x ∈ s, Joined P x z} := by
            rw [e]; refine Set.union_eq_left.mpr fun z hz => ?_
            obtain ⟨x', h1, h2⟩ := hx
            exact ⟨x', h1, h2.trans hz⟩
          rw [this]; exact ih
        · rw [e]
          refine union_of_two ih (fun y hy => ?_) ?_
          · refine h (L + 1) (by omega) x hxP y hy (-1, -1) fun hj => ho (hKP x hxP _ hj)
          · rintro y ⟨x', h1, h2⟩ z hz ht
            have hx'P := hs x' (Finset.mem_insert_of_mem h1)
            exact hx ⟨x', h1, (h2.trans (hdiag y (hKP x' hx'P _ h2) z (hKP x hxP _ hz) ht)).trans
              (Joined.symm hz)⟩
  have hfin : {z | ∃ x ∈ (gridF p q).filter (· ∈ P), Joined P x z} = P := by
    ext z
    constructor
    · rintro ⟨x, h1, h2⟩
      exact hKP x (Finset.mem_filter.mp h1).2 _ h2
    · intro hz
      exact ⟨z, Finset.mem_filter.mpr ⟨mem_gridF.mpr (hPg z hz), hz⟩, .refl⟩
  have key := key ((gridF p q).filter (· ∈ P)) fun x hx => (Finset.mem_filter.mp hx).2
  rw [hfin] at key
  have hc : Pᶜ = {x | height M x ≤ L} := by
    ext z; simp only [P, Set.mem_compl_iff, Set.mem_ofPred_eq]; omega
  have key' : ∀ y, height M y ≤ L → Joined {x | height M x ≤ L} y (-1, -1) := by
    intro y hy
    rw [← hc]
    exact key y fun h => by simp only [P, Set.mem_ofPred_eq] at h; omega
  intro x hx y hy
  exact (key' x hx).trans (key' y hy).symm

/-- **Lemma 5 of the paper**: condition (ii) means that there are no pits. -/
theorem condII_iff_noPits {M : Matrix (Fin p) (Fin q) ℤ}
    (he : ∀ i k, M i k = -1 ∨ M i k = 0 ∨ M i k = 1) (hM : ZeroMargins M) :
    CondII M ↔ NoPits M :=
  ⟨noPits_of_condII he hM, condII_of_noPits⟩

theorem diff_entries (A A' : ZeroOne p q) (i : Fin p) (k : Fin q) :
    diff A A' i k = -1 ∨ diff A A' i k = 0 ∨ diff A A' i k = 1 := by
  have := (A i k).2; have := (A' i k).2
  unfold diff; omega

/-- **Theorem 1.**  Let `A` and `A'` be (0,1)-matrices of any size with equal row sums and equal
column sums.  If `A' - A` satisfies (i) and (ii), then `A → A'`. -/
theorem theorem1 {A A' : ZeroOne p q} (hM : ZeroMargins (diff A A'))
    (h1 : CondI (diff A A')) (h2 : CondII (diff A A')) : Reach A A' :=
  theorem1_noPits hM h1 (noPits_of_condII (diff_entries A A') hM h2)

/-- **The "if" half of Conjecture 1 is true.** -/
theorem conjecture1If : Conjecture1If := by
  rintro p q M _ hM ⟨h1, h2⟩ A A' rfl
  exact theorem1 hM h1 h2

end Main
/-! ## 12. Condition (i) in the words of the authors, and the other reading of the conjecture -/

section Literal

/-- The matrix `C_{i,i+1,k,k+1}`: `1 -1 / -1 1` in the rows `i, i+1` and the columns `k, k+1`,
and `0` elsewhere. -/
def unitC (p q : ℕ) (i : Fin (p - 1)) (k : Fin (q - 1)) : Matrix (Fin p) (Fin q) ℤ := fun a b =>
  if ((a : ℕ) = i ∧ (b : ℕ) = k) ∨ ((a : ℕ) = i + 1 ∧ (b : ℕ) = k + 1) then 1
  else if ((a : ℕ) = i ∧ (b : ℕ) = k + 1) ∨ ((a : ℕ) = i + 1 ∧ (b : ℕ) = k) then -1
  else 0

/-- Condition (i) as the authors write it: `M = ∑ t_{ik} C_{i,i+1,k,k+1}` with natural numbers
`t_{ik}`. -/
def CondIAuthors (M : Matrix (Fin p) (Fin q) ℤ) : Prop :=
  ∃ t : Fin (p - 1) → Fin (q - 1) → ℕ, M = ∑ i, ∑ k, (t i k : ℤ) • unitC p q i k

theorem unitC_eq (i : Fin (p - 1)) (k : Fin (q - 1)) (a : Fin p) (b : Fin q) :
    unitC p q i k a b =
      ((if ((a : ℕ) : ℤ) = ((i : ℕ) : ℤ) then 1 else 0) -
        (if ((a : ℕ) : ℤ) - 1 = ((i : ℕ) : ℤ) then 1 else 0)) *
      ((if ((b : ℕ) : ℤ) = ((k : ℕ) : ℤ) then 1 else 0) -
        (if ((b : ℕ) : ℤ) - 1 = ((k : ℕ) : ℤ) then 1 else 0)) := by
  unfold unitC
  have a1 : ((a : ℕ) : ℤ) = ((i : ℕ) : ℤ) ↔ (a : ℕ) = i := by omega
  have a2 : ((a : ℕ) : ℤ) - 1 = ((i : ℕ) : ℤ) ↔ (a : ℕ) = i + 1 := by omega
  have b1 : ((b : ℕ) : ℤ) = ((k : ℕ) : ℤ) ↔ (b : ℕ) = k := by omega
  have b2 : ((b : ℕ) : ℤ) - 1 = ((k : ℕ) : ℤ) ↔ (b : ℕ) = k + 1 := by omega
  simp only [a1, a2, b1, b2]
  by_cases h1 : (a : ℕ) = i <;> by_cases h2 : (a : ℕ) = i + 1 <;>
    by_cases h3 : (b : ℕ) = k <;> by_cases h4 : (b : ℕ) = k + 1 <;>
    first | (exfalso; omega) | simp [h1, h2, h3, h4]

theorem sum_pick {n : ℕ} (F : ℤ → ℤ) (hF : ∀ i : ℤ, ¬ (0 ≤ i ∧ i < n) → F i = 0) (a : ℤ) :
    ∑ i : Fin n, F ((i : ℕ) : ℤ) * (if a = ((i : ℕ) : ℤ) then 1 else 0) = F a := by
  by_cases h : 0 ≤ a ∧ a < n
  · obtain ⟨a, rfl⟩ := exists_fin h
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb
      rw [if_neg, mul_zero]
      intro h; exact hb (Fin.ext (by omega))
    · simp
  · rw [hF a h]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [if_neg, mul_zero]
    have := i.2; omega

/-- For functions `T` on the cells that vanish outside the grid, the combination of the matrices
`C_{i,i+1,k,k+1}` with the coefficients `T` is `bd T`. -/
theorem sum_unitC (T : ℤ → ℤ → ℤ) (hT : Supp p q T) (a : Fin p) (b : Fin q) :
    (∑ i : Fin (p - 1), ∑ k : Fin (q - 1),
      T ((i : ℕ) : ℤ) ((k : ℕ) : ℤ) • unitC p q i k) a b =
      bd T ((a : ℕ) : ℤ) ((b : ℕ) : ℤ) := by
  have inner : ∀ i c : ℤ, ∑ k : Fin (q - 1), T i ((k : ℕ) : ℤ) *
      (if c = ((k : ℕ) : ℤ) then 1 else 0) = T i c := fun i c =>
    sum_pick (T i) (fun k hk => hT i k (by simp only [InGrid]; omega)) c
  have outer : ∀ c d : ℤ, ∑ i : Fin (p - 1), T ((i : ℕ) : ℤ) d *
      (if c = ((i : ℕ) : ℤ) then 1 else 0) = T c d := fun c d =>
    sum_pick (fun i => T i d) (fun i hi => hT i d (by simp only [InGrid]; omega)) c
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, unitC_eq]
  have : ∀ i : Fin (p - 1), ∑ k : Fin (q - 1), T ((i : ℕ) : ℤ) ((k : ℕ) : ℤ) *
      (((if ((a : ℕ) : ℤ) = ((i : ℕ) : ℤ) then 1 else 0) -
        (if ((a : ℕ) : ℤ) - 1 = ((i : ℕ) : ℤ) then 1 else 0)) *
      ((if ((b : ℕ) : ℤ) = ((k : ℕ) : ℤ) then 1 else 0) -
        (if ((b : ℕ) : ℤ) - 1 = ((k : ℕ) : ℤ) then 1 else 0))) =
      (T ((i : ℕ) : ℤ) ((b : ℕ) : ℤ) - T ((i : ℕ) : ℤ) (((b : ℕ) : ℤ) - 1)) *
      ((if ((a : ℕ) : ℤ) = ((i : ℕ) : ℤ) then 1 else 0) -
        (if ((a : ℕ) : ℤ) - 1 = ((i : ℕ) : ℤ) then 1 else 0)) := by
    intro i
    rw [← inner _ ((b : ℕ) : ℤ), ← inner _ (((b : ℕ) : ℤ) - 1), ← Finset.sum_sub_distrib,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp only [this]
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, outer, bd]
  ring

/-- Condition (i) of the authors says: the row and column sums of `M` are zero and no height is
negative. -/
theorem condIAuthors_iff (M : Matrix (Fin p) (Fin q) ℤ) :
    CondIAuthors M ↔ ZeroMargins M ∧ CondI M := by
  constructor
  · rintro ⟨t, ht⟩
    -- the coefficients as a function on the plane
    let T : ℤ → ℤ → ℤ := fun i k => if h : (0 ≤ i ∧ i < (p - 1 : ℕ)) ∧ (0 ≤ k ∧ k < (q - 1 : ℕ))
      then (t ⟨i.toNat, by omega⟩ ⟨k.toNat, by omega⟩ : ℤ) else 0
    have hTs : Supp p q T := fun i k h => dif_neg (by simp only [InGrid] at h; omega)
    have hT0 : ∀ i k, 0 ≤ T i k := by intro i k; simp only [T]; split_ifs <;> omega
    have hTt : ∀ (i : Fin (p - 1)) (k : Fin (q - 1)), T ((i : ℕ) : ℤ) ((k : ℕ) : ℤ) = t i k := by
      intro i k
      simp only [T]
      rw [dif_pos (by have := i.2; have := k.2; omega)]
      congr 2
    have hM : ∀ a b, M a b = bd T ((a : ℕ) : ℤ) ((b : ℕ) : ℤ) := by
      intro a b
      rw [← sum_unitC T hTs a b, ht]
      simp only [hTt]
    -- partial sums of `bd T`
    have tel : ∀ (F : ℤ → ℤ) (n : ℕ) (i : ℤ), F (-1) = 0 → (∀ j, (n : ℤ) ≤ j + 1 → F j = 0) →
        -1 ≤ i → ∑ a : Fin n, (if ((a : ℕ) : ℤ) ≤ i then
          F ((a : ℕ) : ℤ) - F (((a : ℕ) : ℤ) - 1) else 0) = F i := by
      intro F n i h1 h2 hi
      rw [Fin.sum_univ_eq_sum_range (fun a => if (a : ℤ) ≤ i then F a - F ((a : ℤ) - 1) else 0) n]
      have : ∀ m : ℕ, ∑ a ∈ Finset.range m, (if (a : ℤ) ≤ i then F a - F ((a : ℤ) - 1) else 0) =
          F (min i ((m : ℤ) - 1)) := by
        intro m
        induction m with
        | zero => simp only [Finset.range_zero, Finset.sum_empty]
                  rw [show min i (((0 : ℕ) : ℤ) - 1) = -1 by omega, h1]
        | succ m ih =>
            rw [Finset.sum_range_succ, ih]
            by_cases h : (m : ℤ) ≤ i
            · rw [if_pos h, show min i ((m : ℤ) - 1) = (m : ℤ) - 1 by omega,
                show min i (((m + 1 : ℕ) : ℤ) - 1) = m by omega]; ring
            · rw [if_neg h, show min i ((m : ℤ) - 1) = i by omega,
                show min i (((m + 1 : ℕ) : ℤ) - 1) = i by omega, add_zero]
      rw [this]
      by_cases h : i ≤ (n : ℤ) - 1
      · rw [min_eq_left h]
      · rw [min_eq_right (by omega), h2 _ (by omega), h2 i (by omega)]
    have zl : ∀ i, T i (-1) = 0 := fun i => hTs i _ (by simp only [InGrid]; omega)
    have zr : ∀ i k : ℤ, (q : ℤ) ≤ k + 1 → T i k = 0 :=
      fun i k h => hTs i k (by simp only [InGrid]; omega)
    have zt : ∀ k, T (-1) k = 0 := fun k => hTs _ k (by simp only [InGrid]; omega)
    have zb : ∀ i k : ℤ, (p : ℤ) ≤ i + 1 → T i k = 0 :=
      fun i k h => hTs i k (by simp only [InGrid]; omega)
    have psum : ∀ i k, -1 ≤ i → -1 ≤ k → ∑ a : Fin p, ∑ b : Fin q,
        (if ((a : ℕ) : ℤ) ≤ i ∧ ((b : ℕ) : ℤ) ≤ k then M a b else 0) = T i k := by
      intro i k hi hk
      rw [← tel (fun i => T i k) p i (zt k) (fun j hj => zb j k hj) hi]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : ((a : ℕ) : ℤ) ≤ i
      · simp only [ha, true_and, if_true, hM]
        rw [← tel (fun k => T ((a : ℕ) : ℤ) k - T (((a : ℕ) : ℤ) - 1) k) q k
          (by simp only [zl, sub_zero])
          (fun j hj => by simp only [zr _ j hj, sub_zero]) hk]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [bd]
        split_ifs
        · ring
        · rfl
      · simp only [ha, false_and, if_false, Finset.sum_const_zero]
    refine ⟨⟨fun a => ?_, fun b => ?_⟩, fun x => ?_⟩
    · have h := tel (fun k => T ((a : ℕ) : ℤ) k - T (((a : ℕ) : ℤ) - 1) k) q q
          (by simp only [zl, sub_zero])
          (fun j hj => by simp only [zr _ j hj, sub_zero]) (by omega)
      simp only [zr _ (q : ℤ) (by omega), sub_zero] at h
      rw [← h]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [if_pos (by have := b.2; omega), hM]
      simp only [bd]; ring
    · have h := tel (fun i => T i ((b : ℕ) : ℤ) - T i (((b : ℕ) : ℤ) - 1)) p p
          (by simp only [zt, sub_zero])
          (fun j hj => by simp only [zb j _ hj, sub_zero]) (by omega)
      simp only [zb (p : ℤ) _ (by omega), sub_zero] at h
      rw [← h]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [if_pos (by have := a.2; omega), hM]
      simp only [bd]; ring
    · unfold height
      split_ifs with hx
      · simp only [InGrid] at hx
        rw [psum x.1 x.2 (by omega) (by omega)]; exact hT0 _ _
      · exact le_rfl
  · rintro ⟨hM, h⟩
    refine ⟨fun i k => (height M (((i : ℕ) : ℤ), ((k : ℕ) : ℤ))).toNat, ?_⟩
    funext a b
    rw [← bd_height_coe hM a b, ← sum_unitC (fun i k => height M (i, k)) (fun i k h => if_neg h)]
    simp only [Int.toNat_of_nonneg (h _)]

/-- The class `𝓜(R, C)`: row sums `R` and column sums `C`. -/
def InClass (R : Fin p → ℕ) (C : Fin q → ℕ) (A : ZeroOne p q) : Prop :=
  (∀ i, ∑ k, ((A i k : Fin 2) : ℕ) = R i) ∧ (∀ k, ∑ i, ((A i k : Fin 2) : ℕ) = C k)

theorem zeroMargins_iff_class (A A' : ZeroOne p q) :
    ZeroMargins (diff A A') ↔ ∃ R C, InClass R C A ∧ InClass R C A' := by
  simp only [ZeroMargins, diff, Finset.sum_sub_distrib, sub_eq_zero]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨_, _, ⟨fun _ => rfl, fun _ => rfl⟩,
      ⟨fun i => by exact_mod_cast h1 i, fun k => by exact_mod_cast h2 k⟩⟩
  · rintro ⟨R, C, ⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact ⟨fun i => by exact_mod_cast (h3 i).trans (h1 i).symm,
      fun k => by exact_mod_cast (h4 k).trans (h2 k).symm⟩

/-- The "only if" half, read for one fixed class: if some pair of the class `𝓜(R, C)` has the
difference `M`, and `A → A'` for all such pairs of the class, then (i) and (ii) hold. -/
def Conjecture1OnlyIfFixedClass : Prop :=
  ∀ (p q : ℕ) (R : Fin p → ℕ) (C : Fin q → ℕ) (M : Matrix (Fin p) (Fin q) ℤ),
    (∃ A A', InClass R C A ∧ InClass R C A' ∧ diff A A' = M) →
    (∀ A A', InClass R C A → InClass R C A' → diff A A' = M → Reach A A') →
    CondIAuthors M ∧ CondII M

/-- In this reading the "only if" half is false, too.  Known before: Tony Newton, 2026, and the
Lean version of the source by Google DeepMind. -/
theorem not_conjecture1OnlyIfFixedClass : ¬ Conjecture1OnlyIfFixedClass := fun h => by
  have hd : diff (start45 0 0 0 0 0 0 0 0) (target45 0 0 0 0 0 0 0 0) = M45 := by
    funext i k; fin_cases i <;> fin_cases k <;> decide
  obtain ⟨R, C, h1, h2⟩ := (zeroMargins_iff_class _ _).mp (hd ▸ zeroMargins_M45)
  exact not_condII_M45 (h 4 5 R C M45 ⟨_, _, h1, h2, hd⟩
    fun A A' _ _ e => alwaysReach_M45 A A' e).2

/-- **Theorem 1 in the words of the authors**: `A, A'` in one class `𝓜(R, C)`, (i) in the form
`M = ∑ t C`, and (ii). -/
theorem theorem1_authors {R : Fin p → ℕ} {C : Fin q → ℕ} {A A' : ZeroOne p q}
    (hA : InClass R C A) (hA' : InClass R C A') (h1 : CondIAuthors (diff A A'))
    (h2 : CondII (diff A A')) : Reach A A' :=
  theorem1 ((zeroMargins_iff_class A A').mpr ⟨R, C, hA, hA'⟩) ((condIAuthors_iff _).mp h1).2 h2

/-- There are exactly 256 pairs with the difference `M45`. -/
theorem card_pairs_M45 :
    Nat.card {P : ZeroOne 4 5 × ZeroOne 4 5 // diff P.1 P.2 = M45} = 256 := by
  let F : (Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2) →
      {P : ZeroOne 4 5 × ZeroOne 4 5 // diff P.1 P.2 = M45} := fun ⟨a, b, c, d, e, f, g, h⟩ =>
    ⟨(start45 a b c d e f g h, target45 a b c d e f g h), by
      funext i k
      fin_cases i <;> fin_cases k <;> simp [diff, start45, target45, M45]⟩
  have hF : Function.Bijective F := by
    constructor
    · rintro ⟨a, b, c, d, e, f, g, h⟩ ⟨a', b', c', d', e', f', g', h'⟩ hh
      have hh := congrArg (fun P => P.1.1) hh
      have e := fun i k => congrFun (congrFun hh i) k
      have e1 : a = a' := e 0 0
      have e2 : b = b' := e 0 2
      have e3 : c = c' := e 0 3
      have e4 : d = d' := e 1 4
      have e5 := e 2 4
      have e6 : f = f' := e 3 0
      have e7 : g = g' := e 3 2
      have e8 : h = h' := e 3 3
      simp only [F, start45] at e5
      simp only [Prod.mk.injEq]
      exact ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩
    · rintro ⟨⟨A, A'⟩, h⟩
      obtain ⟨h1, h2⟩ := eq_start45 A A' h
      exact ⟨(A 0 0, A 0 2, A 0 3, A 1 4, A 2 4, A 3 0, A 3 2, A 3 3),
        Subtype.ext (Prod.ext h1.symm h2.symm)⟩
  rw [← Nat.card_congr (Equiv.ofBijective F hF)]
  simp [Nat.card_eq_fintype_card]

end Literal

end Checkerboards

#print axioms Checkerboards.theorem2a
#print axioms Checkerboards.card_pairs_M45
#print axioms Checkerboards.not_conjecture1OnlyIf
#print axioms Checkerboards.not_conjecture1OnlyIfFixedClass
#print axioms Checkerboards.not_conjecture1
#print axioms Checkerboards.corollary4_negative
#print axioms Checkerboards.condI_of_reach
#print axioms Checkerboards.zeroMargins_of_reach
#print axioms Checkerboards.theorem1_noPits
#print axioms Checkerboards.theorem1
#print axioms Checkerboards.theorem1_authors
#print axioms Checkerboards.conjecture1If
#print axioms Checkerboards.corollary3
#print axioms Checkerboards.condII_iff_noPits
#print axioms Checkerboards.condIAuthors_iff
#print axioms Checkerboards.only_switch_A₀
#print axioms Checkerboards.only_switch_A₁
