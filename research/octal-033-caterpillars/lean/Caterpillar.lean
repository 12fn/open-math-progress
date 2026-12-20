import Std

/-!
0.33 on subcubic caterpillars. A spine is a word with one optional
tooth slot per site. The same slot number is never used twice in our
tree. Bits for sites no longer in the word are irrelevant.
-/
namespace Cat
abbrev Spine := List (Option Nat)
abbrev Board := Spine × Nat

def bare (m : Nat) : Option Nat → Bool
  | none => true
  | some i => !(m.testBit i)

def two (m : Nat) : Spine → Bool
  | a :: b :: _ => bare m a && bare m b
  | _ => false

inductive Move : Board → Board → Prop where
  | tooth {w : Spine} {m i : Nat} (a : some i ∈ w) (b : m.testBit i = true) :
      Move (w,m) (w,m - 2^i)
  | left {w : Spine} {m : Nat} (h : w ≠ []) : Move (w,m) (w.tail,m)
  | right {w : Spine} {m : Nat} (h : w ≠ []) : Move (w,m) (w.dropLast,m)
  | twoL {w : Spine} {m : Nat} (h : two m w = true) :
      Move (w,m) (w.tail.tail,m)
  | twoR {w : Spine} {m : Nat} (h : two m w.reverse = true) :
      Move (w,m) (w.dropLast.dropLast,m)

-- A finite derivation of the defining mex equation.
inductive Value : Board → Nat → Prop where
  | mex {s : Board} {g : Nat} (f : Board → Nat)
      (sub : ∀ c, Move s c → Value c (f c))
      (present : ∀ i, i < g → ∃ c, Move s c ∧ f c = i)
      (absent : ∀ c, Move s c → f c ≠ g) : Value s g

theorem Value.unique {s g} (a : Value s g) : ∀ {h}, Value s h → g = h := by
  induction a with
  | @mex s g f sub present absent ih =>
    intro h b
    cases b with
    | mex f' sub' present' absent' =>
      have eq : ∀ c, Move s c → f c = f' c := fun c hc => ih c hc (sub' c hc)
      rcases Nat.lt_trichotomy g h with lt|e|gt
      · obtain ⟨c,hc,he⟩ := present' _ lt
        exact False.elim (absent c hc ((eq c hc).trans he))
      · exact e
      · obtain ⟨c,hc,he⟩ := present _ gt
        exact False.elim (absent' c hc ((eq c hc).symm.trans he))

open Classical in
noncomputable def val (s : Board) : Nat :=
  if h : ∃ v, Value s v then h.choose else 0

theorem val_eq {s g} (h : Value s g) : val s = g := by
  have e : ∃ v, Value s v := ⟨g,h⟩
  unfold val
  rw [dif_pos e]
  exact e.choose_spec.unique h

-- Sets of masks as binary numerals, one bit per mask.
def slots : Nat := 15
def W : Nat := 2^slots
def full : Nat := 2^W - 1
def flags (i : Nat) : Nat :=
  if i < slots then (full / (2^(2^i) + 1)) <<< (2^i) else 0

theorem full_bit {m : Nat} (h : m < W) : full.testBit m = true := by
  simp [full, Nat.testBit_two_pow_sub_one, h]

-- The alternating blocks of flags are certified by one shift equation.
theorem flips (i : Fin slots) :
    (flags i ^^^ ((flags i <<< 2^i.val) &&& full)) =
    ((full <<< 2^i.val) &&& full) := by
  revert i
  decide +kernel

theorem flags_bit (i : Nat) {m : Nat} (hm : m < W) :
    (flags i).testBit m = m.testBit i := by
  by_cases hi : i < slots
  · induction m using Nat.strongRecOn with
    | ind m ih =>
      have e := congrArg (fun x : Nat => x.testBit m) (flips ⟨i,hi⟩)
      simp only [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftLeft,
        full_bit hm, Bool.and_true] at e
      have hp : 0 < 2^i := Nat.two_pow_pos i
      by_cases h : m ≥ 2^i
      · have lt : m - 2^i < m := by omega
        rw [ih _ lt (by omega), full_bit (by omega : m - 2^i < W)] at e
        simp only [h, decide_true, Bool.true_and] at e
        have ed : m / 2^i = (m - 2^i) / 2^i + 1 := by
          simpa only [Nat.sub_add_cancel h] using Nat.add_div_right (m-2^i) hp
        rw [Nat.testBit_eq_decide_div_mod_eq (x:=m-2^i)] at e
        rw [Nat.testBit_eq_decide_div_mod_eq (x:=m), ed]
        cases he : (flags i).testBit m <;> simp [he] at e ⊢ <;> omega
      · simp [h] at e
        rw [Nat.testBit_lt_two_pow (by omega : m < 2^i)]
        exact e
  · have hp : W ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega : slots ≤ i)
    rw [Nat.testBit_lt_two_pow (by omega : m < 2^i)]
    simp [flags, hi]


-- A row has one set per Grundy number, zero-padded on the right.
abbrev Row := List Nat
def cell : Row → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, i+1 => cell xs i

def scan (e : Nat → Nat) (a : Nat) : Row → Bool
  | [] => a == 0
  | x :: xs =>
      let b := a &&& e 0
      (x == a ^^^ b) && scan (fun i => e (i+1)) b xs

def Reports (e : Nat → Nat) (xs : Row) (m : Nat) : Prop :=
  ∃ g, (∀ i, (cell xs i).testBit m = true ↔ i = g) ∧
       (∀ i, i < g → (e i).testBit m = true) ∧ (e g).testBit m = false

theorem scan_ok {e a xs} (ok : scan e a xs = true) (m : Nat) :
    (a.testBit m = true → Reports e xs m) ∧
    (a.testBit m = false → ∀ i, (cell xs i).testBit m = false) := by
  induction xs generalizing e a with
  | nil =>
    simp [scan] at ok
    simp [ok, cell]
  | cons x xs ih =>
    simp only [scan, Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨rfl,go⟩ := ok
    obtain ⟨on,off⟩ := ih go
    constructor
    · intro ha
      cases h : (e 0).testBit m with
      | false =>
        specialize off (by simp [Nat.testBit_and, h])
        refine ⟨0,?_,by simp,h⟩
        intro i
        cases i <;> simp [cell,Nat.testBit_xor,Nat.testBit_and,ha,h,off]
      | true =>
        obtain ⟨g,lab,pre,miss⟩ := on (by simp [Nat.testBit_and,ha,h])
        refine ⟨g+1,?_,?_,miss⟩
        · intro i
          cases i <;> simp [cell,Nat.testBit_xor,Nat.testBit_and,ha,h,lab]
        · intro i hi
          cases i with
          | zero => exact h
          | succ i => exact pre i (by omega)
    · intro ha i
      specialize off (by simp [Nat.testBit_and, ha])
      cases i <;> simp [cell,Nat.testBit_xor,Nat.testBit_and,ha,off]

def free : Option Nat → Nat
  | none => full
  | some i => full ^^^ flags i
def pair : Spine → Nat
  | a :: b :: _ => free a &&& free b
  | _ => 0

theorem free_ok {m} (hm : m < W) (a : Option Nat) :
    (free a).testBit m = bare m a := by
  cases a <;> simp [free,bare,Nat.testBit_xor,full_bit hm,flags_bit _ hm]

theorem pair_ok {m} (hm : m < W) (w : Spine) :
    (pair w).testBit m = two m w := by
  match w with
  | [] | [_] => simp [pair,two]
  | _::_::_ => simp [pair,two,Nat.testBit_and,free_ok hm]

def leaves (x : Nat) : Spine → Nat
  | [] => 0
  | none :: w => leaves x w
  | some i :: w => ((x <<< 2^i) &&& flags i) ||| leaves x w

theorem leaves_ok {m} (hm : m < W) (x : Nat) (w : Spine) :
    (leaves x w).testBit m = true ↔
      ∃ i, some i ∈ w ∧ m.testBit i = true ∧ x.testBit (m-2^i) = true := by
  induction w with
  | nil => simp [leaves]
  | cons a w ih =>
    cases a with
    | none => simp [leaves,ih]
    | some i =>
      simp only [leaves,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft,
        flags_bit _ hm,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
        ih,List.mem_cons,Option.some.injEq]
      constructor
      · rintro (⟨⟨_,xok⟩,bit⟩|⟨j,h,b,t⟩)
        · exact ⟨i,.inl rfl,bit,xok⟩
        · exact ⟨j,.inr h,b,t⟩
      · rintro ⟨j,rfl|h,b,t⟩
        · exact .inl ⟨⟨Nat.ge_two_pow_of_testBit b,t⟩,b⟩
        · exact .inr ⟨j,h,b,t⟩

def options (w : Spine) (x l r ll rr : Row) (i : Nat) : Nat :=
  leaves (cell x i) w ||| cell l i ||| cell r i |||
    (pair w &&& cell ll i) ||| (pair w.reverse &&& cell rr i)

def Label (w : Spine) (m : Nat) (x : Row) : Prop :=
  ∃ g, Value (w,m) g ∧ ∀ i, (cell x i).testBit m = true ↔ i = g

def Good (w : Spine) (x : Row) : Prop := ∀ m, m < W → Label w m x

theorem Label.bit {w m x} (h : Label w m x) (i : Nat) :
    (cell x i).testBit m = true ↔ val (w,m) = i := by
  obtain ⟨g,hg,lab⟩ := h
  rw [lab, val_eq hg, eq_comm]

theorem Label.valid {w m x} (h : Label w m x) : Value (w,m) (val (w,m)) := by
  obtain ⟨g,hg,_⟩ := h
  rw [val_eq hg]
  exact hg

theorem empty : Good [] [full] := by
  intro m hm
  refine ⟨0,.mex (fun _ => 0) ?_ ?_ ?_,?_⟩
  · intro c hc
    cases hc <;> simp_all [two]
  · simp
  · intro c hc
    cases hc <;> simp_all [two]
  · intro i
    cases i <;> simp [cell,full_bit hm]

theorem decrease {m i : Nat} (h : m.testBit i = true) : m - 2^i < m := by
  have := Nat.ge_two_pow_of_testBit h
  have := Nat.two_pow_pos i
  omega

theorem step {w : Spine} {x l r ll rr : Row}
    (ne : w ≠ [])
    (L : Good w.tail l) (R : Good w.dropLast r)
    (LL : Good w.tail.tail ll) (RR : Good w.dropLast.dropLast rr)
    (ok : scan (options w x l r ll rr) full x = true) : Good w x := by
  intro m hm
  induction m using Nat.strongRecOn with
  | ind m ih =>
    have ltbit (i) (h : m.testBit i = true) : Label w (m - 2^i) x :=
      ih _ (decrease h) (Nat.lt_trans (decrease h) hm)
    have valid (c) (h : Move (w,m) c) : Value c (val c) := by
      cases h with
      | tooth a b => exact (ltbit _ b).valid
      | left => exact (L m hm).valid
      | right => exact (R m hm).valid
      | twoL => exact (LL m hm).valid
      | twoR => exact (RR m hm).valid
    have opt (i) : (options w x l r ll rr i).testBit m = true ↔
        ∃ c, Move (w,m) c ∧ val c = i := by
      simp only [options,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,
        Bool.and_eq_true,leaves_ok hm,pair_ok hm,(L m hm).bit,(R m hm).bit,
        (LL m hm).bit,(RR m hm).bit]
      constructor
      · rintro ((((⟨j,hj,b,t⟩|h)|h)|⟨p,h⟩)|⟨p,h⟩)
        · exact ⟨_,.tooth hj b,((ltbit _ b).bit _).mp t⟩
        · exact ⟨_,.left ne,h⟩
        · exact ⟨_,.right ne,h⟩
        · exact ⟨_,.twoL p,h⟩
        · exact ⟨_,.twoR p,h⟩
      · rintro ⟨c,mv,h⟩
        cases mv with
        | tooth a b => exact .inl (.inl (.inl (.inl ⟨_,a,b,((ltbit _ b).bit _).mpr h⟩)))
        | left => exact .inl (.inl (.inl (.inr h)))
        | right => exact .inl (.inl (.inr h))
        | twoL p => exact .inl (.inr ⟨p,h⟩)
        | twoR p => exact .inr ⟨p,h⟩
    obtain ⟨g,lab,pre,miss⟩ := (scan_ok ok m).1 (full_bit hm)
    refine ⟨g,.mex val valid (fun i hi => (opt i).mp (pre i hi)) ?_,lab⟩
    intro c hc he
    have h := (opt g).mpr ⟨c,hc,he⟩
    simp [miss] at h

theorem finish {w m x v} (h : Good w x) (hm : m < W)
    (yes : (cell x v).testBit m = true) : Value (w,m) v := by
  obtain ⟨g,hg,lab⟩ := h m hm
  rw [(lab v).mp yes]
  exact hg

-- Decompression is untrusted. The step proofs check the expanded sets.
-- Make space for 2^s copies of each bit, from big blocks to small.
def spread (s : Nat) : Nat → Nat → Nat
  | 0, a => a
  | j+1, a =>
      let lo := a &&& (full ^^^ flags j)
      let hi := (a &&& flags j) <<< ((2^s-1) * 2^j)
      spread s j (lo ||| hi)

def tile (s b a : Nat) : Nat :=
  let sparse := if s = 0 then a else spread s b a
  sparse * (2^(2^s)-1) * (full / (2^(2^(s+b))-1))

-- The original 25-site word includes a tooth on each end.
-- Extend the spine by these two vertices, leaving 15 internal slots.
def witness12 : Spine :=
  [none, none, some 0, some 1, some 2, some 3, some 4, some 5, some 6,
   some 7, some 8, some 9, none, some 10, none, some 11, none, some 12,
   none, none, none, some 13, none, some 14, none, none, none]

def witness13 : Spine :=
  [none, none, some 0, some 1, none, none, none, some 2, none, some 3,
   some 4, some 5, none, some 6, some 7, some 8, some 9, some 10, some 11,
   some 12, some 13, none, some 14, none, some 15, none, some 16, none, none, none]

def witness14 : Spine :=
  [none, none, some 0, some 1, some 2, none, some 3, none, none, some 4,
   some 5, some 6, some 7, some 8, none, none, some 9, some 10, some 11,
   some 12, some 13, some 14, none, some 15, none, some 16, none, some 17,
   none, some 18, none, none, none]

end Cat
