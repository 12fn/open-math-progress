import Seeds

namespace Seeds
open Finset

-- A lane of a truth table uses true for a negative sign.
def sign (b : Bool) : ℤ := if b then -1 else 1
def readAt (r t : ℕ) := sign (t.testBit r)
lemma read_xor (r a b : ℕ) : readAt r (a ^^^ b) = readAt r a * readAt r b := by
  unfold readAt
  rw [Nat.testBit_xor]
  cases a.testBit r <;> cases b.testBit r <;> decide

def full (d : ℕ) := (1 <<< (2^d)) - 1
lemma full_pow (d : ℕ) : full d = 2^(2^d)-1 := by simp [full,Nat.shiftLeft_eq]
lemma live {r d : ℕ} (hr : r<2^d) : (full d).testBit r = true := by
  rw [full_pow,Nat.testBit_two_pow_sub_one,decide_eq_true hr]

def column : ℕ → ℕ → ℕ
  | 0, _ => 1
  | d+1, 0 => full d <<< (2^d)
  | d+1, i+1 => let x := column d i; x ||| (x <<< (2^d))

lemma col_bound (d i : ℕ) : column d i < 2^(2^d) := by
  induction d generalizing i with
  | zero => simp [column]
  | succ d ih =>
    have : 2^(2^(d+1)) = (2:ℕ)^(2^d)*2^(2^d) := by
      rw [pow_succ, mul_two, pow_add]
    rw [this]
    cases i with
    | zero =>
      rw [column,Nat.shiftLeft_eq,full_pow]
      exact Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (Nat.two_pow_pos _) (by decide)) (Nat.two_pow_pos _)
    | succ i =>
      rw [column,← pow_add]
      apply Nat.or_lt_two_pow
      · exact lt_of_lt_of_le (ih i) (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
      · rw [Nat.shiftLeft_eq,pow_add]
        exact Nat.mul_lt_mul_of_pos_right (ih i) (Nat.two_pow_pos _)

lemma all_patterns (d : ℕ) (x : Word) (hx : Signs x) (hc : ∀ i, d ≤ i → x i = -1) :
    ∃ r, r<2^d ∧ ∀ i, readAt r (column d i) = x i := by
  induction d generalizing x with
  | zero =>
    refine ⟨0,by decide,fun i => ?_⟩
    rw [hc i (by omega)]
    simp [column, readAt, sign]
  | succ d ih =>
    obtain ⟨r,hr,h⟩ := ih (fun i => x (i+1)) (fun i => hx _) (fun i hi => hc _ (by omega))
    rw [pow_succ]
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp (hx 0) with H|H
    · refine ⟨r,by omega,?_⟩
      rintro (_|i)
      · simp [readAt,column,Nat.testBit_shiftLeft,show ¬r≥2^d by omega, H.1,sign]
      · simp only [column,readAt,Nat.testBit_or,Nat.testBit_shiftLeft,decide_eq_false (show ¬r≥2^d by omega),Bool.false_and,Bool.or_false]
        exact h i
    · refine ⟨2^d+r,by omega,?_⟩
      rintro (_|i)
      · simp [readAt,column,Nat.testBit_shiftLeft,live hr,H.1,sign]
      · have hz := Nat.testBit_lt_two_pow (lt_of_lt_of_le (col_bound d i)
          (Nat.pow_le_pow_right (by decide) (show 2^d ≤ 2^d+r by omega)))
        simp only [column, readAt, Nat.testBit_or,hz,Nat.testBit_shiftLeft,
          decide_eq_true (show 2^d+r ≥ 2^d by omega),Bool.true_and,Nat.add_sub_cancel_left,
          Bool.false_or]
        exact h i

-- A parity check or linear form, encoded by the support of a natural number.
def chi (x : Word) (L w : ℕ) : ℤ :=
  ∏ i ∈ range L, if w.testBit i then x i else 1

lemma chi_xor {x : Word} (hx : Signs x) (L a b : ℕ) :
    chi x L (a ^^^ b) = chi x L a * chi x L b := by
  unfold chi
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> simp [hx i]

lemma chi_bit (x : Word) {L i : ℕ} (hi : i<L) : chi x L (1 <<< i) = x i := by
  unfold chi
  rw [prod_eq_single i]
  · simp [Nat.shiftLeft_eq]
  · intro j _ h
    simp [Nat.shiftLeft_eq,Ne.symm h]
  · intro h
    exact (h (mem_range.mpr hi)).elim

def mix (v : ℕ → ℕ) (is : List ℕ) : ℕ :=
  is.foldr (fun i t => v i ^^^ t) 0

lemma mixed {x : Word} (hx : Signs x) (L : ℕ) (v : ℕ → ℕ) (is : List ℕ) :
    chi x L (mix v is) = (is.map (fun i => chi x L (v i))).prod := by
  induction is with
  | nil => simp [mix,chi]
  | cons i is ih =>
    change chi x L (v i ^^^ mix v is) = _
    rw [chi_xor hx,ih,List.map_cons,List.prod_cons]

lemma read_mix (r : ℕ) (v : ℕ → ℕ) (is : List ℕ) :
    readAt r (mix v is) = (is.map (fun i => readAt r (v i))).prod := by
  induction is with
  | nil => simp [mix,readAt,sign]
  | cons i is ih =>
    change readAt r (v i ^^^ mix v is) = _
    rw [read_xor,ih,List.map_cons,List.prod_cons]


-- Basis entries are variable indices. Further indices denote the constant minus.
-- Each recipe supplies a list of basis coordinates and a list of equations.
abbrev Recipes := List (List ℕ × List ℕ)
def coord (L : ℕ) (basis : List ℕ) (i : ℕ) := 1 <<< basis.getD i (L-1)
def fits (L : ℕ) (eqs basis : List ℕ) (R : Recipes) : Bool :=
  (List.range L).all fun j =>
    let pair := R.getD j ([],[])
    mix (coord L basis) pair.1 ==
      (1 <<< j) ^^^ mix (fun i => eqs.getD i 0) pair.2

def tables (d : ℕ) (R : Recipes) (j : ℕ) := mix (column d) (R.getD j ([],[])).1

lemma fits_sound {L : ℕ} {eqs basis : List ℕ} {R : Recipes}
    {x : Word} (hx : Signs x) (hL : 0<L) (hc : x (L-1) = -1)
    (heq : ∀ e ∈ eqs, chi x L e = 1)
    (h : fits L eqs basis R = true) :
    ∃ r, r<2^basis.length ∧ ∀ j, j<L → readAt r (tables basis.length R j) = x j := by
  let y := fun i => chi x L (coord L basis i)
  have hy : Signs y := by
    intro i
    unfold y
    rw [← chi_xor hx, Nat.xor_self]
    simp [chi]
  have hyc (i : ℕ) (hi : basis.length ≤ i) : y i = -1 := by
    unfold y coord
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none hi]
    exact (chi_bit x (L:=L) (i:=L-1) (by omega)).trans hc
  obtain ⟨r,hr,H⟩ := all_patterns basis.length y hy hyc
  refine ⟨r,hr,?_⟩
  intro j hj
  have He (i : ℕ) : chi x L (eqs.getD i 0) = 1 := by
    rw [List.getD_eq_getElem?_getD]
    cases hh : eqs[i]? with
    | none => simp [chi]
    | some e => exact heq e (List.mem_of_getElem? hh)
  have hf := beq_iff_eq.mp (List.all_eq_true.mp h j (List.mem_range.mpr hj))
  unfold tables
  rw [read_mix]
  simp only [H,y]
  rw [← mixed hx,hf,chi_xor hx,chi_bit x hj,mixed hx]
  simp only [He]
  simp

abbrev Term := ℕ × ℕ
abbrev Row := List Term
def evaluate (x : Word) (p : Term) := x p.1 * x p.2

-- Count negative products modulo eight, with three bit planes.
abbrev Planes := ℕ × ℕ × ℕ
def incr (z : ℕ) (t : Planes) : Planes :=
  (t.1 ^^^ z, t.2.1 ^^^ (t.1 &&& z), t.2.2 ^^^ (t.2.1 &&& t.1 &&& z))

def pop (t : ℕ → ℕ) (row : Row) : Planes :=
  row.foldr (fun p s => incr (t p.1 ^^^ t p.2) s) (0,0,0)

def digit (r : ℕ) (p : Planes) : ℕ :=
  (p.1.testBit r).toNat + 2*(p.2.1.testBit r).toNat + 4*(p.2.2.testBit r).toNat

lemma bump (r z : ℕ) (t : Planes) :
    digit r (incr z t) = (digit r t + (z.testBit r).toNat) % 8 := by
  simp only [digit,incr,Nat.testBit_and,Nat.testBit_xor]
  cases t.1.testBit r <;> cases t.2.1.testBit r <;> cases t.2.2.testBit r <;>
    cases z.testBit r <;> decide

lemma pop_eq {r L : ℕ} {x : Word} {t : ℕ → ℕ}
    (ht : ∀ i, i<L → readAt r (t i) = x i) (row : Row)
    (hbound : ∀ p ∈ row, p.1<L ∧ p.2<L) :
    ∃ u : ℕ, digit r (pop t row) = u%8 ∧
      (row.map (evaluate x)).sum = (row.length:ℤ) - 2*u := by
  induction row with
  | nil => exact ⟨0,by simp [digit,pop]⟩
  | cons p row ih =>
    obtain ⟨u,hu,he⟩ := ih (fun q hq => hbound q (List.mem_cons_of_mem _ hq))
    obtain ⟨ha,hb⟩ := hbound p (List.mem_cons_self ..)
    have hv : evaluate x p = sign ((t p.1 ^^^ t p.2).testBit r) := by
      unfold evaluate
      rw [← ht _ ha,← ht _ hb,← read_xor]
      rfl
    simp only [List.map_cons,List.sum_cons,hv,he,List.length_cons]
    change ∃ w : ℕ, digit r (incr (t p.1 ^^^ t p.2) (pop t row)) = w%8 ∧ _
    rw [bump,hu]
    cases (t p.1 ^^^ t p.2).testBit r
    · exact ⟨u,by simp [sign]; omega⟩
    · exact ⟨u+1,by simp [sign]; omega⟩

def bad (d : ℕ) (t : ℕ → ℕ) (row : Row) :=
  let s := pop t row
  let e := row.length / 2
  let plane := fun i => if e.testBit i then full d else 0
  (s.1 ^^^ plane 0) ||| (s.2.1 ^^^ plane 1) ||| (s.2.2 ^^^ plane 2)

lemma symbol (u : ℕ) : (u.testBit 0).toNat + 2*(u.testBit 1).toNat +
    4*(u.testBit 2).toNat = u%8 := by
  rw [Nat.testBit_zero, show u.testBit 1 = (u >>> 1).testBit 0 by simp,
      show u.testBit 2 = (u >>> 2).testBit 0 by simp,
      Nat.testBit_zero,Nat.testBit_zero]
  rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow]
  have bit (z : ℕ) : (decide (z%2=1)).toNat = z%2 := by
    by_cases H : z%2=1
    · simp [H]
    · simp [show z%2=0 by omega]
  rw [bit,bit,bit]; norm_num; omega


lemma bad_false {r L d : ℕ} {x : Word} {t : ℕ → ℕ} (hr : r<2^d)
    (ht : ∀ i, i<L → readAt r (t i) = x i) (row : Row)
    (hbound : ∀ p ∈ row, p.1<L ∧ p.2<L)
    (hs : (row.map (evaluate x)).sum = 0) :
    (bad d t row).testBit r = false := by
  obtain ⟨u,hp,he⟩ := pop_eq ht row hbound
  have eu : row.length/2 = u := by omega
  have bit (i : ℕ) :
      (if u.testBit i then full d else 0).testBit r = u.testBit i := by
    cases u.testBit i <;> simp [live hr]
  simp only [bad,eu,Nat.testBit_or,Nat.testBit_xor,bit]
  rw [← symbol] at hp
  unfold digit at hp
  generalize (pop t row).1.testBit r = a, (pop t row).2.1.testBit r = b,
             (pop t row).2.2.testBit r = c, u.testBit 0 = f, u.testBit 1 = g,
             u.testBit 2 = h at *
  cases a <;> cases b <;> cases c <;> cases f <;> cases g <;> cases h <;>
    first | decide | exact absurd hp (by decide)

def veto (d : ℕ) (R : Recipes) (rows : List Row) :=
  rows.foldr (fun p s => bad d (tables d R) p ||| s) 0

theorem refute {L : ℕ} {eqs basis : List ℕ} {R : Recipes} {rows : List Row}
    {x : Word} (hx : Signs x) (hL : 0<L) (hc : x (L-1) = -1)
    (heq : ∀ e ∈ eqs, chi x L e = 1)
    (hs : ∀ row ∈ rows, (∀ p ∈ row, p.1<L ∧ p.2<L) ∧ (row.map (evaluate x)).sum = 0)
    (h : fits L eqs basis R = true)
    (hv : veto basis.length R rows = full basis.length) : False := by
  obtain ⟨r,hr,ht⟩ := fits_sound hx hL hc heq h
  have killed : (veto basis.length R rows).testBit r = false := by
    clear hv
    induction rows with
    | nil => simp [veto]
    | cons p ps ih =>
      obtain ⟨bounds,s⟩ := hs p (List.mem_cons_self ..)
      change (bad basis.length (tables basis.length R) p ||| veto basis.length R ps).testBit r = _
      rw [Nat.testBit_or,bad_false hr ht p bounds s,ih (fun q hq => hs q (List.mem_cons_of_mem _ hq))]
      rfl
  rw [hv,live hr] at killed
  contradiction
end Seeds
