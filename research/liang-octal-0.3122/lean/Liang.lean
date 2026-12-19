import Std

/-! Kai Liang, arXiv:2611.29198v2, Conjecture 4.1. A true bit means P. -/
namespace Liang

/-- Can a move on this heap give a size satisfying f? -/
def hit (n : Nat) (f : (z : Nat) → z < n → Bool) : Bool :=
  (if h : 0 < n then f (n-1) (by omega) else false) ||
  (if h : n = 2 then f 0 (by omega) else false) ||
  (if h : 3 < n then f (n-3) (by omega) else false) ||
  (if h : 4 < n then f (n-4) (by omega) else false)

/-- Four labelled slots, with a zero slot standing for an absent heap. -/
def loses (a b x y : Nat) : Bool :=
  (a+b+x+y != 0) &&
  !(hit a (fun z _ => loses z b x y) ||
    hit b (fun z _ => loses a z x y) ||
    hit x (fun z _ => loses a b z y) ||
    hit y (fun z _ => loses a b x z))
termination_by a+b+x+y
decreasing_by all_goals omega

def gap (x y : Nat) := x - y + (y - x)
def near (x y : Nat) : Bool := decide (gap x y ≤ 4)

/-- The two 7 by 7 type tables, with row index i and column index j. -/
def cell (i j : Nat) (close : Bool) : Bool :=
  let bits : Nat := if close then 0x1094145052101 else 0x1094055052110
  (bits >>> (7*i+j)) % 2 == 1

def chart (x y : Nat) : Bool := cell (x%7) (y%7) (near x y)

def foldAt (k n : Nat) := if n < k then n else k + (n-k)%7

/-- One bit per (folded minimum, folded gap) pair. -/
def mask (a b : Nat) : Nat :=
  match 3*a+b with
  | 0 => 0x850d0a050a285850a04050b0a1a140a1450b0a14080a16143428142c28685050a
  | 1 => 0x50a02068504081024285020a14040d0a0810204850a041428081a14102050a851
  | 2 => 0x0a105082841420a105082841420a1050828414202005082848500a10509020284
  | 3 => 0x50a02068504081024285020a14040d0a0810204850a041428081a14102050a851
  | 4 => 0x850d0a050a285850a04050b0a1a140a1450b0a14080a16143428142c28685050a
  | 5 => 0x00028510208102041022850408102204102040028510208001024082840285020
  | 6 => 0x0a105082841420a105082841420a1050828414202005082848500a10509020284
  | 7 => 0x00028510208102041022850408102204102040028510208001024082840285020
  | 8 => 0x850d08450a285850a00450b0a1a108a1450b0a14008a16143421142c216842509
  | _ => 0

def cand (a b x y : Nat) : Bool :=
  let i := 13 * foldAt 13 (min x y) + foldAt 6 (gap x y)
  ((mask a b >>> i) % 2 == 1)

def rhs (a b x y : Nat) : Bool :=
  (a+b+x+y != 0) &&
  !(hit a (fun z _ => cand z b x y) ||
    hit b (fun z _ => cand a z x y) ||
    hit x (fun z _ => cand a b z y) ||
    hit y (fun z _ => cand a b x z))

def test (a b x y : Nat) : Bool :=
  (cand a b x y == rhs a b x y) &&
  (if a = 2 ∧ b = 2 ∧ 3 ≤ min x y then cand a b x y == chart x y else true)

def every (n : Nat) (p : Nat → Bool) : Bool :=
  Nat.rec true (fun i r => r && p i) n

theorem extract {n : Nat} {p : Nat → Bool} (h : every n p = true)
    {i : Nat} (hi : i < n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (every n p && p n) = true at h
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
    by_cases e : i = n
    · exact e.symm ▸ h₂
    · exact ih h₁ (by omega)

def box (a b : Nat) := every 24 fun m => every 17 fun d =>
  test a b m (m+d) && test a b (m+d) m

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
theorem boxes : (every 3 fun a => every 3 fun b => box a b) = true := by
  decide +kernel

theorem small {a b x y : Nat} (ha : a < 3) (hb : b < 3)
    (hm : min x y < 24) (hd : gap x y < 17) : test a b x y = true := by
  have both := Bool.and_eq_true_iff.mp (extract (extract (extract (extract boxes ha) hb) hm) hd)
  unfold gap at *
  by_cases e : x ≤ y
  · rw [show min x y = x by omega, show x + (x - y + (y - x)) = y by omega] at both
    exact both.1
  · rw [show min x y = y by omega, show y + (x - y + (y - x)) = x by omega] at both
    exact both.2

set_option maxRecDepth 1024
set_option maxHeartbeats 400000

theorem fold_seven (k n : Nat) (h : k ≤ n) :
    foldAt k (n+7) = foldAt k n := by
  unfold foldAt
  rw [if_neg (by omega), if_neg (by omega), show n+7-k = n-k+7 by omega]
  simp

/-- Same legal move sizes and same labels on the corresponding options. -/
theorem hit_shift (n n' : Nat) (f g : Nat → Bool)
    (hn : n = n' ∨ (4 < n ∧ 4 < n'))
    (h : ∀ i : Nat, i ≤ 4 → f (n-i) = g (n'-i)) :
    hit n (fun z _ => f z) = hit n' (fun z _ => g z) := by
  have hz : n = 2 → f 0 = g 0 := by
    intro e
    have e' : n' = 2 := by omega
    simpa [e, e'] using h 2 (by omega)
  unfold hit
  have h₁ : (0 < n) = (0 < n') := propext (by omega)
  have h₂ : (n = 2) = (n' = 2) := propext (by omega)
  have h₃ : (3 < n) = (3 < n') := propext (by omega)
  have h₄ : (4 < n) = (4 < n') := propext (by omega)
  by_cases he : n = 2
  · simp only [dite_eq_ite, hz he, h 1 (by omega), h 3 (by omega), h 4 (by omega),
      h₁, h₂, h₃, h₄]
  · have he' : n' ≠ 2 := by omega
    simp only [dite_eq_ite, if_neg he, if_neg he', h 1 (by omega), h 3 (by omega),
      h 4 (by omega), h₁, h₃, h₄]

/-- Translate the entire neighbourhood. (x',y') is the smaller instance. -/
theorem transfer (a b x y x' y' : Nat)
    (hx : x = x' ∨ (4 < x ∧ 4 < x')) (hy : y = y' ∨ (4 < y ∧ 4 < y'))
    (hr : x%7 = x'%7) (hs : y%7 = y'%7)
    (hc : gap x y ≤ 4 ↔ gap x' y' ≤ 4)
    (hm : ∀ i j : Nat, i ≤ 4 → j ≤ 4 →
      foldAt 13 (min (x-i) (y-j)) = foldAt 13 (min (x'-i) (y'-j)))
    (hd : ∀ i j : Nat, i ≤ 4 → j ≤ 4 →
      foldAt 6 (gap (x-i) (y-j)) = foldAt 6 (gap (x'-i) (y'-j))) :
    test a b x y = test a b x' y' := by
  have eq (c d i j : Nat) (hi : i ≤ 4) (hj : j ≤ 4) :
      cand c d (x-i) (y-j) = cand c d (x'-i) (y'-j) := by
    unfold cand
    rw [hm i j hi hj, hd i j hi hj]
  have e (c d : Nat) : cand c d x y = cand c d x' y' :=
    eq c d 0 0 (by omega) (by omega)
  have ex := hit_shift x x' (fun z => cand a b z y) (fun z => cand a b z y') hx
    (fun i hi => eq a b i 0 hi (by omega))
  have ey := hit_shift y y' (fun z => cand a b x z) (fun z => cand a b x' z) hy
    (fun j hj => eq a b 0 j (by omega) hj)
  have zero : (a+b+x+y != 0) = (a+b+x'+y' != 0) := by
    by_cases h : a+b+x+y = 0
    · rw [h, show a+b+x'+y' = 0 by omega]
    · rw [bne_iff_ne.mpr h, bne_iff_ne.mpr (show a+b+x'+y' ≠ 0 by omega)]
  have low : (3 ≤ min x y) = (3 ≤ min x' y') := propext (by omega)
  unfold test rhs chart near
  simp only [zero, e, ex, ey, hr, hs, hc, low]

theorem along_diag (a b x y : Nat) (hm : 24 ≤ min x y) :
    test a b x y = test a b (x-7) (y-7) := by
  apply transfer
  · omega
  · omega
  · omega
  · omega
  · unfold gap
    omega
  · intro i j hi hj
    rw [show min (x-i) (y-j) = min (x-7-i) (y-7-j) + 7 by omega]
    exact fold_seven _ _ (by omega)
  · intro i j hi hj
    congr 1
    unfold gap
    omega

theorem along_x (a b x y : Nat) (hg : y + 17 ≤ x) :
    test a b x y = test a b (x-7) y := by
  apply transfer
  · omega
  · omega
  · omega
  · rfl
  · unfold gap
    omega
  · intro i j hi hj
    congr 1
    omega
  · intro i j hi hj
    rw [show gap (x-i) (y-j) = gap (x-7-i) (y-j) + 7 by unfold gap; omega]
    exact fold_seven _ _ (by unfold gap; omega)

theorem along_y (a b x y : Nat) (hg : x + 17 ≤ y) :
    test a b x y = test a b x (y-7) := by
  apply transfer
  · omega
  · omega
  · rfl
  · omega
  · unfold gap
    omega
  · intro i j hi hj
    congr 1
    omega
  · intro i j hi hj
    rw [show gap (x-i) (y-j) = gap (x-i) (y-7-j) + 7 by unfold gap; omega]
    exact fold_seven _ _ (by unfold gap; omega)

theorem all_tests (a b x y : Nat) (ha : a < 3) (hb : b < 3) :
    test a b x y = true := by
  by_cases hm : 24 ≤ min x y
  · rw [along_diag _ _ _ _ hm]
    exact all_tests a b (x-7) (y-7) ha hb
  by_cases hx : y + 17 ≤ x
  · rw [along_x _ _ _ _ hx]
    exact all_tests a b (x-7) y ha hb
  by_cases hy : x + 17 ≤ y
  · rw [along_y _ _ _ _ hy]
    exact all_tests a b x (y-7) ha hb
  exact small ha hb (by omega) (by unfold gap; omega)
termination_by x+y
decreasing_by all_goals omega

/-- Uniqueness from the move recursion by descent on the total token count. -/
theorem correct (a b x y : Nat) (ha : a < 3) (hb : b < 3) :
    loses a b x y = cand a b x y := by
  have eq : cand a b x y = rhs a b x y :=
    eq_of_beq (Bool.and_eq_true_iff.mp (all_tests a b x y ha hb)).1
  have ea : (fun z (_ : z < a) => loses z b x y) =
      (fun z _ => cand z b x y) := by
    funext z hz
    exact correct z b x y (by omega) hb
  have eb : (fun z (_ : z < b) => loses a z x y) =
      (fun z _ => cand a z x y) := by
    funext z hz
    exact correct a z x y ha (by omega)
  have ex : (fun z (_ : z < x) => loses a b z y) =
      (fun z _ => cand a b z y) := by
    funext z hz
    exact correct a b z y ha hb
  have ey : (fun z (_ : z < y) => loses a b x z) =
      (fun z _ => cand a b x z) := by
    funext z hz
    exact correct a b x z ha hb
  rw [loses, ea, eb, ex, ey, eq]
  rfl
termination_by a+b+x+y
decreasing_by all_goals omega

/-- The explicit table, with the distance written as an integer absolute value. -/
theorem table_rule (x y : Nat) (hx : 3 ≤ x) (hy : 3 ≤ y) :
    loses 2 2 x y = cell (x%7) (y%7) (decide (((x : Int) - y).natAbs ≤ 4)) := by
  have h := (Bool.and_eq_true_iff.mp (all_tests 2 2 x y (by omega) (by omega))).2
  rw [if_pos (by omega)] at h
  have e : cand 2 2 x y = chart x y := eq_of_beq h
  rw [correct _ _ _ _ (by omega) (by omega), e]
  unfold chart near
  rw [show gap x y = ((x : Int) - y).natAbs by unfold gap; omega]

theorem conjecture_4_1 (x y u v : Nat)
    (hx : 3 ≤ x) (hy : 3 ≤ y) (hu : 3 ≤ u) (hv : 3 ≤ v)
    (hr : x%7 = u%7) (hs : y%7 = v%7)
    (h : ((x : Int) - y).natAbs ≤ 4 ↔ ((u : Int) - v).natAbs ≤ 4) :
    loses 2 2 x y = loses 2 2 u v := by
  rw [table_rule x y hx hy, table_rule u v hu hv]
  simp only [hr, hs, h]

/-- The already known obstruction to lowering the common bound to two. -/
theorem sharpness : loses 2 2 7 2 = false ∧ loses 2 2 14 2 = true := by
  rw [correct 2 2 7 2 (by omega) (by omega), correct 2 2 14 2 (by omega) (by omega)]
  decide +kernel

#print axioms Liang.sharpness
#print axioms Liang.table_rule
#print axioms Liang.conjecture_4_1

end Liang
