import Std

namespace Circle
def digit (bits table i : Nat) := (table >>> (bits*i)) % (2^bits)
def every (p : Nat → Bool) : Nat → Bool
| 0 => true
| n+1 => p n && every p n

theorem sound {p : Nat → Bool} {N : Nat} (h : every p N = true) :
    ∀ i < N, p i = true := by
  induction N with
  | zero => omega
  | succ n ih =>
    simp only [every, Bool.and_eq_true] at h
    intro i hi
    by_cases e : i = n
    · exact e.symm ▸ h.1
    · exact ih h.2 i (by omega)

def length (n : Nat) (loops : Bool) := if loops then n*n else n*(n-1)
def Balanced (n : Nat) (loops : Bool) (s : Nat → Nat) : Prop :=
  (∀ i < length n loops, s i < n) ∧
  ∀ d : Nat, 1 ≤ d → d ≤ 3 → ∀ a < n, ∀ b < n, (loops = true ∨ a ≠ b) →
    let hit := fun i : Nat => i < length n loops ∧ s i = a ∧ s ((i+d) % length n loops) = b
    ∃ i : Nat, hit i ∧ ∀ j, hit j → j = i

def test (n : Nat) (loops : Bool) (s : Nat → Nat) (d inv : Nat) :=
  let L := length n loops
  let find := fun a b => digit 11 inv (a*n+b)
  every (fun i => decide (s i < n ∧ (loops = true ∨ s i ≠ s ((i+d)%L)) ∧
    find (s i) (s ((i+d)%L)) = i)) L &&
  every (fun a => every (fun b =>
    let j := find a b
    decide ((loops = true ∨ a ≠ b) → j < L ∧ s j = a ∧ s ((j+d)%L) = b)) n) n

theorem certify {n : Nat} {loops : Bool} {s : Nat → Nat} (inv : Nat → Nat)
    (h : ∀ d : Nat, 1 ≤ d → d ≤ 3 → test n loops s d (inv d) = true) :
    Balanced n loops s := by
  constructor
  · intro i hi
    exact (of_decide_eq_true (sound (Bool.and_eq_true_iff.mp (h 1 (by decide) (by decide))).1 i hi)).1
  intro d hd he a ha b hb ok
  have t := Bool.and_eq_true_iff.mp (h d hd he)
  have u := of_decide_eq_true (sound (sound t.2 a ha) b hb)
  refine ⟨_, u ok, ?_⟩
  intro j hj
  have v := (of_decide_eq_true (sound t.1 j hj.1)).2.2
  rw [hj.2.1,hj.2.2] at v
  exact v.symm
end Circle

namespace Circle

def permTest (n : Nat) (p : Nat → Nat) (w : Nat) :=
  every (fun i => decide (p i < n ∧ digit 10 w (p i) = i ∧
    digit 10 w i < n ∧ p (digit 10 w i) = i)) n

def form (q a z : Nat) : Nat :=
  let x := z % q
  let y := z / q
  let trit := fun i => ((x / i % 3 + a * (y / i % 3)) % 3) * i
  trit 1 + trit 3 + if q = 27 then trit 9 else 0

def opposite (q k : Nat) :=
  let trit := fun i => ((3 - k / i % 3) % 3) * i
  trit 1 + trit 3 + trit 9 + trit 27 + if q = 27 then trit 81 + trit 243 else 0

def projection (q : Nat) (p : Nat → Nat) (l r i : Nat) :=
  q * form q l i + form q r (p i)

def tourTest (n : Nat) (p : Nat → Nat) (path back : Nat) :=
  let f := digit 10 path
  decide (f 0 = 0) && permTest n f back &&
    every (fun i => decide (p (f i) = f ((i+1)%n))) n
end Circle
