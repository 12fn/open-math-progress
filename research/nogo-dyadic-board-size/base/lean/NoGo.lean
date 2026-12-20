import Std

namespace NoGo

structure Board where
  x : Nat
  o : Nat
  deriving DecidableEq

def full : Nat := 65535

def neighbors (m : Nat) : Nat :=
  ((m >>> 4) ||| (m <<< 4) ||| ((m &&& 0x7777) <<< 1) |||
    ((m &&& 0xeeee) >>> 1)) &&& full

def vacant (b : Board) := full ^^^ (b.x ||| b.o)

def spread (stones : Nat) : Nat → Nat → Nat
  | 0, reached => reached
  | n+1, reached =>
    let more := reached ||| (stones &&& neighbors reached)
    if more == reached then reached else spread stones n more

def valid (b : Board) : Bool :=
  let start := neighbors (vacant b)
  b.x &&& b.o == 0 &&
  spread b.x 16 (b.x &&& start) == b.x &&
  spread b.o 16 (b.o &&& start) == b.o

def place (b : Board) (left : Bool) (i : Nat) : Board :=
  if left then ⟨b.x ||| (1 <<< i), b.o⟩ else ⟨b.x, b.o ||| (1 <<< i)⟩

def available (b : Board) (i : Nat) : Bool := vacant b &&& (1 <<< i) != 0

def options (b : Board) (left : Bool) : List Board :=
  ((List.range 16).filter (available b)).map (place b left) |>.filter valid

def setup : Board → Bool → List Nat → Option Board
  | b, _, [] => some b
  | b, l, i :: is =>
    let c := place b l i
    if available b i && valid c then setup c (!l) is else none

def exampleBoard : Board := ⟨8217, 53282⟩

theorem reachable :
    setup ⟨0,0⟩ false [1,0,5,3,12,4,14,13,15] = some exampleBoard := by
  decide +kernel

-- The canonical chain q₀ = 0, q₁ = 1/2, ..., q₄ = 15/16.
inductive Number
  | one
  | chain (k : Nat)

def numOptions : Number → Bool → List Number
  | .one, left => if left then [.chain 0] else []
  | .chain 0, _ => []
  | .chain (k+1), left => if left then [.chain k] else [.one]

structure State where
  b : Board
  q : Number
  left : Bool

def children (s : State) : List State :=
  (options s.b s.left).map (fun b => ⟨b, s.q, !s.left⟩) ++
  (numOptions s.q (!s.left)).map (fun q => ⟨s.b, q, !s.left⟩)

def cert : Nat → State → Bool → Bool
  | 0, _, _ => false
  | n+1, s, true => (children s).any fun t => cert n t false
  | n+1, s, false => (children s).all fun t => cert n t true

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem losesL : cert 13 ⟨exampleBoard, .chain 4, true⟩ false = true := by
  decide +kernel
theorem losesR : cert 13 ⟨exampleBoard, .chain 4, false⟩ false = true := by
  decide +kernel
end NoGo

namespace NoGo
-- A successful evaluation constructs a finite derivation. A zero fuel
-- budget cannot certify either result.
inductive Play : State → Bool → Prop
  | win (s t : State) (h : t ∈ children s) (reply : Play t false) : Play s true
  | lose (s : State) (h : ∀ t ∈ children s, Play t true) : Play s false

theorem sound (n : Nat) (s : State) (wins : Bool)
    (h : cert n s wins = true) : Play s wins := by
  induction n generalizing s wins with
  | zero => simp [cert] at h
  | succ n ih =>
    cases wins with
    | true =>
      simp only [cert, List.any_eq_true] at h
      obtain ⟨t, ht, hc⟩ := h
      exact .win s t ht (ih t _ hc)
    | false =>
      simp only [cert, List.all_eq_true] at h
      exact .lose s (fun t ht => ih t _ (h t ht))

def SameValue (b : Board) (q : Number) : Prop :=
  Play ⟨b, q, true⟩ false ∧ Play ⟨b, q, false⟩ false

def fraction : Number → Nat × Nat
  | .one => (1,1)
  | .chain k => (2^k - 1, 2^k)

theorem witness :
    ∃ (b : Board) (q : Number),
      setup ⟨0,0⟩ false [1,0,5,3,12,4,14,13,15] = some b ∧
      SameValue b q ∧ fraction q = (15,16) ∧
      Nat.gcd (fraction q).1 (fraction q).2 = 1 :=
  ⟨exampleBoard, .chain 4, reachable,
   ⟨sound _ _ _ losesL, sound _ _ _ losesR⟩, by decide +kernel, by decide +kernel⟩

#print axioms witness
end NoGo
