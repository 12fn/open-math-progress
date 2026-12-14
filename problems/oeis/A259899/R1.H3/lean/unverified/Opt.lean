import Sign
open OMA.S_oeis_a259899 OMA.R_oeis_a259899_R1 Finset Real Filter Topology
namespace HeightSwitch.Wide
noncomputable section
namespace Faster
open _root_.HeightSwitch.Wide.Lattice
open _root_.HeightSwitch.Wide.Bounds

/-! ## Continued fraction parameters for the finite sieve -/

structure Step where
  u : ℕ
  v : ℕ
  prevNum : ℕ
  prevDen : ℕ
  num : ℕ
  den : ℕ
  sign : ℤ

def Step.next (c : Step) : Step :=
  let k := c.u / c.v
  ⟨c.v,c.u%c.v,c.num,c.den,c.prevNum+k*c.num,c.prevDen+k*c.den,-c.sign⟩

def initial : Step := ⟨S.toNat,leftS.lo.toNat,0,1,1,0,1⟩

def Step.inv (c : Step) := c.sign*c.prevDen
def guessRoot (n : ℕ) : ℕ → ℕ
  | 0 => let k := n.log2/2+1; (2^(k/64))^64 * 2^(k%64)
  | i+1 =>
    let x := guessRoot n i
    min x ((x+n/x)/2)

def Step.last (c : Step) := c.den-1

def lower (p M B : ℕ) : ℤ :=
  p*leftQ.lo + min (p*leftS.lo-M*S) 0 * (B:ℤ)

def upper (p M B : ℕ) : ℤ :=
  p*rightQ.hi + max (p*rightS.hi-M*S) 0 * (B:ℤ)

def bit (m mask k : ℕ) := ((mask >>> (k%m))%2 == 1)
def passes (k : ℕ) : Bool :=
  bit 64 144680414395695635 k &&
  bit 63 288872697407275667 k &&
  bit 65 20863489977805260307 k &&
  bit 11 571 k &&
  bit 17 107287 k &&
  bit 19 199411 k &&
  bit 23 340831 k &&
  bit 29 332473075 k &&
  bit 31 303908791 k

def clearAt (A B M : ℕ) (v d : ℤ) : Bool :=
  let k := (v*d % M).toNat
  let r := guessRoot k 14
  !passes k || decide (k < A ∨ B < k ∨ r^2 < k ∧ k < (r+1)^2)

def clearRun (A B M : ℕ) (v d : ℤ) : ℕ → Bool
  | 0 => true
  | j+1 => clearRun A B M v d j && clearAt A B M v (d+j)

def band (A B p M : ℕ) (v : ℤ) : Bool :=
  let lo := lower p M B
  let hi := upper p M B
  let D := 2*(A:ℤ)
  let l := -((-lo)/S)
  let m := ((D*hi+p*S)/(D*S)+1-l).toNat
  decide (B < M ∧ (v*p)%M = 1%M ∧ (l-1)*S < lo ∧
    D*hi+p*S < (l+m)*D*S) && clearRun A B M v l m

def scan (c : Step) (A : ℕ) : ℕ → ℕ
  | 0 => A
  | j+1 =>
    if c.last < A then scan c.next A j
    else if band A c.last c.num c.den c.inv then scan c.next (c.last+1) j
    else A

def after : ℕ → Step
  | 0 => initial
  | n+1 => (after n).next

def start : ℕ → ℕ
  | 0 => 103^2
  | n+1 => (after n).last+1

def Block (i j : ℕ) := start j ≤ scan (after i) (start i) (j-i)
instance (i j : ℕ) : Decidable (Block i j) := by unfold Block; infer_instance

set_option profiler true
set_option maxRecDepth 200000
set_option maxHeartbeats 10000000
set_option profiler.threshold 25
lemma test1 : Block 1440 1460 := by decide +kernel
lemma test2 : Block 1440 1600 := by decide +kernel
end Faster
end
end HeightSwitch.Wide

