import Verify

namespace Fullerene

abbrev Triple (α : Type) := α × α × α

def turn {α} (v : Triple α) : Triple α := (v.2.1,v.2.2,v.1)

def alignSide {α} (v : Triple α) (k : Nat) : Triple α :=
  if k == 0 then v else if k == 1 then turn v else turn (turn v)

def unalign {α} (v : Triple α) (k : Nat) : Triple α :=
  if k == 0 then v else if k == 1 then turn (turn v) else turn v

def faces : List (Triple Nat) :=
 [(0,1,2), (2,1,6), (2,6,7), (11,7,6),
  (0,2,3), (3,2,7), (3,7,8), (11,8,7),
  (0,3,4), (4,3,8), (4,8,9), (11,9,8),
  (0,4,5), (5,4,9), (5,9,10), (11,10,9),
  (0,5,1), (1,5,10), (1,10,6), (11,6,10)]

-- Coordinates in the basis of adjacent unit lattice vectors, multiplied by 3.
abbrev Point := Int × Int
abbrev Weights := Triple Int

def bary (i j : Nat) (p : Point) : Weights :=
  let b := (↑i+↑j : Int)*p.1 + ↑j*p.2
  let c := (↑i : Int)*p.2 - ↑j*p.1
  (3 * ((i:Int)*i+i*j+j*j) - b - c,b,c)

def past (v : Weights) : Bool :=
  decide (v.1 < 0 ∨ (v.1 = 0 ∧ v.2.1 < v.2.2))

def inside (v : Weights) : Bool :=
  !(past v || past (turn v) || past (turn (turn v)))

def points (i j : Nat) : List Point :=
  ((List.range (3*(i+j)+1)).flatMap fun (x : Nat) =>
    let a : Int := ↑x - 3*(j:Int)
    (List.range (3*(i+j)+1)).filterMap fun (y : Nat) =>
      if a % 3 != 0 && a % 3 == (y:Int) % 3 && inside (bary i j (a,↑y)) then
        some (a,↑y)
      else none)

def adjacent (p : Point) : List Point :=
  let s : Int := if p.1 % 3 == 1 then 1 else -1
  [(p.1+s,p.2+s),(p.1+s,p.2-2*s),(p.1-2*s,p.2+s)]

-- Oriented face and side of the other triangle on a shared edge.
def across (f k : Nat) : Nat × Nat :=
  let v := alignSide (faces[f]?.getD default) k
  let options := (List.range 20).flatMap fun g => [ (g,0), (g,1), (g,2) ]
  (options.find? fun z =>
    let w := alignSide (faces[z.1]?.getD default) z.2
    w.2 == (v.2.2,v.2.1)).getD default

def locate (i j f : Nat) (u : Weights) : Nat × Weights :=
  if inside u then (f,u) else
    let k := if past u then 0 else if past (turn u) then 1 else 2
    let v := alignSide u k
    let z := across f k
    let n : Int := 3 * ((i:Int)*i+i*j+j*j)
    (z.1,unalign (-v.1,n-v.2.1,n-v.2.2) z.2)

def goldberg (i j : Nat) : Graph :=
  let pts := points i j
  let tiles := pts.map (bary i j)
  let n := pts.length
  ⟨20*n, fun x =>
    let p := pts[x%n]?.getD default
    (adjacent p).map fun t =>
      let z := locate i j (x/n) (bary i j t)
      let b := tiles.idxOf z.2
      if b < n then z.1*n+b else 20*n⟩

-- Diameter additivity in relational form.
def Additivity : Prop :=
  ∀ i₁ i₂ k₁ k₂ a b c : Nat, 0 < i₁ → 0 < i₂ → 0 < k₁ → 0 < k₂ →
    Diameter (goldberg i₁ (k₁*i₁)) a →
    Diameter (goldberg i₂ (k₂*i₂)) b →
    Diameter (goldberg (i₁+i₂) (k₁*i₁+k₂*i₂)) c → c = a+b+1

end Fullerene
