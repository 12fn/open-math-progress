import Std
namespace Arithmetic
set_option maxRecDepth 8000
set_option maxHeartbeats 1500000
abbrev V := List Int
structure Term where
  e : V
  c : Int
  d : Int
def plus (x y : V) := List.zipWith (· + ·) x y
def scale (k : Int) (x : V) := x.map (k * ·)
def lin (k : V) (v : List V) :=
  (List.zipWith scale k v).foldl plus [0,0,0,0,0,0]
def minor (x y : Term) := x.c*y.d-x.d*y.c
def differences (s : List Term) : List V :=
  match s with
  | [x,y,z] => [plus y.e (scale (-1) x.e), plus z.e (scale (-1) x.e)]
  | _ => []
def ratios (s : List Term) : List (Int × Int) :=
  match s with
  | [x,y,z] => [(minor z x, minor y z), (minor x y, minor y z)]
  | _ => []
structure Code where
  a : Nat
  k : Nat
  v : V
structure CaseData where
  first : List Term
  second : List Term
  last : List Term
  bases : List V
  m : Nat
  t : V
  L : V
  codes : List Code
def identities (s : CaseData) : Bool :=
  let D := differences s.first ++ differences s.second
  scale s.m s.t == lin s.L D &&
  s.last.length == s.codes.length &&
  (s.last.zip s.codes).all fun (f,c) =>
    c.a < s.bases.length && c.k < s.m &&
    f.e == plus (plus (s.bases[c.a]?.getD []) (scale c.k s.t)) (lin c.v D)

-- The row multiplier uses both numerator and denominator to the power 6
-- for each of the four ratios. Check all shifted powers lie in range.
def bounds (s : CaseData) : Bool :=
  let q := ratios s.first ++ ratios s.second
  q.all (fun (a,b) => a != 0 && b != 0) &&
  s.codes.all fun c => (c.v ++ plus c.v s.L).all fun v => v.natAbs ≤ 6

def weight (q : List (Int × Int)) (v : V) : Int :=
  (List.zipWith (fun (a,b) k => a ^ (6+k).toNat * b ^ (6-k).toNat) q v).prod

def entry (s : CaseData) (r j : Nat) : Int :=
  let q := ratios s.first ++ ratios s.second
  ((s.last.zip s.codes).map fun (f,c) =>
    let h := r % s.m + c.k
    if c.a * s.m + h % s.m == j then
      (if r < s.m then f.c else f.d) * weight q (if h < s.m then c.v else plus c.v s.L)
    else 0).sum
def matrix (s : CaseData) : List V :=
  let indices := List.range (s.m * s.bases.length)
  indices.map fun i => indices.map fun j => entry s i j

def laplace : Nat → List V → Int
  | _, [] => 1
  | 0, _::_ => 0
  | n+1, x :: xs => ((List.range x.length).map fun j =>
      (if j % 2 == 0 then 1 else -1) * (x[j]?.getD 0) *
       laplace n (xs.map (fun y => y.eraseIdx j))).sum
def det (A : List V) := laplace A.length A

def rows := [0,1,2,3]
def cols := [0,1,2]
def g : V := [2,3,5,7]
def h : V := [11,13,17]
def w : List V := [[1,1,19],[1,1,23],[1,1,29],[31,37,41]]
def pairs : List (List Nat) := [[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]]
def coeff (I J : List Nat) : Int :=
  (I.map (fun i => g[i]?.getD 0)).prod * (J.map (fun j => h[j]?.getD 0)).prod *
  (I.map (fun i => (J.map (fun j => (w[i]?.getD [])[j]?.getD 0)).prod)).prod
def indicator (p : Bool) : Int := if p then 1 else 0
def term (s n : Nat) : Term :=
  let i := n / 3
  let j := n % 3
  let I := if s == 0 then [i] else if s == 1 then rows.erase i else pairs[i]?.getD []
  let e := (List.range 6).map fun k =>
    (indicator (I.contains (k/2)) - indicator (I.contains 3)) *
    (indicator (j == k%2) - indicator (j == 2))
  ⟨e, coeff I [j], coeff (rows.filter (fun u => !(I.contains u))) (cols.erase j)⟩
def face (s : Nat) (indices : List Nat) := indices.map (term s)
def independent : List Term → Bool
  | [] => true
  | x::xs => xs.all (fun y => minor x y != 0) && independent xs

theorem two_columns :
    independent (face 0 (List.range 12)) &&
    independent (face 1 (List.range 12)) &&
    independent (face 2 (List.range 18)) := by decide +kernel
#print axioms two_columns

def s1 : CaseData := ⟨
  face 1 [2, 4, 6],
  face 2 [0, 4, 11],
  face 0 [0, 1, 3, 5, 7, 8],
  [[1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0]], 3, [1, 0, 1, 1, 0, 0], [-2, 1, -1, -1],
  [⟨0,0,[0, 0, 0, 0]⟩, ⟨1,0,[0, 0, 0, 0]⟩, ⟨1,1,[1, 0, 0, 0]⟩, ⟨0,2,[2, -1, 1, 1]⟩, ⟨0,1,[1, 0, 1, 0]⟩, ⟨1,2,[1, 0, 0, 1]⟩]⟩
theorem id1 : identities s1 && bounds s1 := by decide +kernel
theorem det1 : det (matrix s1) ≠ 0 := by decide +kernel
#print axioms id1
#print axioms det1

def s2 : CaseData := ⟨
  face 0 [0, 4, 8],
  face 2 [6, 13, 17],
  face 1 [1, 2, 3, 5, 6, 7],
  [[0, -1, 0, 0, 0, 0], [1, 1, 0, 0, 0, 0]], 3, [0, -1, -1, -1, 0, 0], [-1, -1, 1, -2],
  [⟨0,0,[0, 0, 0, 0]⟩, ⟨1,0,[0, 0, 0, 0]⟩, ⟨1,1,[1, 0, 0, 0]⟩, ⟨0,2,[1, 1, -1, 2]⟩, ⟨0,1,[0, 1, -1, 1]⟩, ⟨1,2,[1, 1, 0, 1]⟩]⟩
theorem id2 : identities s2 && bounds s2 := by decide +kernel
theorem det2 : det (matrix s2) ≠ 0 := by decide +kernel
#print axioms id2
#print axioms det2

def s3 : CaseData := ⟨
  face 0 [0, 4, 8],
  face 1 [1, 5, 6],
  face 2 [0, 5, 6, 10, 13, 17],
  [[1, 0, 1, 0, 0, 0], [0, 0, -1, 0, -1, 0]], 1, [0, 0, 0, 0, 0, 0], [0, 0, 0, 0],
  [⟨0,0,[0, 0, 0, 0]⟩, ⟨0,0,[1, 1, -1, 0]⟩, ⟨1,0,[0, 0, 0, 0]⟩, ⟨0,0,[2, -1, -1, 1]⟩, ⟨1,0,[-1, 1, 1, -2]⟩, ⟨1,0,[-1, 0, 2, -1]⟩]⟩
theorem id3 : identities s3 && bounds s3 := by decide +kernel
theorem det3 : det (matrix s3) ≠ 0 := by decide +kernel
#print axioms id3
#print axioms det3

def s4 : CaseData := ⟨
  face 0 [0, 4, 8],
  face 1 [1, 5, 6],
  face 2 [0, 5, 10],
  [[1, 0, 1, 0, 0, 0]], 1, [0, 0, 0, 0, 0, 0], [0, 0, 0, 0],
  [⟨0,0,[0, 0, 0, 0]⟩, ⟨0,0,[1, 1, -1, 0]⟩, ⟨0,0,[2, -1, -1, 1]⟩]⟩
theorem id4 : identities s4 && bounds s4 := by decide +kernel
theorem det4 : det (matrix s4) ≠ 0 := by decide +kernel
#print axioms id4
#print axioms det4

def s5 : CaseData := ⟨
  face 0 [0, 4, 8],
  face 1 [1, 5, 6],
  face 2 [6, 13, 17],
  [[0, 0, -1, 0, -1, 0]], 1, [0, 0, 0, 0, 0, 0], [0, 0, 0, 0],
  [⟨0,0,[0, 0, 0, 0]⟩, ⟨0,0,[-1, 1, 1, -2]⟩, ⟨0,0,[-1, 0, 2, -1]⟩]⟩
theorem id5 : identities s5 && bounds s5 := by decide +kernel
theorem det5 : det (matrix s5) ≠ 0 := by decide +kernel
#print axioms id5
#print axioms det5

end Arithmetic
