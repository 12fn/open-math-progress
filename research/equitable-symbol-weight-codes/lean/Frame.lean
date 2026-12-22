import Std
namespace Fr
abbrev Block := List Nat
abbrev Entry := Nat × Block

def subX (n x y : Nat) : Nat :=
  if n == 27 then (x%3+3-y%3)%3 + 3*((x/3%3+3-y/3%3)%3) + 9*((x/9+3-y/9)%3)
  else if n == 39 || n == 51 then
    let p := n/3
    (x%p+p-y%p)%p + p*((x/p+3-y/p)%3)
  else (x+n-y)%n

def sub (n x y : Nat) := subX n (x%n) (y%n) + n*((x/n+5-y/n)%5)

def diff (n : Nat) (b : Block) : List Nat :=
  b.flatMap fun x => (b.filter (· != x)).map (sub n x)

def hist (xs : List Nat) := (xs.map (fun x => 2^(12*x))).sum
def sig (n : Nat) (b : Block) (x : Nat) := (b.map (fun y => 2^(sub n y x))).sum
def unique (xs : List Nat) := xs.eraseDups.length == xs.length

def shape (n : Nat) (B : List Entry) (E : List Block) : Bool :=
  let v := 5*n
  n ≥ 25 && n ≤ 60 &&
  B.length == n+5 && hist (B.map Prod.fst) == hist (List.range (n+5)) &&
  B.all (fun (r,b) => r < n+5 && (b.length == 5 || (r < n && b.length == 4)) &&
    b.all (· < v)) &&
  hist (B.flatMap Prod.snd) == hist (List.range v) &&
  E.length == 24 && E.all (fun b => b.length == 5 &&
    (b.zipIdx.all fun (x,j) => x < v && x/n == j))

def rows (n : Nat) (B : List Entry) (E : List Block) : Bool :=
  let r := B.flatMap fun (i,b) => if i < n then b.map (fun x => subX n (x%n) i) else []
  (List.range 5).all fun j =>
    let w := r ++ E.map (fun b => b[j]! % n)
    (List.range n).all (fun i => w.count i == 4 || w.count i == 5)

def balance (n : Nat) (B : List Entry) (E : List Block) : Bool :=
  let u := hist (B.flatMap fun b => diff n b.2)
  let v := hist (E.flatMap (diff n))
  5*u + v == 20*hist (List.range (5*n) |>.drop 1) &&
  (List.range 5).all (fun j =>
    hist (E.flatMap fun b => (b.filter (fun x => x/n != j)).map
      (fun x => sub n x b[j]!)) * 5 == v)

def simple (n : Nat) (B : List Entry) (E : List Block) : Bool :=
  let full := B.flatMap fun (_,b) => if b.length == 5 then b.map (sig n b) else []
  unique (full ++ E.map (fun b => sig n b b[0]!)) &&
  B.all (fun (_,b) => b.length == 5 || unique (b.map (sig n b)))

end Fr
