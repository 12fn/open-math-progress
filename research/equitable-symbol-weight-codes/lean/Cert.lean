import Std

namespace ESW
abbrev Word := List Nat

def agreements : Word → Word → Nat
  | x::xs, y::ys => (if x == y then 1 else 0) + agreements xs ys
  | _, _ => 0

def pairs (p : Word → Word → Bool) : List Word → Bool
  | [] => true
  | w::ws => ws.all (p w) && pairs p ws

def cols : Nat → List Word → List Word
  | 0, _ => []
  | n+1, W => W.map (fun w => w.headD 0) :: cols n (W.map List.tail)

def check (q n M l : Nat) (mixed : Bool) (C : List Word) : Bool :=
  C.length == M &&
  C.all (fun w => w.length == n && w.all (· < q) &&
    (List.range q).all (fun a => w.count a == n/q || w.count a == (n+q-1)/q)) &&
  pairs (fun u v => if mixed then decide (agreements u v ≤ l)
                    else agreements u v == l) C &&
  (cols n C).all (fun c => (List.range q).all (fun a =>
    if mixed then c.count a == 2 || c.count a == 3 else c.count a == 5))

def simple (q n : Nat) (C : List Word) : Bool :=
  let blocks := (cols n C).flatMap fun c => (List.range q).map fun r =>
    (c.zipIdx.filter (fun t => t.1 == r)).map Prod.snd
  blocks.eraseDups.length == q*n

end ESW
