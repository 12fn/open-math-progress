import Mathlib
namespace ReverseAddBitBoundary
abbrev Digit := BitVec 4
abbrev State := List Digit × List Digit

def column (a b : Digit) (c : Bool) : Digit × Bool :=
  let s : BitVec 5 := a.setWidth 5 + b.setWidth 5 + if c then 1 else 0
  let carry := !(s.ult 10)
  ((s - if carry then 10 else 0).setWidth 4, carry)

def addWords : List Digit → List Digit → Bool → List Digit × Bool
  | a::as,b::bs,c =>
      let dc := column a b c
      let rest := addWords as bs dc.2
      (dc.1::rest.1,rest.2)
  | _,_,c => ([],c)

def next (c : Bool) (s : State) : State :=
  let low := (addWords s.1 s.2 false).1
  let high := addWords s.1.reverse s.2.reverse c
  let word := high.1.reverse
  (low, List.zipWith (fun x y => if high.2 then x else y) (1::word.dropLast) word)

def hits (s : State) : Bool :=
  (List.range 10).all fun d => (s.1++s.2).any fun x => x == BitVec.ofNat 4 d

def survives : List Bool → State → Bool
  | [],s => !hits s
  | c::cs,s => !hits s && survives cs (next c s)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem power_boundary (cs : Fin 39 → Bool) :
    survives (List.ofFn cs) (List.replicate 15 0, 1::List.replicate 14 0) = false := by
  simp only [List.ofFn_succ, List.ofFn_zero, survives, next, addWords,
    List.replicate_succ, List.replicate_zero, List.reverse_cons, List.reverse_nil,
    List.append_nil, List.nil_append, List.cons_append, List.dropLast_cons₂,
    List.dropLast_singleton, List.zipWith_cons_cons, List.zipWith_nil_left,
    hits, List.range_succ, List.range_zero, List.all_cons, List.all_nil,
    List.any_cons, List.any_nil, List.all_append, column]
  bv_decide

end ReverseAddBitBoundary
