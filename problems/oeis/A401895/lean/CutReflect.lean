import Cut
namespace A401895.Prefix
open Lean Elab Command

/-- Gauss reduction supplies the short direction used for the certificate.
Only the explicit integers it proposes enter a proof. -/
private def shorter : Nat → ℤ → ℤ → ℤ → ℤ → ℤ × ℤ
  | 0,x,y,_,_ => (x,y)
  | n+1,x,y,a,b =>
    let N := x*x+y*y
    let m := (2*(x*a+y*b)+N)/(2*N)
    let u := a-m*x
    let v := b-m*y
    if u*u+v*v ≥ N then (x,y) else shorter n u v x y

private def proposeCut (k : Nat) (p : Edge) : Cut := Id.run do
  let q : ℤ := 10^k
  let A : ℤ := p.v
  let B : ℤ := p.u
  let X : ℤ := p.a
  let Y : ℤ := p.b
  let E := (3*X*Y+2)/q
  let F := 2*q^2-3*A*B
  let inv := Int.gcdA (3*X) q
  let t := -(3*Y)*inv%q
  let N := 3*A*q
  let (xx,yy) := shorter (10*k+20) 8 (3*(B+A*t)%N) 0 N
  let d := xx/8
  let e := (yy-3*B*d)/(3*A)
  let m := d*inv%q
  let c := -E*m%q
  let l := F*q-3*(q+A+B)
  let h := F*q
  let G := -3*(B*d+A*e)
  let low := min (d*l) (d*h)+min 0 (G*q)-3*A*c
  let high := max (d*l) (d*h)+max 0 (G*q)-3*A*c
  let denom := 3*A*q
  let first := -((-low)/denom)
  let last := high/denom
  let roots := (List.range (last+1-first).toNat).map fun i =>
    let j := first+i
    let D := c*q+q^2*j+d*(B*q^2+Y)-e*(A*q^2+X)
    Int.sqrt (D^2+4*d*e*(2*(q^6-1)/3))
  return ⟨d,e,m,c,first,roots⟩

private def sint (x : ℤ) : CommandElabM (TSyntax `term) :=
  if x < 0 then `(-$(quote x.natAbs)) else pure (quote x.natAbs)

private def cutSyntax (w : Cut) : CommandElabM (TSyntax `term) := do
  let roots ← w.roots.toArray.mapM sint
  `(Cut.mk $(←sint w.d) $(←sint w.e) $(←sint w.m) $(←sint w.c) $(←sint w.first)
    [$[$roots],*])

private def checkWidth (k : Nat) : CommandElabM Unit := do
  let es := frontier (k-1)
  let ws := es.map (proposeCut k)
  if !(validCuts (10^k) es ws) then throwError "middle-block certificate failed at {k}"
  let terms ← ws.toArray.mapM cutSyntax
  let name := mkIdent (.mkSimple ("witnessCuts" ++ toString (3*k)))
  let proof := mkIdent (.mkSimple ("verifiedCuts" ++ toString (3*k)))
  elabCommand (← `(private def $name : List Cut := [$[$terms],*]))
  elabCommand (← `(theorem $proof : validCuts (10^$(quote k)) (frontier $(quote (k-1))) $name = true := by
    decide +kernel))

set_option maxHeartbeats 10000000
set_option maxRecDepth 100000
run_cmd checkWidth 121

theorem no_width363 {s : List ℕ} (small : ∀ d ∈ s, d < 10)
    (h7 : Nat.ofDigits 10 s % 10 = 7) (h8 : Nat.ofDigits 10 s.reverse % 10 = 8)
    (len : s.length = 363) :
    3*Nat.ofDigits 10 s.reverse*Nat.ofDigits 10 s+2 ≠ 2*10^(2*s.length) :=
  excluded_by_cuts small h7 h8 (j:=120) len verifiedCuts363

end A401895.Prefix
#print axioms A401895.Prefix.no_width363
