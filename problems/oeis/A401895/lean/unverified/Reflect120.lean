import front
namespace A401895.Prefix
open Lean Elab Command

private def edgeTerm (p : Edge) : CommandElabM (TSyntax `term) :=
  `(Edge.mk $(quote p.u) $(quote p.v) $(quote p.a) $(quote p.b))

private def frameTerm (f : Frame) : CommandElabM (TSyntax `term) := do
  let entries ← f.edges.toArray.mapM edgeTerm
  `(Frame.mk $(quote f.depth) [$[$entries],*])

/-- Evaluate the proposed intermediate frames, then have the kernel check
each transition. The final equality follows by transitivity. -/
private def certifyRun (width blocks maxNodes : Nat) : CommandElabM Unit := do
  let name (stem : String) (i : Nat) := mkIdent (.mkSimple (stem ++ toString width ++ "_" ++ toString i))
  let j := width-1
  let mut current := badFrame j blocks
  let mut counter := 0
  let mut state := name "prefixFrame" counter
  let mut chain := name "prefixChain" counter
  let initial ← frameTerm current
  elabCommand (← `(private def $state : Frame := $initial))
  elabCommand (← `(private theorem $chain :
    runSteps 0 (some (badFrame $(quote j) $(quote blocks))) = some $state := by decide +kernel))
  let mut total := 0
  while !current.edges.isEmpty do
    let mut step := 0
    let mut cost := 0
    while step == 0 || (cost + current.edges.length ≤ maxNodes && !current.edges.isEmpty) do
      cost := cost + current.edges.length
      let some child := advance current | throwError "a terminal state was reached at {current.depth}"
      current := child
      step := step+1
    counter := counter+1
    let childName := name "prefixFrame" counter
    let stepName := name "prefixStep" counter
    let nextChain := name "prefixChain" counter
    let record ← frameTerm current
    elabCommand (← `(private def $childName : Frame := $record))
    elabCommand (← `(private theorem $stepName :
      runSteps $(quote step) (some $state) = some $childName := by decide +kernel))
    elabCommand (← `(private theorem $nextChain :
      runSteps $(quote (total+step)) (some (badFrame $(quote j) $(quote blocks))) = some $childName := by
        rw [show $(quote (total+step)) = $(quote total) + $(quote step) by decide,
          runSteps_add, ($chain:term), ($stepName:term)]))
    state := childName
    chain := nextChain
    total := total+step
  let result := mkIdent (.mkSimple ("purityCheck" ++ toString width))
  elabCommand (← `(theorem $result :
    runSteps $(quote total) (some (badFrame $(quote j) $(quote blocks))) =
      some ⟨$(quote current.depth), []⟩ := $chain))

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000
run_cmd certifyRun 120 20 1200

end A401895.Prefix
#print axioms A401895.Prefix.purityCheck120
