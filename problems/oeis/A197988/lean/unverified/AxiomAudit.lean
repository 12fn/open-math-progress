import salvage
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  for (name,info) in env.constants.toList do
    if name.toString.startsWith "OMA.S_oeis_a197988." || name == ``reach_of_rank then
      match info with
      | .thmInfo _ =>
        count := count+1
        let axioms ← Lean.collectAxioms name
        for ax in axioms do
          unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
            throwError "Forbidden axiom {ax} in {name}"
      | _ => pure ()
  logInfo m!"Audited {count} theorems: only propext, Classical.choice and Quot.sound occur."
