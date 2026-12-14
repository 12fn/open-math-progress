import OrQuartic6
open Lean
set_option maxHeartbeats 0
run_cmd do
  let env ← getEnv
  let mut todo := [`FourSquareRefinement.Oriented.ten_square,`FourSquareRefinement.LongSum.fourth,`FourSquareRefinement.Oriented.failure,`FourSquareRefinement.Ratios.uniform]
  let mut visited := ({} : NameSet)
  let mut entries := #[]
  repeat
    match todo with
    | [] => break
    | k :: ks =>
      todo := ks
      if visited.contains k then continue
      visited := visited.insert k
      if !(`FourSquareRefinement).isPrefixOf k then continue
      let some c := env.find? k | continue
      entries := entries.push k.toString
      for x in c.type.getUsedConstants do
        if !visited.contains x then todo := x :: todo
      if let some v := c.value? (allowOpaque := true) then
        for x in v.getUsedConstants do
          if !visited.contains x then todo := x :: todo
  IO.println (String.intercalate "\n" entries.toList)
