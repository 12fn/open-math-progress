import Tblock

open Lean in
run_cmd do
  let env ← getEnv
  let mut work := #[`OMA.A277312.main_of_rows,`OMA.A277312.sqList_bound,`OMA.A277312.sqList_exact]
  let mut seen : NameSet := {}
  for _ in [:50000] do
    if work.isEmpty then break
    let n := work.back!
    work := work.pop
    if seen.contains n then continue
    seen := seen.insert n
    if let some ci := env.find? n then
      if n.toString.startsWith "Aux." || n.toString.startsWith "Erdos980Mertens." || n.toString.startsWith "SelbergSieve." || n.toString.startsWith "OMA." || n.toString.startsWith "FactorCounting." || n.toString.startsWith "_private." then
        IO.println s!"dep {n}"
        for name in (ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map fun e => e.getUsedConstants).getD #[]) do
          if !seen.contains name then work := work.push name
