import W10
open Lean
partial def visitConst (env : Environment) (s : NameSet) (n : Name) : NameSet :=
  if s.contains n || !(`A262954).isPrefixOf n then s
  else
    let s := s.insert n
    match env.find? n with
    | none => s
    | some info => info.getUsedConstantsAsSet.toList.foldl (visitConst env) s
run_cmd do
  let env ← getEnv
  let s := [`A262954.Weights.short_failure, `A262954.Pack.encoded, `A262954.Pack.bit,
    `A262954.Pack.mask, `A262954.Pack.initial, `A262954.Pack.encode_add,
    `A262954.small, `A262954.sq_ne_eight, `A262954.Remaining.obs,
    `A262954.Fourth.least_33].foldl (visitConst env) {}
  for n in s.toList do
    IO.println n
