# Allowing a miss without storing the page

> **Status — written by an AI referee and checked by two more AI sessions.** Claude Opus wrote the argument and ran simulations. The AI session preparing this page checked each step, made the page selection explicit for few types, and wrote [independent exact checks](checks/bypass.py). No human review or Lean proof.

Use the [same slots and fault costs](README.md#the-rules). Both players can now bypass. Either, both or neither may also rearrange residents for free. A load replaces at most one page. A bypass leaves the resident set unchanged.

**Theorem.** There are $`n\ge1`$ shared slots and finitely many types. Type $`i`$ has $`k_i\ge1`$ dedicated slots. Let $`I`$ contain the types with at least $`k_i+1`$ possible pages. For $`|I|\ge n+1`$, take the $`n+1`$ largest capacities in $`I`$. Write $`J`$ for those types and put

```math
L=n+\sum_{i\in J} k_i .
```

The optimal deterministic ratio is **$`L+1`$**. This is one more than [the mandatory insertion ratio with fixed slots](proof.md#5-extension-to-unequal-capacities-and-more-types). For common capacity $`k`$ the answer with bypassing is $`(n+1)(k+1)`$. For one slot per type it is $`2n+2`$.

Brehob, Enbody, Torng and Wagner already give the unit-capacity lower construction and claim the sharp bound with rearrangement. They also give 4 for two types and one shared slot with fixed placements. See [prior work](PRIOR_WORK.md) for the distinction between these claims and the later tables.

## Lower bound by omitting one page

Choose $`k_i+1`$ pages from each type in $`J`$. That gives $`L+1`$ pages for $`L`$ usable slots. At each of $`T`$ steps ask for any one of these pages missing online. Even free rearrangement cannot prevent a miss. For a deterministic rule this gives a definite input.

For each chosen page $`q`$, fix a placement of all the others. There are still at least $`k_i`$ pages per type to fill the dedicated slots. The remaining $`n`$ pages fill the companion. Offline can bypass every occurrence of $`q`$ and load each other page into its fixed place on its first appearance. This costs at most $`L`$ plus the frequency of $`q`$. Some frequency is at most $`T/(L+1)`$. Thus

```math
A=T,\qquad \mathrm{OPT}\le L+\frac{T}{L+1}.
```

Taking arbitrarily large $`T`$ excludes every smaller factor.

## Upper bound by bypassing at a reset

Start with no marks. Ignore hits. On a miss for page $`p`$ of type $`i`$, use the following rule, breaking ties by slot order.

1. Load and mark in an unmarked dedicated slot of type $`i`$ if possible. Otherwise use an unmarked shared slot if one exists.
2. If both fail, form $`S`$ from the types of all shared marks together with $`i`$. Erase all marks of types in $`S`$ and **bypass** $`p`$.

A marked slot keeps its page until the mark is erased. Each shared mark implies that every dedicated slot of its type is marked. This holds when the shared mark is made and a reset clears the entire type together.

At a reset let $`Q`$ be the pages losing their marks. Every shared slot is marked. The triggering type also has all its dedicated slots marked. Each type in $`S`$ therefore has its dedicated marks and at least one further page, either in shared storage or on this miss. In particular $`S\subseteq I`$, $`|S|\le n+1`$ and

```math
|Q|=n+\sum_{i\in S}k_i\le L.
```

All those pages are distinct, and $`p`$ is outside $`Q`$. Only $`|Q|`$ slots can serve these types, even after rearrangement.

**Charge one offline fault to each reset.** Look at the triggering request and the requests that created the disappearing marks.

* If offline bypassed any of those requests, charge one such bypass.
* Otherwise offline held each marked page just after its marking request and holds $`p`$ after the trigger. Some page of $`Q`$ must then be absent. Charge the load that first evicted it after its marking request, up to and including the trigger.

No two resets charge the same bypass. A miss either creates one mark or triggers a reset, and a mark disappears only once. Nor can two resets charge the same load. A load evicts at most one page, and a second charge for that page needs a fresh mark made strictly after the earlier reset.

Hence the number of resets is at most $`\mathrm{OPT}`$. Every online fault either makes a mark or triggers a reset. Count erased marks, remaining marks and triggers to obtain

```math
A\le (L+1)\mathrm{OPT}+n+\sum_i k_i .
```

The rule makes no swaps. The charge uses only the offline resident set and the fact that a load evicts at most one page.

## Fewer types

When $`1\le |I|\le n`$, use $`J=I`$. The upper proof is unchanged. If those types together have at least $`L+1`$ pages, first select $`k_i+1`$ from each. This uses $`\sum_{i\in I} k_i+|I|\le L+1`$ pages. Complete the selection arbitrarily within $`I`$ to exactly $`L+1`$. Removing any one still leaves every dedicated pool fillable. The lower proof now gives equality too. If all the pages of these types fit, or if no type can overflow, a fixed placement costs only a bounded number of faults and the theorem's formula does not apply.

**Without bypassing**, the upper bound $`L`$ survives by [§5 of the proof](proof.md#5-extension-to-unequal-capacities-and-more-types). With fewer than $`n+1`$ types the criterion based on the largest minimally infeasible set can already fail for a fixed page set. At $`n=2`$, with dedicated capacities $`(2,1)`$ and three pages of each type, the referee found that always asking for the missing page forces less than 5. The referee reported a cycle of 89 online faults against 18 offline and a lower bound of 4.90. For capacities $`(1,1)`$ and page counts $`(3,2)`$ the referee obtained 4. The [separate calculation](two-types.md) verifies these observations and goes further.

## Independent checks

[The small-state program](checks/bypass.py) enumerates physical placements for the lower construction. For the upper rule it explores all reachable pairs of a marking state and a freely rearranging offline set, for seven small choices of capacities and alphabets. Feasibility is checked by assigning pages to slots. It checks at each transition that the reset count plus the number of marked pages missing offline increases by at most the offline cost. These tests supplement the proof.
