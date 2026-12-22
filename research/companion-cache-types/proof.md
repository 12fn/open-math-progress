# The deterministic ratio for companion paging without bypassing or rearranging

## 1. Statement and conventions

The question is in [Epstein and van Stee, §4](https://math.haifa.ac.il/lea/calcache.pdf#page=12). See [prior work](PRIOR_WORK.md) for earlier bounds and model differences.

**Theorem.** For every integer $`n\ge1`$, with $`n+1`$ types, one dedicated slot per type, $`n`$ shared slots, and at least two pages available per type, the optimal deterministic competitive ratio is exactly $`K=2n+1`$. In particular it is **5** for three types and two shared slots. The lower bound uses two pages per type. The upper bound places no limit on the number of pages per type.

Use the [rules on the main page](README.md#the-rules). Both players start empty. A hit leaves the cache unchanged. Each miss writes exactly one compatible physical slot, at unit cost. Write $`A(\sigma)`$ for the number of faults, and $`\mathrm{OPT}(\sigma)`$ for the minimum offline cost under the same rules. A ratio $`r`$ allows $`A(\sigma)\le r\,\mathrm{OPT}(\sigma)+b`$ for a constant $`b`$ independent of the sequence. All arguments concern finite sequences. They also work with fixed initial contents by the simulation below.

## 2. A lazy simulation

Suppose a virtual path assigns compatible pages to labelled slots. It contains each request when served. Count a unit for every slot written between services, including writes that the demand-paging rules would not permit at that time. From any real initial cache we can serve the same requests legally with at most the number of virtual writes plus the number of slots. No alignment at the end is required.

Maintain the number $`D`$ of slots where the real and virtual contents differ. Initially $`D`$ is at most the number of slots. Leave the real cache alone on every real hit, even if the page is in a different slot. On a real miss, select a virtual slot containing the request at service time and load the page there in the real cache. This is legal, creates no duplicate and reduces $`D`$ by exactly one. A virtual write increases $`D`$ by at most one. Summing proves the claim. Equivalently, two successive real loads into one slot require an intervening virtual write to that slot. The first real load can use the initial allowance.

This simulation is causal given the virtual operations through service. Thus if a convention allows voluntary evictions or paid prefetches, a deterministic strategy using them can be shadowed online, with additive overhead at most the cache size. For empty slots in the virtual cache, count only disagreement at occupied virtual slots. Deletion then never increases the count. This reduces a lower bound to strategies that write only the incoming page on a miss, and an upper bound against a more permissive offline player follows by shadowing it with an additive constant. A preloaded cache can likewise be shadowed from empty and conversely. For the ordinary empty-start demand model we use the constants below directly.

## 3. Lower bound by one offline path per online slot

Use the $`2n+2`$ pages in pairs by type. Maintain a **label** for each online slot. A main (dedicated) slot is labelled with its page. A shared slot is labelled with the type of its page. For empty main slots choose arbitrary default pages of the appropriate types, and for empty shared slots choose arbitrary default types. Labels on empty slots cost nothing and store no data. A load can change only the label of the slot it writes.

At each step choose a type $`i`$ absent from the $`n`$ shared labels. Request the page $`p`$ of type $`i`$ different from the label on its main slot. It is missing, even for a partially filled cache. This choice can be repeated for any prescribed length $`T`$. Against a deterministic strategy it defines an ordinary sequence of length $`T`$ costing $`T`$ online.

Associate to each of the $`K`$ online slots a separate virtual offline cache with all but one of the chosen pages. Call its missing page the hole. Maintain these requirements before every request.

* For a main slot the corresponding hole is its exact label.
* For a shared slot the corresponding hole has its labelled type. Either page of that type suffices.

Every required cache exists initially. For hole $`q`$ put its mate in the main slot of that type, put one of each other pair in its main slot, and put their mates in the shared slots. Different paths may coincide. In any such full placement, the hole type has no shared page, and each other type has one.

**All paths hit $`p`$.** A main hole differs from $`p`$ by the request rule or by type. No shared hole even has type $`i`$. Serve $`p`$ in every virtual cache before the following update. If the online strategy writes slot $`s`$, adjust only the path for $`s`$.

* If $`s`$ is the main slot of $`i`$, its path lacks the old label $`q`$ and holds $`p`$ in its own main slot of $`i`$. Write $`q`$ over $`p`$ there. The new hole is $`p`$.
* If $`s`$ is shared with old label $`j`$, its path lacks a page $`q`$ of type $`j\ne i`$. It has a shared page of type $`i`$. Write $`q`$ over that shared page, leaving a hole of type $`i`$ as required. The virtual shared slot used here need not have the same index as $`s`$.

Both changes use one physical write. The requirements hold again, including after a first load into an empty online slot. No warm-up assumption on the online cache has been used.

The total number of virtual writes is $`T`$, so some path makes at most $`T/K`$ writes. Apply §2 to that path alone. Thus
```math
 A(\sigma)=T,\qquad \mathrm{OPT}(\sigma)\le K+T/K .
```
If $`0\le r<K`$ were competitive, then $`(1-r/K)T\le rK+b`$ for every $`T`$, impossible.

## 4. Matching upper bound

The phase argument adapts [Fiat, Mendel and Seiden](https://www.cs.tau.ac.il/~fiat/comp_caching.pdf) and [Mendel and Seiden, Fig. 2 and Propositions 2–3](https://arxiv.org/pdf/cs/0406036#page=5). The important implementation choice here is to process **only the online fault subsequence** for marking. A first request to a type in a phase might hit in shared storage. Marking such hits could obstruct the placement invariant.

Start with no marks. Ignore hits entirely. On a miss for type $`i`$ do the following.

1. Use its main slot if unmarked. Otherwise use any unmarked shared slot, with a fixed tie order.
2. If both choices fail, erase all marks, starting a new phase, and use the main slot of $`i`$.
3. Load the incoming page into the chosen slot and mark that slot.

No marked slot is overwritten in its phase. Each phase costs at most $`K`$. Each shared mark has its type's main slot marked too. All marked pages are distinct and were loaded during this phase.

At a reset, let $`S`$ be the types of the shared marks together with the triggering type. All $`n`$ shared slots are marked, and every main slot of $`S`$ is marked. These $`n+|S|`$ distinct pages and the new page all have types in $`S`$. Only $`n+|S|`$ slots can hold them. Hence after serving the triggering request, an offline cache must lack at least one of the preceding marked pages. It held that page at its marking request. There must have been an offline fault strictly after that page's marking request and at or before the triggering request, even if the latter was an offline hit.

Rearrangement alone preserves the resident set, so this reasoning even permits offline rearrangement. For each completed phase charge such a fault. The intervals from its first miss **exclusive** through the first miss of the next phase **inclusive** are disjoint. This use of the endpoints requires no bypassing. It follows that there are at most $`\mathrm{OPT}(\sigma)+1`$ phases, and
```math
 A(\sigma)\le K\,\mathrm{OPT}(\sigma)+K .
```
Together §§3–4 prove the theorem. No enumeration or assumption about the exact work function of a demand cache is needed.

## 5. Extension to unequal capacities and more types

Let there be a finite number $`m`$ of types, with $`k_i\ge 1`$ dedicated slots for type $`i`$. Call a type eligible if it has at least $`k_i+1`$ pages. Suppose at least $`n+1`$ types are eligible. Write $`I`$ for their set. Under the same rules the exact deterministic ratio is
```math
 L=n+\max_{S\subseteq I,\ |S|=n+1}\sum_{i\in S} k_i .
```
In particular uniform associativity $`k`$ gives $`(n+1)(k+1)-1`$. This section is a paper proof.

For the lower bound restrict requests to a maximizing set and $`k_i+1`$ pages of each chosen type. Only $`L`$ slots can be used from empty. Label only these slots, using only the chosen pages and types even for empty slots. Pick a type absent from shared labels, then a page of that type outside all its dedicated labels. Each full virtual cache on these slots has one hole among $`L+1`$ pages. It contains all remaining pages of the hole type in their dedicated slots, and exactly one shared page for every other selected type. Such a placement is obtained by filling the dedicated slots first. Use the requirements of §3 for each slot individually. For a dedicated update the new request is among the virtual dedicated pages of its type, so replace it by the old hole in that very slot. For a shared update the old hole type differs from the request type, so replace the shared page of the request type by the old hole. The same averaging and simulation give the lower bound $`L`$.

For the upper bound use unmarked dedicated slots of the incoming type before unmarked shared slots. Upon blockage let $`S`$ be as in §4 and erase **only marks of types in $`S`$**, then load and mark in a dedicated slot. This is the selective reset in Mendel and Seiden's partition applied to misses. Every type with a shared mark has all its dedicated slots marked. Indeed, the rule exhausts those slots before marking a shared slot, and erases the marks of a type together. The set $`S`$ contains at most $`n+1`$ types. Each type in it is eligible, witnessed by its dedicated marks and either a shared mark or the distinct incoming page. The erased pages are distinct. They number $`n+\sum_{i\in S}k_i\le L`$, and together with the triggering page cannot fit by the same count. Every miss creates one mark. At most $`n+\sum_i k_i`$ marks remain at the end.

To count resets, take an erased page absent just after offline service of the trigger. Charge the offline overwrite that first removed it strictly after its marking request and through the trigger inclusive. Distinct pages cannot charge the same overwrite. For the same page, a later erased mark must have been created after the earlier reset, since the trigger itself was different from all erased pages. Thus that page's charged intervals are disjoint too. This proves at most one reset per offline fault in aggregate, even though marks can survive resets. This charge also works if offline may rearrange residents while evicting at most one per load. The resulting bound is $`L\,\mathrm{OPT}+n+\sum_i k_i`$.

If $`1\le |I|\le n`$, the same upper proof works with $`L=n+\sum_{i\in I}k_i`$. The lower proof needs a type missing from the shared labels. That step can fail. See [the two-type calculations](two-types.md). The eligibility refinement and this observation are due to the AI referee.

## 6. Relation to the computational certificate

For the rest of this section, take two pages per type and a full online cache. Each step asks for its unique missing page. Let virtual placements be full as well. Let $`W(C)`$ be the minimum virtual writes to end at placement $`C`$ after all requests so far, allowing arbitrary initial placement. After serving $`p`$ use
```math
 W'(D)=\min_{C\ni p}\{W(C)+\delta(C,D)\},
```
where $`\delta`$ counts changed main slots and new shared pages. For a pair of consecutive placements leave each persistent shared page in its physical slot, and assign new shared pages bijectively to the remaining slots. Do this forward along the entire path, so all transition minima hold simultaneously. Changed slots may be cleared before inserting their new contents. Conversely each changed main slot and each new shared page requires a write. This proves the recurrence for virtual paths. Section 2 gives the required legal offline interpretation of a minimizing path.

Subtract the minimum from every coordinate after each step. Let $`d`$ be the minimum just subtracted, $`x`$ the old normalized vector and $`y`$ the new one, with the online labels carried along. The sum of the successive $`d`$ is the final unnormalized minimum. For slot $`s`$ let $`m_s(x)`$ minimize $`x`$ over its hole requirement from §3. Put $`F(x)=\sum_s m_s(x)`$. Applying the update of §3 to each minimizing endpoint gives
```math
 Kd+F(y)\le F(x)+1.
```
Consequently $`H=\max(0,F-1)`$ also satisfies $`H(x)\ge Kd-1+H(y)`$. Indeed if $`H(y)>0`$ subtract one on both sides of the inequality for $`F`$. If $`H(y)=0`$ and $`d>0`$, all qualifying endpoints serve the request, so $`m_s(x)\ge d`$ for every $`s`$. For $`H(y)=d=0`$ there is nothing to show. At the zero vector $`H=0`$. Telescoping gives $`K\sum d\le T`$. The checker also verifies that this formula agrees exactly with the [finite computation](checks/README.md) at ratio 5 for all reachable normalized states at $`n=2`$. Only the inequality, proved here, is needed.

### Full-state reduction if using the graph alone

For clarity, the graph certificate can also be used without the label argument for partial states. Fix one page $`z`$ out of the $`K+1`$. While the online cache holds fewer than $`K`$ distinct pages, request a missing page other than $`z`$. The prefix up to and including the load making it full (or the entire sequence if it never fills) costs offline at most $`K`$ by §2 using a constant placement missing $`z`$. The online strategy is in the demand model of §2, so once full it stays full. On the suffix request the unique missing page. With free choice of starting placement for the virtual suffix, §2 adds at most $`K`$ to its cost from the real prefix endpoint. Thus even this separate argument gives $`\mathrm{OPT}\le T/K+2K`$. If there is no suffix the prefix bound suffices.

For $`n=2`$ name the type missing from the online companion 0, name each main page bit 0 within its type, and order the two other types to minimize the normalized vector lexicographically. All names are symmetries of service and distance. There are $`3\cdot2^3`$ full placements up to shared order and precisely three legal loads. The initial work vector is zero for every online starting placement. The next vector depends on the chosen online slot only through renaming. This justifies iterating the checked transitions.

### Why the computation finds exactly this potential

Here is a stronger, optional characterization of the full-state recurrence, still for two pages per type. It explains the smaller ratios as well. For integers $`q>0`$ and $`0\le p\le Kq`$, the **least nonnegative** solution of
```math
 H(x)\ge p d-q+H(y)
```
on the reachable graph is
```math
 \max\{0,\ p-q(K+1-F+E),\ 2p-q(2K+1-F)\},
 \qquad E=\#\{s:m_s=2\}.
```
Here $`p`$ is a numerator, unrelated to the page notation above. The reachable states include an online placement, implicitly if normalized by names.

To see this, $`x`$ is closed under final paid changes, in the sense $`x(D)\le x(C)+\delta(C,D)`$. This follows from the triangle inequality (or concatenation), and holds initially too. From a zero placement one can obtain a hole of any desired type by at most one shared write and change its page to its mate by one main write. Thus each shared minimum is at most one and each main minimum at most two. In particular knowing the sets of entries at zero and one suffices. A minimum of two for a main page implies its mate has minimum at least one.

Along any continuation of length $`t`$ let $`D`$ be the sum of its normalizing increments. The least potential is the supremum of $`pD-qt`$ over these continuations including length zero. Any nonnegative solution bounds each gain by telescoping. Conversely the supremum satisfies each edge inequality by prepending the edge, and it is finite by the potential at $`K`$ already proved.

When $`D>0`$ one can stop just before the last positive increment. Every positive increment is one, since a zero placement that misses the request can flip its hole by one main write to give a serving placement. Immediately before that final increment every slot minimum is at least one. Summing $`K d+F(y)\le F(x)+1`$ to that point yields $`K(D-1)+K\le F+t-1`$. This proves $`t\ge KD+1-F`$ whenever $`D>0`$, and gives the claimed two-increment upper bound on gain for $`D\ge2`$ because $`p\le Kq`$.

It remains to compute the shortest way to get the first increment. Zero entries persist unchanged until their hole is called for. No new zero appears before an increment since different placements have positive distance. Thus every page that is a hole at zero must be called for. Write $`h`$ for the current online hole type. Its missing page must be called for first, and its main page must also be called for if its main minimum is zero. For any other type $`i`$ with shared minimum zero, we must visit it. Its first request must be its present shared page, since the only way to make it the online hole type is to evict its shared page. Its main page must also be called for if its main minimum is zero. These necessary requests total
```math
 t_1=1+\#\{s:m_s=0\}=K+1-F+E.
```
They are realizable. Visit $`h`$ first, then the other required types in any order. Within each visit serve the first request by a main replacement if the main page is required next. At the last request of a visit evict the shared page of the next type, except at the very end where we make a main replacement. Each visit after the first ends with a zero hole page, as does the first if it is the only visit. Thus the first increment occurs exactly on the last request.

At its end the new main slot label for the last type is the page just served. Its minimum after normalization is at least one, since just before that service every serving endpoint cost at least one and returning to a placement missing that page costs another write. No main page originally of minimum two has been overwritten. Indeed within visits we flip only to expose a required main page, and the final flip evicts the mate of a zero hole page, which costs at most one by closure. Each of the $`E`$ untouched labels still has minimum at least one after normalization by closure and subtraction of just one. Therefore $`F'\ge 1+E`$. The summed slot inequality gives $`F'\le F+t_1-K=1+E`$. Thus those $`1+E`$ distinct minima are exactly one and all others zero. In particular $`E'=0`$. Repeating the construction now takes $`K+1-F'=K-E`$ more steps. This realizes two increments in exactly $`2K+1-F`$ steps. Together with the empty continuation and the one-increment construction it proves the formula.
