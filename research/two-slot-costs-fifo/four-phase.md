# The optimal ratio from 3 to 18/5

> **Status** — written by an AI referee and checked by two more AI sessions. No human review. The proof uses exact finite checks in Python. Lean does not cover this result. The second reading adds a proof of sharpness for the rule at every larger weight.

**Theorem.** In the [two-slot model](proof.md#model-and-qualifications) on any set of at least three pages, the optimal deterministic competitive ratio for $`3\le w\le18/5`$ is

```math
H(w)=\frac{3+w}{2}.
```

The rule below has ratio exactly $`H(w)`$ for every $`w\ge3`$. Among all deterministic rules the matching lower bound here goes only to $`18/5`$. For $`w>3`$ this rule improves on FIFO by $`(w-3)/4`$ and on the five-miss rule by $`(w-3)/6`$, by subtraction of the [exact ratios](proof.md#conclusion).

## Remember the last eviction

Keep a phase $`s`$ starting at 0. Remember the last page evicted, $`m`$, initially a symbol outside the page set. A hit changes nothing. On each miss consult the table, load the incoming page into the indicated slot, and set $`m`$ to the page just evicted. Call this rule R4.

| Old phase | Miss on the remembered page | Any other miss |
|---|---|---|
| 0 | Expensive, then phase 1 | Cheap, then phase 2 |
| 1 | Cheap, then phase 2 | Cheap, then phase 2 |
| 2 | Cheap, then phase 3 | Cheap, then phase 3 |
| 3 | Cheap, then phase 0 | Cheap, then phase 0 |

Thus the only reason to use the expensive slot is to see the last eviction return in phase 0. The two pages in the cache and $`m`$ stay distinct. This holds initially and each miss evicts one page while retaining the other and bringing in a third.

## Upper bound for all weights from 3 on

Write $`e=w-3\ge0`$, so $`H=3+e/2`$. Compare with an arbitrary offline run. For each offline slot record a label 0, 1, 2 or 3 according as its page is the online cheap page, the online expensive page, the remembered page or something else. The two labels must differ unless both are 3. In that case the two pages are still distinct. There are $`4\cdot3+1=13`$ ordered pairs per phase.

In the [upper table](audit-opus/ext_upper.json) a record $`[s,x,y,A,B]`$ assigns potential $`\Phi=A+Be`$ to phase $`s`$ and offline labels $`(x,y)`$, cheap first. All 52 records have $`0\le A\le10`$ and $`0\le B\le2`$. For online charge $`a`$ and offline charge $`b`$ we check

```math
a+\Phi_{\rm new}\le Hb+\Phi_{\rm old}.
```

It suffices to check constant and linear coefficients separately after discarding a nonnegative term on the right. Indeed the only quadratic case is an expensive offline move, with

```math
Hw=(3+e/2)(3+e)=9+\tfrac92 e+\tfrac12 e^2.
```

[The independent checker](checks/four_phase.py) names the online triple 0, 1, 2. For each offline slot in turn, then the incoming page, it tries every name already used and one fresh name. It forbids a repeated name in the offline pair. This lists every possible equality pattern, since new names can be numbered in order of appearance. The initial dummy merely makes some patterns unreachable. On an offline miss both choices are tested. On a hit only one service is legal.

| Outside pages in offline pair | Ordered label pairs | Choices of request and service per pair |
|---|---|---|
| 0 | 6 | 2 hits and 2 misses with two choices each |
| 1 | 6 | 2 hits and 3 misses with two choices each |
| 2 | 1 | 2 hits and 4 misses with two choices each |

This gives $`4(6\cdot6+6\cdot8+10)=376`$ comparisons. Recompute the labels after service. Renaming at the next step preserves the potential since only equalities and phase matter. Summing against an optimal offline run gives

```math
\mathrm{R4}(X)\le H(w)\,\mathrm{OPT}(X)+10+2(w-3).
```

## Why this ratio is sharp for R4

Start with pages A and B in cheap and expensive order. The prefix `CAC` gives three cheap misses and leaves R4 with C and B, remembering A in phase 0. Now repeat the block

```text
A B C B    C A B A    B C A C
```

Each page is the last eviction. At the ends of the four-request groups, the triples (cheap, expensive, remembered) are (B, A, C), (A, C, B), (C, B, A), each in phase 0. The entire state returns. The block costs $`3w+9`$.

Offline can start with C and A, hit throughout the prefix and keep A in the expensive slot. The cheap slot changes at positions 2, 3, 4, 5, 7 and 10 of the block. It ends back at C. Thus the cost is six per block, with at most $`1+w`$ extra from any [prescribed start](proof.md#deferred-service). Over arbitrarily many repetitions, any admissible factor is at least $`(3w+9)/6=H(w)`$. The three groups cost 3, 2 and 1 offline. The average is two per group.

## Lower bound for every deterministic rule

Take $`3\le w\le18/5`$. Use three pages, always calling for the one absent online. These labels are different from the upper-bound labels. Here 2 means absent, and the online algorithm has no prescribed memory or phase.

The [lower table](audit-opus/ext_lower_18_5.json) follows the [lower certificate construction](proof.md#lower-certificates). Each of the 190 rows has a nonempty list of entries and two successor indices, cheap then expensive. Start at row 0. An entry $`[x,y,u,v]`$ gives the offline pair and the two actual values of its potential at 3 and $`18/5`$, without the factor of 12 used in the FIFO proof. Interpolate linearly. The potentials are nonnegative and the initial ones are at most $`577/50`$.

For **both** choices of online slot in every row, and **each** entry of the indicated successor, find one legal offline predecessor satisfying

```math
H(w)b-a\le\Phi_{\rm old}(w)-\Phi_{\rm new}(w)
```

at **both** endpoints. This suffices throughout. The right side is affine, and the left side is affine for a hit or cheap move and convex with quadratic coefficient $`1/2`$ for an expensive move. It lies below its endpoint chord.

The checker works backwards. If online used slot $`i`$, the successor offline pair must contain label $`i`$, the incoming page. Recover the undisturbed offline page's old label by interchanging $`i`$ and 2. At the other position a hit requires old label 2. A miss requires the unique page different from both the incoming and undisturbed pages. These are the only possibilities. The checker uses units of $`1/50`$. In each of the 1,188 comparisons it finds a predecessor that works at both endpoints.

For example, take the cheap edge from row 0 to row 1 and the successor pair $`(0,1)`$. A hit from $`(2,1)`$ works. The old potential values are $`(6,527/50)`$ and the new ones $`(7,577/50)`$. The drop is $`-1`$ in both columns, exactly $`Hb-a`$.

Follow the actual online choices for $`n`$ steps, then trace any final entry backwards to obtain one offline run. With online cost $`A\ge n`$, summation and the start adjustment give

```math
H\,\mathrm{OPT}\le A+577/50+H(1+w).
```

An admissible $`z<H`$ with constant $`K`$ would force $`(H-z)n\le z(577/50+H(1+w))+HK`$ for every $`n`$. This is impossible. Together with the upper bound this proves the theorem, including both endpoints.
