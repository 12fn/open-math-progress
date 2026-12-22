# What the Lean theorem asserts

The reference is [Baicheva and Topalova, Definition 1, equations (1)–(2), p. 2](https://mdpi-res.com/d_attachment/mathematics/mathematics-11-02457/article_deploy/mathematics-11-02457.pdf#page=2). The formal statement is `OOC.twelve` at the end of [Result.lean](Result.lean). It lists each of the twelve triples $`(v,k,s)`$ explicitly. A conjunct `Maximum v k s` asserts both existence of a code of size $`s`$ and a bound of $`s`$ on **every** code with those parameters.

## Objects and shifts

In [Code.lean](Code.lean), all names are in the `OOC` namespace.

| Paper | Lean | Interpretation |
|---|---|---|
| $`\mathbb Z_v`$ | `ZMod v` | Additive residues, with positive $`v`$ in every instance |
| $`C_i`$ | `Word v` | Finite set of residues, the ones of a binary word |
| $`\mathcal C`$ | `Code v` | Finite set of words. `C.card` counts words |
| $`k`$-subset | `A.card = k` | Required for each word in `Ooc` |
| Intersection at shift $`t`$ | `(hits A B t).card` | Pairs in $`A\times B`$ with first minus second equal to $`t`$ |
| (1) | `Auto A` | At most two such pairs for $`B=A`$ and every $`t\ne0`$ |
| (2) | `Cross A B` | At most one for every $`t`$, including zero |
| Both conditions | `Ooc k C` | Every word and every distinct pair of words |

`hits_overlap` proves that the count is the cardinality of $`A\cap\{b+t:b\in B\}`$. All nonzero self-shifts are tested, including periods. Quantifying over ordered distinct words gives the same condition as $`i<j`$, since negating the shift exchanges the two words. See `cross_symm` in [Lower.lean](Lower.lean). There is no quotient by multipliers, shifts, or reversal. No existence or regularity assumption is imposed on a potential larger code.

## Lower bounds

[Witnesses.lean](Witnesses.lean) contains one list of lists of naturals per length. `verify` in [Lower.lean](Lower.lean) checks lengths, absence of duplicates and residue ranges, counts all nonzero differences in the self product, and checks distinctness of differences in each cross product. `subV` uses $`(i+v-j)\bmod v`$, with $`j<v`$ proved before the subtraction is interpreted in the ring. `hit_count` bounds the formal pair counts by those on the lists. `verify_sound` proves the code property and exact cardinality after conversion to finite sets. In particular, the cross check and $`k>1`$ prevent a repeated word from disappearing in that conversion. Every concrete `verify` theorem uses `decide +kernel`.

## Upper bounds

* [Code.lean](Code.lean) selects one orientation per unordered pair by smaller directed residue, breaking ties by the smaller first endpoint. `sides_card` counts these pairs. `supp` takes their image under subtraction. `capacity` puts its representatives in $`1,\ldots,\lfloor v/2\rfloor`$. `many` counts distinct directed differences. `small_subgroup` injects them into a set of size $`\gcd(g,v)`$ when multiplication by $`g`$ kills them all.
* [Singleton.lean](Singleton.lean) proves that a support at or below the tested threshold forces exactly one exceptional edge. `Mate` requires an ordered partner other than the original edge or its reversal. `mate_iff` handles the half-turn by the multiplicity-two limit. 
* [Upper.lean](Upper.lean) labels the exceptional vertices 0 and 1 by an explicit bijection. `toGood` proves all fields of `Good` from a hypothetical word of small support, including injectivity, existence and uniqueness of mates, and the subgroup restriction. Labels are functions on naturals but only indices below $`k`$ participate. `supports_disjoint` and `upperBound` convert the one-word exclusion to the code bound.
* [Model.lean](Model.lean) models a second directed representation as `Q`. `new_mask` proves that a block chosen at an unused edge cannot reuse any occupied edge. Bits indexed by $`8a+b`$ distinguish ordered labels because $`k\le7`$. Both orientations are marked. The initial mask marks $`\{0,1\}`$.
* [Branch.lean](Branch.lean) defines `Bad k vs s` to mean that no `Good` labeling at any length in `vs` realizes all equations in state `s`. A `Ref` carries a state and a proof of this assertion. `options_ex` guarantees that the exhaustive list at a legal branch contains a true alternative. `links_sound` checks a previous refutation for each option. Permutations come with checked inverse lists and preserve the exceptional labels as a set. `key_real` justifies rearranging the two sides of a sum equality. Lean only needs inclusion of the linked equations in the new case. The Python checker tests equality.
* [Linear.lean](Linear.lean) verifies coefficient identities over integers for each coordinate, then evaluates them in `ZMod v`. `clash` uses Bézout to contradict injectivity. `small` invokes the proved subgroup restriction.
* [Dag6.lean](Dag6.lean) and [Dag7.lean](Dag7.lean) build proof-carrying references in order. Each node has a `decide +kernel` check. `upper6` and `upper7` use the final empty state, so the conclusions have no equation hypotheses. The small arithmetic instantiations in [Result.lean](Result.lean) use ordinary `decide`.

## Reproduction and trust

From the project root run `FC="$HOME/lean/formal-conjectures" bash lean/check.sh`. The script checks the pinned toolchain, re-transcribes all certificates in a temporary directory, compares the generated Lean source, and recompiles all local modules in dependency order. It checks the axiom report for the whole conjunction and runs four negative tests. The script uses Mathlib from the existing dependency build without editing it. The kernel, Lean's standard foundational axioms and the correspondence above are the basis for the formal result. Neither the Python generators nor the C++ enumeration are invoked to establish any Lean proposition.
