# Referee audit (Opus): NNI diameter/radius on 13 labelled leaves

**Verdict: SOUND WITH GAPS.** The pair theorem d(S,T) = 24 is now independently confirmed:
my own code with a different algorithm and data structures got the lower bound, and my own
path checker got the upper bound. The global claims (diameter 24, radius 23, two diametral orbits)
look correct, and I found no error in their logic or checker. But their 66-row global sweep
(62.4e9 slots) still rests on their checker. I reviewed it and re-ran parts, but didn't recompute it.

## What I did independently (all code in this folder)

| Check | Method (mine) | Result |
|---|---|---|
| 24-move path `cert/diameter.path` | `pathcheck.py`: builds an unrooted adjacency, generates all 20 NNI neighbours explicitly by swapping subtrees across each internal edge, and compares split sets | All 24 steps are valid NNIs. Endpoints equal RESULT.md's S and T. S and T share 0 nontrivial splits |
| `cert/second.path` (U,V) | same | 24 valid NNIs |
| **Lower bound d(S,T) >= 24** | `nni.cpp pair`: meet-in-the-middle with a hash set of exact 64-bit canonical keys (no hashing of identity, no ranking scheme of theirs), colouring 1=2 and 7=8 (a graph homomorphism, so coloured distance <= labelled distance for **any** colouring) | S-ball radius 12 has 145,783,243 states. T-ball radius 11 has 133,797,746 states, and **no intersection**. So d >= 24. Log: `pair_S2cherry.log` |
| Their forward BFS census | same run | My layers 0..12 from S match `cert/66.txt` exactly (1, 18, 177, ..., 86,375,362) |
| Method validation, small n | `nni.cpp ecc n`: full labelled BFS from every unrooted shape (shapes found by rerooting) | Diameters n=5..11: 3, 5, 7, 10, 12, 15, 18. These match the known NNI diameter values (Fack et al. Table 2 / Li-Tromp-Zhang). State counts equal (2n-5)!!. Logs: `small10.log`, `small11.log` |
| Source-shape coverage | `shapes.py`: my own leaf-insertion generator of unrooted 13-leaf shapes | 66 shapes, exactly the 66 sources. `cert/i.txt` sources match `sources.txt`. Row maxima: min 23, max 24, rows at 24 = {64, 65, 66} |
| Orbit size of (S,T) | `stab.py`: Aut(S) (caterpillar, order 8) intersected with Aut(T) | a = 2, b = 0 (different shapes), so the orbit is 13!/2 = 3,113,510,400. This matches |
| Their checker, re-run | compiled `../verify.cpp` myself | Row 1 standalone: ACCEPT max 23. `reverse.txt --pair` (checker-only, 1.98e9 slots): ACCEPT max 24, unique state at 24. Census-corruption mutation on row 1: REJECT |

## Review of the argument

- **Convention.** Fack et al.'s rotation graph G_n on rooted binary coupling trees with n+1 leaves equals
  unrooted NNI on n+2 leaves, with leaf 0 attached above the root. Each rotation is an NNI across an edge between
  two internal nodes, and the root edges use leaf 0 as the fourth branch. G_11 is the 13-leaf case. Correct.
- **Cherry-colour quotient.** Exactness holds: lifting a shortest coloured walk *backwards* from the labelled
  target ends at a labelling of col(S), and every such labelling is S up to swapping within cherries, which is the same unordered
  tree. So the coloured eccentricity of the source equals the labelled eccentricity. The lower-bound direction is just the
  homomorphism, and that's what I used. Sound.
- **Certificate conditions.** Unique 0 at the source, |d(u)-d(v)| <= 1 on every edge, and a descending neighbour for
  every positive label together force labels to be exact distances. This is a correct BFS-certificate
  criterion, *provided every edge is enumerated*.
- **Edge enumeration in verify.cpp** (I read it line by line). Each NNI edge is a pair of resolutions of a
  ternary node with child bags X<=Y<=Z, enumerated via the split X+(Y+Z) and then Y+Z. X < Y+Z holds because a sorted-descending
  superbag key is lexicographically larger. Every position is reached by `below` with the sibling fixed,
  and equal-bag splits are handled by a tabulated symmetric map. The affine forms compose correctly: offset
  `outer.start+outer.q*inner.start`, with uint32 wraparound harmless since true ranks are < 2^32. The ranking is a
  bijection, with Cartesian intervals for unequal bags and triangular intervals for equal ones. No gap found.
  The forward census matching my independent BFS for 12 layers is good empirical evidence that the ranking and edges are right.
- **Radius logic.** Eccentricity is relabelling-invariant, so the minimum over 66 shape representatives is the radius,
  and the maximum is the diameter. Correct, given the 66 exact eccentricities.
- **Classification into two orbits.** Each of rows 64, 65 and 66 has one coloured state at 24, and the fibre
  of a coloured state is cherry swaps, which fix the source. So every diametral pair is equivalent to (S,T) or (U,V).
  The argument is sound. I checked only (S,T)'s stabilizer myself.

## Issues

| # | Location | Severity | Issue |
|---|---|---|---|
| 1 | RESULT.md "diameter 24 and radius 23", proof.md "Diameter, radius" | **Gap (moderate)** | The global upper bound ecc <= 24 for all 66 shapes, and ecc = 23 for 63 of them, rests only on their search+checker pipeline (62.4e9 slots). I didn't recompute it independently. I reviewed the checker and re-ran it on row 1 and the reverse pair. A full independent sweep would take hours of 4-core time. Not an error, just unreplicated by a second implementation. |
| 2 | proof.md "Counting labelled pairs", row (U,V) a=1, b=1 | Minor gap | I didn't independently verify the (U,V) stabilizer or the uniqueness claims in rows 64 and 65 beyond the census files. |
| 3 | RESULT.md / PRIOR.md, literature values | Minor | I couldn't fetch Fack et al. Table 2 (no network). My small-n diameters agree with the standard known values, but I didn't check them against the PDF. Novelty ("no earlier solution") is unverified. TreeDist limiting exact values to < 13 leaves is consistent with it being open. |
| 4 | `scope` | Cosmetic | Hardcodes CPUs 5-8 as "fast" cores. Reproduction depends on `-march=native` and GCC atomics. Not a soundness issue. |
| 5 | RESULT.md, Lean section | Cosmetic | The Lean part only covers the paths and the conditional certificate logic, as they themselves state. It adds little to the lower bound. The claims are honestly scoped. |

No fake passes, curated tests or overclaims found. The writeup is unusually careful about what is and isn't kernel-checked.
