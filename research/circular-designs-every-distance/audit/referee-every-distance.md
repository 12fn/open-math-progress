# SOUND

> *This report was written on an earlier draft. It required no corrections, and its two suggested additions (optional remarks 1 and 2) have been applied since. The programs `t_*.py` and the logs it names were working files and are not published here. `RESULT.md` is now `README.md`, and `proof.md` is now `proof-every-distance.md`. Words in square brackets replace internal names. The referee is an AI agent (Anthropic Claude).*

Hostile referee pass on `proof.md` and `seed.md`, 22 December 2026. I tried to break every step and could not. The theorem as stated (finite, non-explicit N(k) for each fixed k) follows from the written argument plus Wilson's asymptotic theorem for pairwise balanced designs (PBDs). This is one paper-level review, not a formal proof.

## Required fixes

None.

## What was checked, by the questions asked

**(a) Wilson's theorem.** K = {2^d, 2^(d+1), 3^e}, e odd.
* alpha = gcd(s-1) = 1, since (2^(d+1)-1) - 2(2^d-1) = 1.
* beta = gcd(s(s-1)) = 2. The first two sizes give 2^d exactly, and 3^e(3^e-1) = 2 mod 4 when e is odd. Oddness of e is really needed.
* Both conditions then hold for every m, so every m >= m0 is covered, even and odd alike. The cited encyclopedia page states the theorem in this form.
* Blocks have prime power size s, and the s circles c+g^i are correct in characteristic 2 as well.
* The number of circles at h+1 is odd: h = 9^D0 gives h(h+1) = 2 mod 4, so the number of odd blocks is odd. Extras therefore pair up.

**(b) Seed lemma.** It gives ONE circle at order 3^(2d) for every lag bound l and all d >= d(l). It is used at one order h only, with l = v+w+u = 134k, so that all windows of that length are simple. I re-derived:
* the exact cover;
* the overlap set E = {g^(i-j)}. A stage-2 interval meets the stage-1 interval exactly when s is in E;
* the greedy bound 1/(1+64B^2) and the number of rounds;
* the order of the digit counter;
* the count q+1 (stage 1) + q (vertical) = 2q+1 circles, reduced by 2 at each of q three-way joins, leaving 1.

No circularity: J is O(d^2) with constants depending only on l, against q = 3^d. The seed does not rely on [the earlier proof for prime-power orders]; everything it needs is in section 1 of `proof.md`.

**(c) Cut and join.**
* The cut rule is right at all lags 1..k at once. Between consecutive cuts there are at least k letters, so no pair at lag <= k crosses two cuts, including around the wrap of a circle of length exactly u = 8k.
* The coset switch: the new pair at z is the old pair at z +- Ma, for each comparison separately, and W(a) is closed under all of them.
* The four-cut 3-cycle, the 16-cut arbitrary triple, the 17-cut single cycle and identity (6) are all correct.
* Simultaneous switches: extra insertions occupy distinct ordinary states because projected heights are distinct and translates share a height only within one prototype. The two correction rows need disjointness only within a row, because they use different cut positions. The common center of the two insertions at a state is harmless because it stands for two different extra circles.
* The common-window routing is P T and the return is T S. T and S commute, being on disjoint states, so the product is T(SP)T^-1, one cycle in both cases.
* The attachment coordinates (3) are correct, including t = 0 and zero denominators. Direction 0 is never requested, which is what makes the swapped-coordinate case work.

**(d) Hall count and parity.** Load per fibre <= max(a,L)^2 by lag-one coverage inside a group. Each fibre meets D states and each state meets h+1 fibres, so (9) gives Hall's condition. The packing works: a > H*T0 beats the space lost per fibre, and in the last group capacity 2H against r <= HD suffices.

**(g) Order of constants.** k -> b -> K -> m0 -> h -> a0 -> T0 -> H -> L = 2H -> a -> lower bounds on i, j and D -> n. Nothing earlier uses anything later. The one place at risk is the number of prototypes in section 3. It is at most L h^(2u), independent of a, because displacements are reused along the whole line of states. No constant depends on n.

**(e) Computation** (all programs and logs are in this folder; k = 1 unless stated).

| Program | Result |
|---|---|
| `t_attach.py` | Full local lemma of section 4 on an explicit word: 4097 letters, 4096 states, 128 extra circles, one attached internal circle, real balanced blocks. 4225 circles become **1** circle of length 16,527,296. Every cross-group ordered pair and every pair of the [receiving] group is counted exactly once, nothing else occurs. Leaving out the correction (6) gives 9 circles, so the test can fail. This is a stand-in: characteristic 2, a = 64, b = 8, and groups shared between windows. |
| `t_local1.py` | a = 3^6, full 50-letter common window with all 25 boundaries, 34M letters: 532,899 circles become **1**, lag list preserved. Without the correction: 9. In characteristic 2, with three pairs of extras on two heights, the count is as predicted (2, because P there has a fixed point). |
| `t_seed.py` | Seed at q = 729, order 531,441, with 387,951,930 original circles. (1) is checked at each boundary on a representative whole group, and the connection map is traced in full: 1459 = 2q+1 circles before the last step, **1** after. The digit counter is replaced here by five layers of parallel 3-cycles, since the counter does not fit at this size. The counter itself was checked by hand. |
| `t_switch.py` | (1) at every lag for k = 1, 2, 3 in characteristics 2 and 3, and for k = 1 in characteristic 5. The 16-cut triple avoiding E is checked for k = 1, 2. Mutants with a shrunken support are rejected. |
| `t_cycle17.py` | The 17-cut single cycle on whole planes for (p,k) = (3,1), (5,1), (3,2). The rank claim behind (5) holds for most random slope lists, k <= 4. |
| `t_small.py` | gcds, parity, coordinates (3) for six values of b, identities, and the leaf-reuse rule of section 6 on toy trees. |

**(f) Lean.** I replayed all six files in a scratch copy. The output is identical to [the author's log]: 20 theorems, standard axioms only, no `sorry`, no `native_decide`.
* Covered: the cut rule for arbitrary lags, coset reindexing, formula (3), the 3-cycle identities, the join lemmas, the parity count, the Hall assignment, and avoidance of a small family of affine equations.
* Not covered: Wilson's theorem, the seed, the 17-cut cycle, injectivity (5), the count of prototypes and window placement in section 3, the assembly in section 5, the partition (8), the packing, and the theorem itself. `local_return` and `insertions` take the path description as a hypothesis.
* `lean/README.md` says this honestly. Nobody should describe the result as "Lean verified".

## Optional remarks

1. Section 3, "Simultaneous allocation". The phrase "each ordinary state needs at most one auxiliary window" is the crux and deserves a reason on the spot. Suggested addition after it: "This holds because two auxiliary supports can meet only at a common height, each noncentral height belongs to one point of one prototype, and translates of that point have different first coordinates."
2. Section 7, last paragraph. Suggested replacement for its first three sentences: "All parameters were chosen in the order k, b, K, m_0, h, a_0, T_0, H, L=2H, a, then the lower bounds on i, j and D, and finally n. Each depends only on earlier ones."
3. Letters are reused: b is a field size and a displacement, J is a field and an interval length, C is a center and C_0 a constant. This is only a nuisance.
4. `RESULT.md` says there is no independent referee report. It can now cite this one as a single internal AI review, not as peer review.
5. The threshold is astronomically large and is not computed. The computations above are scaled tests of the steps, not instances of the theorem at the proof's own constants.

## Not checked

* Wilson's 1975 paper itself. The publisher link gave only a redirect page, and the web search budget was used up. I relied on the encyclopedia statement and on my knowledge of the theorem.
* Novelty and prior work. No new literature search was done.
* The base folder's own theorems (three distances, 10^170; general k at p^(2d)) and the separate k = 3 folder. The new proof does not use their conclusions. It restates and proves the switch rules it borrows.
* No complete word was built for k >= 2. For k = 2, 3 only the switches, supports and routings were computed. The section 5 product join, the final assembly and Hall's step were checked by hand, with Lean covering their abstract cores.
