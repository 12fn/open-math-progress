# Adversarial audit: "the root of T_h is solvable for every h >= 3" (cupstack/proof.md)

Auditor: Opus, 2026-12-18 (about 13:30 to 14:10 UTC). Scope: proof.md (Theorem A, Theorem B), checker.py and the data
(certs/, certs_state/, mixc/, certs_allv/, asym.json). None of the prover's files were edited. Everything new is in
`audit-opus/`.

## Verdict: SOUND (with minor, non-mathematical fixes)

I tried to break it and couldn't. Every lemma reads as valid as written. Every finite hypothesis holds when re-derived
from proof.md by code I wrote myself. The constructions replay legally on real trees, up to T_25, with nested mixing.
I ran the Step Theorem recipe independently for every h from 2008 to 20000 and it never failed. The issues I found are
presentation and hardening issues; none affects correctness. The usual caveat applies: this is one auditor's reading
of a one-day, computer-assisted, unrefereed proof. The pen-and-paper part (Theorem 7.2 plus Lemma 6.1) is short enough
that a human referee should still read it.

## 1. Rules check (done first): no mismatch

| Source | Rule as stated |
|---|---|
| MathOverflow 370694 (question by Vepir = Veselovac, 2020-09-02; fetched through the StackExchange API) | "All of the f frogs on some vertex can jump to some other vertex iff both vertices have at least one frog on them and both vertices are exactly f edges apart." |
| Veselovac thesis (Osijek 2022), Def. 1.2 | h(v)=0, h(w)=f(v)+f(w), f(v),f(w) != 0, and a path of exactly f(v) edges from v to w (on trees, this is the distance) |
| Fay-Hurlbert-Tennant, arXiv:2310.06192v2 | move u->v allowed "if both vertices have at least one cup" and dist(u,v)=C(u); "consists of moving all the cups from u onto v" |
| proof.md Sec. 0 | (R1) target non-empty, (R2) dist = stack size, the whole stack moves |

All of these agree: the distance equals the stack size, the target must be non-empty, and the whole stack moves.
Thesis Conj. 5.1 reads verbatim "Every vertex of every T_h, h >= 4 is solvable". The T_1, T_2 and T_3 facts in the
thesis match proof.md and my own brute force. FHT Conj. 30 is printed as "stackable for all h >= 1". proof.md is right
that this is false for h = 2 and h = 3 as printed.

## 2. Issues, by severity (none fatal)

1. **(Low, hardening) checker.py does not check two facts that the proof relies on.** It never asserts that `u`, `w`
   and `theta16` in asym.json are integers. Step 2 needs that integrality for every t_c to be an even integer. It also
   never asserts that asym.json matches the table in proof.md Sec. 7. Both hold for the shipped data: my
   `audit.py asym` asserts both. `check_asym` also accepts `par=1`, which the proof never covers. All four cases have
   par=0, so this is harmless, but the checker should assert `par == 0`.
2. **(Low, citation)** proof.md Sec. 0 says "MSc thesis (Zagreb 2022)". The thesis is from **J.J. Strossmayer
   University of Osijek** (title page: "Frog jumping problem on simple graphs", Final thesis, Osijek, 2022). FHT also
   say Veselovac verified the root only for h <= 5, while the thesis itself says h <= 20 by hand. proof.md follows the
   thesis, which is the right source, but a referee may notice the discrepancy.
3. **(Info) The thin margins are artifacts of crude bounds, not near-failures.** (N5) min 0.000547, (N6) 1.61e-4 and
   the worst base deviation 1.89e-4 are all exact rational inequalities, and I reproduced each one exactly. The
   bounds are loose by design. Under adversarial inputs at the eps corners, with v0 = 1002, every corner combination
   and 20k random interior points per residue (`adversary.py`), the true minimum of xhat_e was about 0.00496 to 0.00503
   against the proven lower bounds of 0.00055 to 0.0031. |alpha|,|beta| never exceeded 0.0014 (astar is about 0.0055
   to 0.0063), and |delta_j| never exceeded 1.9e-6. So the bounds are valid and far from tight.
4. **(Info) Lemma M is the most delicate step for large h, but it is a clean black-box argument.** My explicit
   replays (Sec. 3) cover pairs at several levels, loop pairs, duplicate class shifts, and one level of nesting (a mix
   state used as a component). Nothing in the proof depends on h beyond the counting in condition 4 and the level
   bounds in condition 3.

## 3. Line-by-line reading

| Piece | Status | Notes |
|---|---|---|
| Lemma 2.1 (distance) | valid | LCA is s; distance = (L-i)+(L-j). |
| Lemma 2.2 (locality) | valid | Moves change only their two endpoints. |
| Lemma 2.3 (target never moves) | valid | An emptied vertex can never refill (R1), so r is never a source; the extra cups on r do not change any other stack. |
| Def 3.1 / Lemma 3.2 (shaving) | valid | Movers are reserved only as movers, so each has size a = 2L-i-j when it jumps. Its receiver is below the other child (Lemma 2.1) and non-empty, and is never moved. Condition (3) makes the reservations disjoint. For (b): every final object has a + j = h, and its depth is h - j = a, so it is exactly at distance a from the root. The root has height h > K, is never touched and holds its cup. I confirmed this by replaying full root solutions on T_8..T_21, every cup ending on the root. |
| Thm 3.3 / Lemma 4.2 (reduction) | valid | The vertices of height > K form a geodesically closed copy of T_(h-K-1) with the same root. Lemma 2.3 handles the extra cups at the root. The chain never lands on T_2 (checked independently). |
| Def 4.3 / Lemma M (mixing) | valid | Pair levels lam >= L0+1, so each child of s at height lam is a union of whole sets S(q), with equal counts of movers and receivers per pair. The mover is untouched since its state was built (one role per object), so its size is v0+s_c-i = 2lam-i-j. The receiver is non-empty. The merged weight is 2v0+s_c+s_c'-i = h. Loop pairs work because movers below one child go to receivers below the other, in both directions. |
| Lemma 6.1 (rounding, +-2) | valid | Bipartite double cover: a loop becomes two parallel edges (a,1)-(a,2), so its degree contribution 2z_e is correct. The incidence matrix is TU, so an integral y* exists. z* lies in {0,1/2,1}, A z* = b, and x = 2(q+z*) is an integer >= 0 with Ax = Y and |x - x0| = 2|z*-z| <= 2. My implementation (max-flow on the double cover) found such an x at every h from 2008 to 20000 and asserted Ax = Y and |x - x0| <= 2 each time. |
| Thm 7.2 Step 1, (7.1) | valid | Need c <= 5 (m <= 6) and |jbar - 3/2| <= 6 eps. The proof's v0+c-jbar >= V-2 is conservative. |
| Step 2 | valid | Linearity of delta in theta; the Neumann bound on Mg^-1; rounding to the 2^(1-N) grid gives an error <= 2^-N. t_c is an even integer because 16 theta0 is an integer, N >= 5, and u, w are integers (see issue 1). Sum t_c = 2^N because sum u = sum w = 0. |
| Step 3 / (N5) | valid | xhat_e = sum_c theta_c rho_(e,c).g^c. The case split on the sign of lo is correct. |
| Step 4 | valid | Y = t_c Nc^c is even, and x0 = G xhat satisfies A x0 = Y. |
| Step 5 (Def 4.3 conditions) | valid | Levels: L0 <= (v0+5)/4+4+N <= v0/2-1 iff v0 >= 25+4N. top <= h/4+4 iff 2(m+2)-d <= 16. |
| Step 6 (goodness) | valid | |F| = |Y|/2; |F_j - G(Bxhat)_j| <= 2|E|; the worst case is j=1 with 2kM; |Yhat| >= 1-4 eta; G >= 2^N(1-3/V). |
| Cor 7.3, Thm A | valid | The base range [1000, 2007] = [V, 2V+7] matches h >= 2V+8. A level of h/4+4 is <= h. |

## 4. checker.py review

It verifies what proof.md says. It uses exact integers and `Fraction` throughout, with no floats in any decision.
There is no circularity: `load_states` processes mix certificates in increasing h and asserts that every component
weight is < h. The final "for every h" line is printed only after the base range, the chain to 2020 and (N1)-(N7) all
pass, and proof.md is explicit that the extrapolation rests on Theorem 7.2. Distances use heap bit-shifting; I checked
that this equals BFS on explicit edge lists for T_0..T_7. The hardening gaps are listed in issue 1. There is a little
dead code in `block_population`.

## 5. Independent replay results (audit-opus/audit.py, step.py, adversary.py; no code from checker.py)

- **Distance self-test:** BFS on explicit trees equals the prefix/heap distance for every pair in T_0..T_7.
- **[C1] brute force:** T_0 {0}, T_1 {0,1}, T_2 {1}, T_3 {0,2,3} (3,186,714 positions). This matches the thesis and
  checker.py.
- **[C2] direct root solutions for h = 1, 3, 4, 5, 6, 7:** all replay; every cup ends on the root (2, 14, 30, 62,
  126, 254 moves).
- **End-to-end root solutions T_8..T_21** (shave certificates, composed through Thm 3.3 and Lemma 2.3, then the direct
  base case): every one replays on the full tree from one cup per vertex and ends with all cups on the root
  (T_21: 4,194,302 moves).
- **[C3]-[C6] re-verified with my own Def 3.1 / Def 4.3 validators:** 123 shave certificates, 86 base states and 2009
  mix certificates. The chain is complete on [0, 2020] except h = 2 (1891 via states, 65 via K=2 shaves, 57 via K=3
  shaves). Good states exist for every v in [1000, 2007]; the worst best deviation is 1.8873e-4 <= 2e-4. A mutation
  test of my validator rejected 7 of 7 corrupted mix certificates and 18 of 18 retargeted direct moves.
- **[C7] (N1)-(N7)** re-derived from proof.md's text: everything holds, and asym.json matches the proof's table.
  (N5) minima: 0.003122, 0.000547, 0.001302, 0.002353. (N6): 1.614e-4, 9.71e-5, 9.71e-5, 1.585e-4. Edge counts
  |E| = 40, 24, 24, 40.
- **Lemma M by explicit replay** (my own expander following the proofs of Lemmas 3.2 and M; every move checked against
  R1 and R2; final bottom population checked object by object): **32 mix certificates**. That is every mix
  certificate with top <= 24 (30 of them, on T_12..T_24: h41, 43, 49, 51, 61 x2, 69 x2, and all 22 certificates for
  h = 76..87, up to 31.1M moves each), plus **h90_0 and h91_1 on T_25**, which **nest a mix-built state as a
  component** (62.2M moves each). All populations are exactly as claimed. The move counts for h41, 49, 61_1 and
  69_0 equal the prover's (7488, 30080, 241664, 968448).
- **Theorem B:** every depth of T_4, T_5 and T_6 replays (T_3: depths 0, 2, 3; T_7: depths 0, 1, 3, as stated).
- **Step Theorem executed (`step.py`):** for every h from 2008 to 20000, my exact implementation of Steps 1-6 ran with
  my own rounding and fed its output back. Each output was re-validated against Def 4.3 and was good. The minimum of
  x0/G was 0.00509 and the maximum output deviation 3.8e-6 (the claim is < 1e-5). This is a sanity test; the proof
  does not rely on it.

## 6. Novelty check (2026-12-18)

- **MathOverflow 370694:** 0 answers. The only recent activity is two comments on 2026-10-04 about the "[1]"
  notation. **Math.SE 3800570:** 0 answers; there was a typo-fix edit and comments on 2026-08-16. Related: MO 432689
  (NP-hardness question, 0 answers) and Math.SE 2902660 (2018).
- **FHT** (arXiv:2310.06192v2, Discrete Math. 347 (2024) 114097) still lists it as Conj. 30, open. **Gregor, Merino,
  Mütze, Verciani** (arXiv:2401.06189, v3 of 2024-11-25) has no result on binary trees.
- Web and arXiv searches for 2024-2026 work on cup stacking or frog jumping on trees found no proof of the root case
  or of the conjecture. The "stacking number" papers (Csernák–Soukup arXiv:2604.22341; Fairfax-Ball
  arXiv:2609.31811) are about graph *pebbling*, a different game.
- **Result:** as far as I can tell, Theorem A is new. Theorem B (all vertices for h = 4, 5, 6) also looks new: FHT
  report verification only for h <= 3. This was not a systematic search: MathSciNet and zbMATH were not checked, and
  github.com was not fetched, as instructed.

## Files

- `audit.py`: replay engine, brute force, Def 3.1/4.3 validators, chain, goodness, (N1)-(N7), explicit expansion of
  Lemma 3.2 and Lemma M, end-to-end root solutions. Commands: `selftest | direct | allv | brute | certs | asym |
  expandmix F... | root H`.
- `step.py`: independent run of the Step Theorem recipe (`python3 step.py 20000`, a few minutes).
- `adversary.py`: worst-case stress test of Steps 1-3 and 6.
- Logs: `brute.log`, `exp_*.log`, `expn_*.log` (nested T_25), `step_20000.log`.
