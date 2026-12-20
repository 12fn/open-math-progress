# Adversarial audit: unbounded maximum degree for W(L²(T)) = W(T)

Auditor: Opus (audit-opus/), 2026-12-19. Scope: RESULT.md, proof.md (§§1–3), certificates, generator, checkers. Lean was read but **not rebuilt** by me.

## Verdict: SOUND

Theorem 1 holds. For every D ≥ 10 the §2 pattern gives admissible quipu-like trees of maximum degree exactly D with all cords arbitrarily long. I couldn't break it. My independent code built the trees for D = 10, 11, 12, 15 and 20 with several cord-length floors, and the equality held every time on the literal L(L(T)). Every algebraic step of §§1–2 re-derives. My spot checks of Theorem 2 (§3) also came out correct. The issues below are presentational or minor. None of them is a mathematical gap.

## 1. Definitions against the source

I checked against the paper text at `../../../scouts/H-chem-graphs/papers/quad.txt`, which is the MATCH 76 PDF already extracted on this machine.

- **Main string.** §2 of the paper defines it for quartic quipus as a path u0 u1 … u_{n+1}. Cords are paths attached at the internal vertices u1…un. The end vertices u0 and u_{n+1} are leaves, so the end edges are single edges. proof.md uses exactly this: sites 0…t+2, cords at internal sites only, and end edges of length 1.
- **Quipu-like and several cords per site.** §3 (p. 741) says the trees are "constructed similarly to quipus, by attaching cords to internal vertices of the main string. The difference is that the vertices on the main string may now have different numbers of cords attached to them." So several cords at one site are allowed. Table 5's T7 has five cords at one vertex. The construction also puts at least one cord on every internal site, so it satisfies even a strict reading of the definition.
- **Admissible.** The paper defines S as the set of tree solutions of W(L²(T)) = W(T), with W summed over unordered pairs. "Admissible quipu-like tree" in §4 means a quipu-like tree in S. proof.md matches this.
- **The quotation** is a verbatim substring. The full sentence is "Experience from this study suggests that **it is very likely that** there exist admissible quipu-like trees with arbitrarily large vertex degrees, which we leave as a topic for further research." Both files call it a "research direction", which is fair. See issue I1.

## 2. Independent computation (my code, no imports from the sweep)

Files in this folder:
- `bfs2.cpp` builds T, L(T) and L(L(T)) literally as adjacency lists, with edge ids and all pairs of incident edges. It runs BFS from every vertex with OpenMP and checks connectivity. It sums ordered distances and halves them, using 128-bit integers. It also reports the maximum degree and how many vertices attain it.
- `peel.cpp` is a second exact method that runs on the same literal graphs. It is generic for any connected graph. It peels degree-1 vertices and carries (count, distance-sum) onto the attachment vertex, which is exact by the cut-vertex property. It then runs BFS from every vertex of the remaining 2-core. It knows nothing about quipus or (1)–(4). I used it where all-pairs BFS was too slow, which was D = 15 with 0.6–1.6M vertices and D = 20 with 5–9M vertices.
- `build.py` builds the §2 pattern from proof.md as written: k = D−2 cords at site 3, one cord at every other internal site, and cords 0 and 1 at sites 1 and 2. The lengths are H ± x, four pairs H ± p_i at site 3, and H elsewhere, with H a multiple of 2R. It uses eq. (3) only to pick x and K. The equality itself is then tested on the literal graph. For x I used the least residue of m(c−a²) mod R rather than the proof's literal x = m(c−a²). The literal value gives x = 661,113 already at D = 10, so those trees can't be BFS-tested (see I3). The proof's argument is unchanged by this choice.
- `run_bfs.sh`, `run_peel.sh`, `bfs_log.txt` and `peel_log.txt` hold the runs. `formula_test.py` and `seeds_test.py` hold the identity and seed checks. `mutate_ctl.py` holds the negative controls. `cert2edges.py` converts the sweep's certificates to edge lists with my own parser.

Results. Every row reports EQUAL, maxdeg = D and exactly one vertex of degree D:

| D | min cord floor M | tree order N | method | W(T) = W(L²T) |
|---|---:|---:|---|---:|
| 10 | 0 | 23,166 | BFS + peel | 211,367,362,233 |
| 10 | 1000 | 46,308 | BFS | 1,694,537,739,145 |
| 10 | 3000 | 165,324 | BFS | 77,310,056,651,113 |
| 11 | 0 | 54,051 | BFS | 2,110,572,700,852 |
| 11 | 2500 | 162,091 | BFS | 57,145,955,313,372 |
| 12 | 0 | 108,875 | BFS + peel | 13,901,438,283,106 |
| 15 | 0 | 620,219 | peel (BFS: see note below) | 1,501,805,065,964,216 |
| 15 | 12000 | 1,562,847 | peel | 24,075,182,365,835,620 |
| 20 | 0 | 5,106,163 | peel | 431,019,256,950,859,866 |
| 20 | 40000 | 9,361,183 | peel | 2,657,951,787,368,906,766 |

- **Cross-check.** peel and all-pairs BFS agree exactly on D = 10 and D = 12.
- **Negative controls** (`mutate_ctl.py`, on the D = 10 tree). I moved one unit from the site-1 cord to an ordinary-site cord, moved one unit between the hub and the site-1 cord, and lengthened one cord by one. All three gave DIFF.
- **Sweep certificates.** All 7 sweep certificates (degree10/11/12 and seed1–4) re-verify EQUAL with my parser and peel. The headers match.
- **Identities (1), (2), (3)** hold with no failures on 400 random trees (N ≤ 16, biased toward high degree). They also hold on 300 random path-base trees with several cords per site, including cords at the base-path ends. Both W(T) and W(L²T) came from literal L(L(T)) and BFS in pure Python.
- **Literal BFS at D = 15.** The literal all-pairs BFS on the 620k-vertex D = 15 tree was still running at write-up time. See the note at the end of this file.

## 3. Line-by-line check of the proof

**§1, eq. (2).**
- *Same-center term.* With A fixed, the sum of |A∖B| over the pairs B at v is 2(d−2)·1 + C(d−2,2)·2 = (d−1)(d−2) = 2r_v. This is correct.
- *Omission count.* The pairs at v that omit a given edge number C(d−1,2) = r_v. The ordered extra is Σ_v r_v(Q−q_v) at each end. The total is B(q,q) + 2Σr_v(Q−q_v) + 2Σq_v r_v = B(q,q) + 2RQ. This is correct.
- *The distance lemma* is argued in dense prose (see I2). It is formalised in Lean (`Tree.quadratic`) and confirmed numerically by my random-tree test.

**§1, (2) ⇒ (1).** I redid the algebra. B(q,f) = B(r+1,f) − (N−1)Σf, applied twice, gives B(q,q) = B(r,r) + 2Σrτ + 2W − (N−1)(2R+2N−2). Adding 2RQ with Q = R+N−2 gives 2W(L²) − 2W = B(r,r) + 2Σrτ + 2R(R−1) − 2(N−1)². This is (1).

**Eq. (3).** A path of length l at v_j contributes l·d(u,v_j) + C(l+1,2) to τ_u. Weighting by r_u and summing gives l·w_j + R·C(l+1,2). The pair term is unchanged because r vanishes off P. N−1 = a + Σl. This is correct.

**§2.**
- The weights check out. Ends have r = 0 and ordinary sites r = 1. Site 3 has degree k+2 and r = C(k+1,2). R = t + C(k+1,2) = k² − k + 1 = 2m − 1.
- w_0 − w_1 = (R−1) − 1 = R − 2. All cords at site 3 have the same w.
- The H² coefficient of 2F_0 is Rm − 2m² = −m. The H coefficient is b = 2Σw + Rm − 4am. The H·x cross terms cancel.
- The x-change is (R−2)x + Rx². Each pair H ± p at equal w adds exactly Rp² with the total length fixed. So F = F_0 + RΣp_i².
- With x = m(c−a²) and 2m ≡ 1 (mod R), the bracket is R[(m−1)(c−a²) + x²], which matches proof.md's form. With H = 2Rh, R | F_0, so K is an integer.
- K/H² → m/(2R) = m/(4m−2), which lies in (0,1). Lagrange then gives |p_i| ≤ √K < H − M.
- k ≥ 8 is needed for the four disjoint pairs, which gives D ≥ 10. t ≥ 2 keeps site 3 internal.
- Degrees: sites 1 and t+1 have end edge + neighbour + cord = 3, ordinary sites have 3, and site 3 has D. So exactly one vertex has degree D.

All of §2 is correct.

**§3 (beyond the asked question, but claimed in RESULT.md).** I checked:
- *Necessity.* The descendant-leaf assignment works and Cauchy–Schwarz gives the bound. With R ≥ 2ℓ, the sum Σr_uτ_u alone already exceeds (N−1)².
- *R = 1 and R = 2.* I re-derived F = Σl² − s² + s + 2 + a(2−s) for R = 2. The bound s² − Σl² ≥ 3s holds.
- *Five-square lemma.* The parity and sign argument works, and the squared sum after the Hadamard step is (1 + 8K − 5)/4 = 2K − 1.
- *Sufficiency for ℓ ≥ 6.* J = R² gives J | a and J | w_j. R | c because R(R²−1) is even. The translation l = h − w/R leaves linear coefficient R/2 on every h. f(1) > 0 iff R < 2ℓ, and f → −∞ iff R > 2. H must be a multiple of R times the denominator of s, so sH is a multiple of R.
- *ℓ ≤ 5 enumeration.* Handshaking leaves exactly the 4-star, the 5-star, a cubic vertex joined to a quartic vertex, and three cubic vertices in a path.
- *Seeds* (`seeds_test.py`). Each seed gives F = 0 by literal BFS. I recovered (7) on {0,1,2}² by BFS and it matches the table. Z = B² − AC and p² − Zq² = 1 hold. I checked the norm identity on an 11×11 grid. I computed the order of the Pell matrix mod 2AZ (30, 768, 384, 28). The iterates at multiples of that order give integer x and y with x, y → +∞.
- *Sharp branch count.* R < 2ℓ is equivalent to Σ j(j−3)/2 ≤ 3, and the stated minimum and its attainment follow.

I found no error in §3. My check was a careful read plus these computations, not a formal proof.

## 4. Does RESULT.md claim exactly what is proved?

Yes, essentially. Theorem 1 is stated with the correct quantifiers: a fixed pattern for each D, and for each M some lengths all greater than M. It does **not** claim that all long lengths work. It also claims a Lean proof, which I did not rebuild (I4), and Theorem 2 as paper-only, which is labelled correctly. The priority caveat is appropriately hedged.

## Issues

| ID | Location | Severity | Issue |
|---|---|---|---|
| I1 | RESULT.md §"statement settled", proof.md l.9 | Minor | The quote drops "it is very likely that". The source frames this as a belief or conjecture. Calling it a "research direction" is fair, but the quote should be given in full so nobody reads it as the authors asserting existence. |
| I2 | proof.md §1, distance-in-L² paragraph | Minor (exposition) | The lower-bound argument ("any wrong crossing forces at least two extra changes of center, enough even for two omissions") is compressed to the point of being hard to referee. The claim is true, Lean formalises it (`Tree.quadratic`), and I confirmed it numerically. A referee would still want a cleaner two-case proof. |
| I3 | proof.md §2, "Choose x = m(c−a²)" | Cosmetic | Correct, but the value is enormous: 661,113 at D = 10 and about 6.9·10⁸ at D = 20. It forces H > |x|, so the "proof recipe" trees are astronomically large and unlike the certificates. Any x ≡ (c−a²)/2 (mod R) works, for example the least residue. Saying so would make the certificates literally instances of the proof. |
| I4 | RESULT.md "Trust and scope" | Info | I didn't rebuild Lean (time box). I did read the statement of `Quipu.prescribed` and it says the right thing. The usual caveat applies: faithfulness rests on the custom `Tree`/`wd` encoding and `Tree.quadratic`/`literal`, which the faithfulness guide addresses. `grep` found no sorry, admit, native_decide, axiom, extern or implemented_by in lean/*.lean. |
| I5 | RESULT.md "Certificates", generate.py | Cosmetic | The degree10–12 certificates don't follow §2's H ∈ 2Rℤ recipe (degree10 has H = 772, which isn't a multiple of 114). They use a per-H residue search. RESULT.md says they are illustrations, so this isn't a soundness problem, but the wording "fixed attachment pattern" vs "proof recipe" could be crisper. |
| I6 | RESULT.md first paragraph | Cosmetic | "works with every cord longer than any prescribed bound" reads as "every long length assignment works". The intended meaning is "with all cords longer than any prescribed bound". |

## Re-run

From this folder: `g++ -std=c++17 -O3 -fopenmp bfs2.cpp -o bfs2 && g++ -std=c++17 -O3 -fopenmp peel.cpp -o peel`, then `./run_bfs.sh`, `./run_peel.sh`, `python3 formula_test.py` and `python3 seeds_test.py`. The scripts use the 6G scope and pin to CPUs 0–3. All paths are relative to the scripts.

**D = 15 literal-BFS note.** I stopped the all-pairs BFS on the 620,219-vertex D = 15 tree after about 13 minutes to stay inside the time box. That tree, and the larger D = 15 and D = 20 trees, were verified exactly by `peel` on the same literal L(L(T)). `peel` is a general method and agrees exactly with all-pairs BFS on D = 10 and D = 12.
