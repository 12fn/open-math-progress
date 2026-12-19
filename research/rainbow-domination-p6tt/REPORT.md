# Singleton rainbow 2- and 3-domination of P(6t,t): Lange's Conjectures 25 and 26

Source: J. Lange, "Complexity, Bounds, and Exact Algorithms for Rainbow k-Domination in Regular Graphs",
arXiv:2610.06906v1 (1 Oct 2026). Conjecture 25 = `conj:petersen-two`, Conjecture 26 = `conj:petersen-three`.
A copy of the TeX source is in `paper/`.

Status in one line: **both conjectures hold for every t >= 2, by a computer-assisted proof** (exact min-plus
transfer matrix whose powers become periodic after a short transient). Nothing here is Lean-checked.

**Verification status.** Periodicity certificates were computed by two independently written programs for each k: k = 2 by `src/tms.cpp` and `audit/rtmb.c`, plus `src/implB.py` to t = 34; k = 3 by `src/tms.cpp` and `audit/rtmb.c`. Both find the first periodicity at the same m with the same constant. Direct CP-SAT solves on the graph itself match the formulas for small t (k = 2, t <= 5; k = 3, t <= 9, including the first new 6t+6 case γ̃_3(P(54,9)) = 60). An independent adversarial referee checked Lemmas 1 and 2 by hand (`audit/AUDIT.md`); its verdict is SOUND WITH GAPS, and the gaps concern trust level (computer-assisted, no Lean, no stored certificate), not the mathematics.

## 1. Definitions (from the paper, Section 2 and Section 6)

- A rainbow k-dominating function (the "singleton" model) is f : V(G) -> {∅,{1},...,{k}} such that every vertex
  with f(v) = ∅ sees all k colours in its open neighbourhood. Weight = number of coloured vertices.
  γ̃_k(G) = minimum weight.
- P(6t,t): vertices u_0..u_{6t-1}, v_0..v_{6t-1}; edges u_i u_{i+1}, u_i v_i, v_i v_{i+t} (indices mod 6t), t >= 2.
- Conjecture 25: γ̃_2(P(6t,t)) = 18 if t = 3, and 5t + 1 + ⌊t/8⌋ + ⌊(t+5)/8⌋ otherwise (t >= 2).
- Conjecture 26: γ̃_3(P(6t,t)) = 22 if t = 3; 6t if t ≡ 1,5 (mod 6); 6t+3 if t ≡ 0,2,4 (mod 6);
  6t+6 if t ≡ 3 (mod 6), t >= 9. Before this work only the t ≡ 3 (mod 6) lower bound was open: Erveš and Žerovnik
  (Symmetry 13 (2021) 1860) proved the other classes and 6t < γ̃_3 <= 6t+6 for t ≡ 3 (mod 6).

## 2. What is proved here

**Theorem A (Conjecture 25). Computer-assisted.** For every t >= 2,
γ̃_2(P(6t,t)) = 18 if t = 3 and 5t + 1 + ⌊t/8⌋ + ⌊(t+5)/8⌋ otherwise.

**Theorem B (Conjecture 26). Computer-assisted.** For every t >= 2, γ̃_3(P(6t,t)) is given by the formula of
Conjecture 26. In particular γ̃_3(P(6t,t)) = 6t+6 for every t ≡ 3 (mod 6), t >= 9 (the open lower bound), and
γ̃_3(P(18,3)) = 22.

Both follow from the human Lemmas 1 and 2 below plus the finite computations C1 to C3.

### Human part (paper argument, short)

Write u_j^r = u_{j+rt}, v_j^r = v_{j+rt} (0 <= j < t, r mod 6), as in the paper. Column j is
{u_j^r, v_j^r : r}. Inside a column the v_j^r form a 6-cycle (v_j^r ~ v_j^{r±1}) and u_j^r ~ v_j^r. Between columns
the only edges are u_j^r ~ u_{j+1}^r (0 <= j <= t-2) and the wrap edges u_{t-1}^r ~ u_0^{r+1}.

*State.* After a column is fully decided, record for each row r either the colour of u_j^r, or "uncoloured, and
the set of colours still missing from {left neighbour, v_j^r}". The missing set must have size <= 1, because only
the right neighbour is left. For k = 2 this gives 5 values per row (colour 1, colour 2, satisfied, needs 1,
needs 2), so N = 5^6 = 15625 states. For k = 3 an uncoloured vertex needs three distinct colours, so the missing
set has size exactly 1: 6 values per row, N = 6^6 = 46656 states.

*Transfer matrix.* T[s][s'] = the minimum, over colourings (σ', τ') of the outer and inner vertices of the next
column, of (number of coloured vertices in that column), subject to: every need recorded in s is met by σ'; every
uncoloured inner vertex sees all k colours among its two cycle neighbours and its outer vertex; and the state
produced by (colours of s, σ', τ') is s'. T[s][s'] = +∞ if there is no such colouring.

**Lemma 1 (model).** For t >= 2, γ̃_k(P(6t,t)) = min over states s of (T^t)[s][ρ(s)], where the power is in
the min-plus semiring and ρ(s)[r] = s[r+1].
*Proof sketch.* A closed walk s_0 -> s_1 -> ... -> s_t with s_t = ρ(s_0) is the same thing as a colouring of
columns 1..t-1 and of "column t", which is column 0 with rows renumbered r -> r+1 (this renumbering keeps the
inner 6-cycle, and makes the wrap edges u_{t-1}^r ~ u_0^{r+1} into ordinary row-preserving edges). Each transition
checks exactly the constraints of the new column's inner vertices and of the previous column's outer vertices, and
the closing condition s_t = ρ(s_0) says that the colours and the recorded needs of column 0 used at the first
step are the true ones. Each column's coloured vertices are counted once. ∎

**Lemma 2 (periodicity propagates).** If T^{K+p} = c + T^K entrywise (with no +∞ entries), then
T^{m+p} = c + T^m for all m >= K, hence γ̃_k(P(6(t+p),t+p)) = γ̃_k(P(6t,t)) + c for all t >= max(K,2).
*Proof.* T^{m+p} = T^{m-K} ⊗ T^{K+p} = T^{m-K} ⊗ (c + T^K) = c + T^m; then apply Lemma 1. ∎
(No appeal to the min-plus cyclicity theorem is needed; the equality is simply observed.)

**Symmetry remark (used only by the reduced runs S and B, not by A).** Row rotation r -> r+1 and permutations
of the colours are automorphisms of the column structure, so T^m[g s][g s'] = T^m[s][s'], and they commute with ρ.
So it is enough to compute the rows of T^m for one representative s of each orbit.

### Computer part

- **C1 (k = 2).** T^30 = 42 + T^22 entrywise (all 15625^2 entries, none infinite), and this is the first m with
  T^{m+8} = 42 + T^m. γ̃_2(P(6t,t)) equals the conjectured value for every 2 <= t <= 29 (indeed for all computed t).
  Since the formula f satisfies f(t+8) = f(t) + 42 for t >= 4, Theorem A follows by induction from Lemma 2
  with K = 22, p = 8, c = 42.
- **C2 (k = 3).** T^14 = 36 + T^8 entrywise (none infinite); first such m. γ̃_3(P(6t,t)) equals the conjectured
  value for 2 <= t <= 13 (indeed for all computed t). The formula satisfies f(t+6) = f(t) + 36 for t >= 4, so
  Theorem B follows with K = 8, p = 6, c = 36.
- **C3 (base values agree with the literature).** All 19 values of the paper's Table (k = 2, t = 2..20) and all
  values of its Gurobi table (k = 3, t = 2..51) that fall in the computed range are reproduced.

**Checkers.** `src/tm.cpp` (full matrix, k = 2), `src/tms.cpp` (symmetry-reduced rows, k = 2 and 3), `src/tmsq.cpp` (repeated squaring, partial for k = 3), `src/implB.py` (separate Python encoding, k = 2), `src/tms_mut.cpp` (mutation test: deliberately broken transitions must change the values; `out/mutation_k2.out`), `src/cpsat_check.py` (direct CP-SAT on the graph). Independent referee programs: `audit/rtm.c`, `audit/rtmb.c`, `audit/direct.py`.

## 3. What failed or was not done

- No Lean. The matrices have 2.4e8 (k = 2) and 2.2e9 (k = 3) entries; the proof is "trust two independent programs
  that compute the same finite object". A Lean or CakeML-style check is not attempted.
- No compact certificate. The "certificate" is the finite statement T^{K+p} = c + T^K together with the base
  values; it is re-derived, not read from a file. Each checker recomputes it from scratch in minutes.
- No human-readable proof and no explicit extremal colourings are extracted (the DP keeps values only).
- Lemma 1 (that the transfer matrix models the graph) is a paper argument. It is backed by three things: agreement
  with the paper's own tables, agreement of two separately written encodings, and a direct CP-SAT solve on the
  graph definition for small t (see checkers).
- The sub-scout's CP-SAT value 113 at t = 21 (k = 2) was just a non-optimal incumbent; the exact value is 111.

## 4. Prior work and credit

- Conjectures and the block decomposition: Lange, arXiv:2610.06906 (Section 6, Lemma 6.1, Algorithms 1 and 2).
  Lange's DP uses pairs of outer states (729^2 for k = 2) and was run to t = 20; the state used here (outer
  colours plus pending needs) is smaller and makes full matrix powers feasible.
- Erveš, Žerovnik, Symmetry 13 (2021) 1860: exact values for t ≢ 3 (mod 6), bounds 6t < γ̃_3 <= 6t+6 for
  t ≡ 3 (mod 6), and the conjectured lower bound 6t+3.
- A public repository (incrediblecrab/armchair-mathematics,
  results/rainbow-domination-petersen) with a Lean proof of γ̃_3(P(6t,t)) >= 6t+3 for t ≡ 3 (mod 6). I did not
  read it (no GitHub access by rule) and do not build on it. Theorem B is strictly stronger (6t+6 for t >= 9) but
  is computer-assisted, not Lean. **We do not claim the 6t+3 bound as new.**
- Literature check 2026-12-18: arXiv API search "rainbow AND Petersen AND domination" lists nothing after
  2610.06906. The scout's earlier checks (Left to Solve 404, zbMATH) are in the scouting notes (not included).

## Re-run

```
g++ -O2 -fopenmp -o tms src/tms.cpp && ./tms 2 60 && ./tms 3 27      # minutes; outputs as in out/tmS_k*.out
cc -O2 -fopenmp -o rtmb audit/rtmb.c && ./rtmb 2 40 && ./rtmb 3 22   # independent referee program
python3 audit/direct.py                                              # direct CP-SAT for small t (needs ortools)
```
(Exact argument order: see the usage line at the top of each source file.)
