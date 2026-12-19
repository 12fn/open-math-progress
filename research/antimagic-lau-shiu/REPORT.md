# Lau–Shiu Conjecture 4.1 (arXiv:2410.17674) is false: χ_la(2(3P₂ ∨ O₂)) = 4

Date: 2026-12-18. Nothing was posted or pushed anywhere.

## 1. Source and definitions (checked against the paper, `paper/p.txt`)

G.-C. Lau, W. C. Shiu, *On local antimagic chromatic number of the join of two special families of graphs — II*,
arXiv:2410.17674v1.

- Section 1: for a graph G of size q, a bijection f : E → {1,…,q} is a *local antimagic labeling* if
  f⁺(u) ≠ f⁺(v) for every edge uv, where f⁺(u) is the sum of the labels of the edges at u. χ_la(G) is the minimum
  number of distinct values of f⁺ over all local antimagic labelings. The paper applies this to disconnected graphs.
- Graph: bP₂ ∨ O_m has vertices u_i, v_i (1 ≤ i ≤ b), x_j (1 ≤ j ≤ m) and edges u_i v_i, u_i x_j, v_i x_j.
  a(bP₂ ∨ O_m) is a disjoint copies of it; q = ab(2m+1).
- Section 4: "χ_la(a(bP₂ ∨ O_m)) = 3 for all a, b, m ≥ 2 except a is even and b is odd."
  **Conjecture 4.1.** For r, s ≥ 1 and m ≥ 2, χ_la(2r((2s+1)P₂ ∨ O_m)) = 3.

Throughout: a = 2r copies, b = 2s+1, "3-colouring" = local antimagic labeling with at most 3 distinct vertex sums.

## 2. Results

| # | Statement | Status |
|---|-----------|--------|
| R1 | 2(3P₂ ∨ O₂) (16 vertices, 30 edges) has no local antimagic labeling with ≤ 3 distinct vertex sums. So Conjecture 4.1 fails at r = s = 1, m = 2. | **Lean 4 kernel-checked** (`lean/Counterexample.lean`, axioms propext, Classical.choice, Quot.sound) + human proof (§3) + two independent computer checks (§5) |
| R2 | χ_la(2(3P₂ ∨ O₂)) = 4. | Lower bound: R1. Upper bound: explicit labelling `lab/k4_2_3_2.json` (found by CP-SAT, verified by the solver-free `check.py`; printed in §6) |
| R3 (Thm B) | For a even, b odd and **m = b**: a(bP₂ ∨ O_b) has no 3-colouring. So Conjecture 4.1 fails for every r, s ≥ 1 at m = 2s+1. | **Human proof** (§3, parity; 6 lines). Not in Lean. Consistent with the exhaustive filter for (a,b,m) = (2,3,3), (4,3,3), (6,3,3), (8,3,3), (2,5,5), (4,5,5), (2,7,7) |
| R4 (Thm C) | For a even, b odd, 1 ≤ m < b with 2(b−m)(4bm+1) + m(2bm+1) > 2ab(2m+1) − 2b + 1: no 3-colouring. | **Human proof** (§3). Not in Lean except the instance R1. |
| R5 (Cor.) | For a = 2: 2((2s+1)P₂ ∨ O_m) has no 3-colouring whenever 1 ≤ m ≤ 2s+1. So Conjecture 4.1 fails for r = 1 and all s ≥ 1, 2 ≤ m ≤ 2s+1 (an infinite two-parameter family). | **Human proof** (R3 + R4; the inequality is verified by hand in §3 and numerically for odd b < 400 by `coverage.py`) |
| R6 | No 3-colouring for (a,b,m) = (4,3,2), (6,3,2), (8,3,2), (4,5,4) — cases with m < b that Thm C does not reach. | **Computer-assisted, unverified program**: exhaustive necessary-condition filter `atoms2.py` (§4). For (4,3,2) also CP-SAT INFEASIBLE on all four type patterns (§5). No machine-checkable certificate. |
| R7 | The conjecture is TRUE in some cases with m > b: explicit 3-colourings exist for the (a,b,m) listed in §6. | Labellings in `lab/`, verified by `check.py` |
| R8 | Guess (not proved): for a even and b ≥ 3 odd, χ_la(a(bP₂ ∨ O_m)) = 3 iff m > b. | **Open.** Evidence only: R3–R7. "Only if" is proved for a = 2 (R5) and for m = b (R3); "if" has no proof at all. |

What is **not** claimed: nothing is proved about χ_la being exactly 4 beyond R2 (and the 4-colourings listed in §6);
R6 rests on my own enumeration program plus CP-SAT, not on a checked certificate; R8 is a guess.

## 3. Proofs (human-checkable)

**Setup.** Let f be a local antimagic labeling of a(bP₂ ∨ O_m) with at most three colours (vertex sums).
In one copy, u₁, v₁, x₁ form a triangle, so exactly three colours A, B, C occur and all three occur in every copy.
Each x_j is adjacent to u₁ and v₁, so every x_j of the copy has the third colour; call it the **type** t of the copy.
Each u_i, v_i is adjacent to x₁ and to each other, so {f⁺(u_i), f⁺(v_i)} is the set of the two colours other than t.

For a copy of type t, with t', t'' the other two colours and T = A + B + C, write
P = sum of its b path labels f(u_i v_i), and Sp = sum of its 2bm spoke labels. Then

- (E1) Sp = m·t (the x_j are pairwise non-adjacent and their edges are exactly the spokes);
- (E2) b·t' = P + (sum of spokes at the b vertices coloured t'), and the same for t''. Adding: b(t' + t'') = 2P + Sp.

Hence **2P = b(T − t) − m·t = bT − (b+m)t**, and the label sum of the copy is S = P + Sp = (bT + (m−b)t)/2.
Let Q = q(q+1)/2 be the sum of all labels, q = ab(2m+1).

**Lemma 0 (same type impossible; this is why the authors' method stops here).** If a is even and b is odd, the copies
cannot all have the same type. *Proof.* Otherwise all copies have the same label sum S, so aS = Q, i.e.
S = b(2m+1)(q+1)/2. Here q is even (a is even), so b(2m+1)(q+1) is odd, and S is not an integer. ∎

**Theorem B (m = b).** a even, b odd, m = b: no 3-colouring.
*Proof.* With m = b, 2P = b(T − 2t) for each copy, so b(T − 2t) is even, and b odd gives T even.
Summing S = P + bt = bT/2 over the a copies: abT/2 = Q, so T = 2Q/(ab) = (2b+1)(q+1), which is odd because q is even.
Contradiction. ∎ (No case distinction on types is needed.)

**Theorem C (m < b).** a even, b odd, 1 ≤ m < b. If
2(b−m)(4bm+1) + m(2bm+1) > 2ab(2m+1) − 2b + 1, there is no 3-colouring.
*Proof.* By Lemma 0 there are two copies of different types, say copy 1 of type A and copy 2 of type B.
Let P₁, P₂ be their path sums and C₁, C₂ the sums of the spokes at the vertices coloured C in copy 1, copy 2
(bm spokes each). In copy 1 the spokes at B-vertices sum to mA − C₁ by (E1), so (E2) gives bB = P₁ + mA − C₁.
In copy 2 likewise bA = P₂ + mB − C₂. Adding:

  P₁ + P₂ = (b − m)(A + B) + C₁ + C₂.   (★)

Now use that labels are distinct positive integers ≤ q:
- the 4bm spokes of the two copies have sum m(A+B) ≥ 1 + … + 4bm, so A + B ≥ 2b(4bm+1);
- the 2bm spokes counted in C₁ + C₂ have sum ≥ bm(2bm+1);
- the 2b path edges have sum P₁ + P₂ ≤ q + (q−1) + … + (q−2b+1) = b(2q − 2b + 1).

Since b − m > 0, (★) gives b(2q−2b+1) ≥ 2b(b−m)(4bm+1) + bm(2bm+1); divide by b to contradict the hypothesis. ∎

**Corollary (a = 2).** For a = 2 the hypothesis of Theorem C reads 2(b−m)(4bm+1) + m(2bm+1) > 8bm + 2b + 1.
As b − m ≥ 1 the left side is ≥ 8bm + 2 + 2bm² + m, and 2bm² + m + 2 > 2b + 1 for m ≥ 1. So Theorem C applies to
every 1 ≤ m < b, and with Theorem B: no 3-colouring of 2(bP₂ ∨ O_m) for b ≥ 3 odd, 1 ≤ m ≤ b.

**The smallest case by hand, 2(3P₂ ∨ O₂)** (q = 30, Q = 465; this is the argument formalised in Lean, with weaker
constants). Same type: both copies have the same sum, 465 is odd — impossible. Different types A, B: by (E1),
(E2): 2P₁ + 5A = 3T and 2P₂ + 5B = 3T, and P₁ + P₂ + 2(A+B) = 465. The 24 spokes are distinct labels, so
2(A+B) ≥ 1+…+24 = 300, hence P₁ + P₂ ≤ 165. Adding the first two: 2(P₁+P₂) = (A+B) + 6C, and each of the 6 vertices
coloured C has C = (its path label) + (two distinct spoke labels) ≥ path label + 3, so 6C ≥ P₁ + P₂ + 18. Therefore
P₁ + P₂ ≥ A + B + 18 ≥ 168 > 165. Contradiction. ∎

Remark on why the scout's CP-SAT runs returned UNKNOWN: the same-type case dies only by a global parity argument
(CP-SAT needs 66 s for it even after the type split), and the generic model never splits on types.

## 4. Lean (R1)

File: `lean/Counterexample.lean` (single file, imports Mathlib). Statements:

```lean
abbrev V := Fin 2 × ((Fin 3 × Bool) ⊕ Fin 2)   -- copy; inl (i,false)=u_i, inl (i,true)=v_i, inr j = x_j
def adjB : (Fin 3 × Bool) ⊕ Fin 2 → (Fin 3 × Bool) ⊕ Fin 2 → Bool
  | .inl (i, s), .inl (i', s') => i = i' && s != s'
  | .inl _, .inr _ => true
  | .inr _, .inl _ => true
  | .inr _, .inr _ => false
def G : SimpleGraph V where Adj p q := p.1 = q.1 ∧ adjB p.2 q.2 = true ...
def vsum (H : SimpleGraph V) [DecidableRel H.Adj] (f : Sym2 V → ℕ) (v : V) : ℕ :=
  ∑ w ∈ H.neighborFinset v, f s(v, w)
def IsLocalAntimagic (H : SimpleGraph V) [DecidableRel H.Adj] (f : Sym2 V → ℕ) : Prop :=
  Set.BijOn f H.edgeSet (Set.Icc 1 H.edgeFinset.card) ∧ ∀ v w, H.Adj v w → vsum H f v ≠ vsum H f w
theorem G_card_edges : G.edgeFinset.card = 30
theorem no_local_antimagic_3_colouring :
    ¬ ∃ f : Sym2 V → ℕ, IsLocalAntimagic G f ∧ (Finset.univ.image (vsum G f)).card ≤ 3
```

Check (about 60 s):

```
cd $FC   # any Lean 4.33.1 + Mathlib project
PATH=$HOME/.elan/bin:$PATH lake env lean $OLDPWD/lean/Counterexample.lean
```

Output (saved in `lean/check.out`):

```
'Antimagic.core' depends on axioms: [propext, Classical.choice, Quot.sound]
'Antimagic.no_local_antimagic_3_colouring' depends on axioms: [propext, Classical.choice, Quot.sound]
```

No `sorry`, `admit`, `native_decide`, `axiom`, `implemented_by`, `extern` (grep is clean). `decide` (kernel) is used
for finite facts about G (30 edges, neighbour sets, injectivity of the edge naming); `omega` for the arithmetic.
One `set_option maxHeartbeats 3200000` on `core`.

Faithfulness points a reviewer should look at (I did, but it is the part Lean cannot check):
- `G` is the intended graph: `adjB` is the adjacency of 3P₂ ∨ O₂, the `p.1 = q.1` clause makes two disjoint copies,
  and `G_card_edges` confirms 30 edges.
- `f` is a function on all of `Sym2 V`; only its values on edges matter (`BijOn` on `G.edgeSet`, sums over
  neighbours). This matches "bijection E → {1,…,q}".
- The conclusion is "at most 3 colours is impossible", which is stronger than "not exactly 3".
- The statement is not vacuous: a labelling with 4 colours exists (§6), though that fact is not formalised.

## 5. Computer checks (not certificates)

- `atoms.py` / `atoms2.py` — exhaustive filter. For every assignment of types to copies (up to symmetry) and every
  colour triple (A,B,C) (two are enumerated up to the trivial bound max(2b, m+1) largest labels, the third is forced
  by the total), compute the forced sums of the 3a "atoms" (per copy: path edges, spokes at t'-vertices, spokes at
  t''-vertices; formulas of §3) and test, for every union of atoms with k edges and sum s,
  k(k+1)/2 ≤ s ≤ k(2q−k+1)/2, plus integrality and positivity of P. Zero survivors ⇒ no 3-colouring.
  `atoms2.py` is the same test using symmetry between equal-type copies; both agree on six cases.
  Validation of the filter: it leaves survivors on cases the paper proves have χ_la = 3
  ((a,b,m) = (3,3,2), (2,2,2), (1,3,2), (2,4,3), (3,3,3)), and the colour triple of every labelling found by
  CP-SAT in §6 appears among the survivors where checked ((2,3,4): (153,183,103)).
  Results (0 survivors): (2,3,2), (2,3,3), (2,5,2..5), (2,7,2), (2,7,6), (2,7,7), (4,3,2), (4,3,3), (4,5,2..5),
  (6,3,2), (6,3,3), (8,3,2), (8,3,3). Survivors exist for (2,3,4..6), (2,5,6), (2,7,8), (4,3,4), (4,5,6), (6,3,4).
  Log: `atoms_runs.out`.
- `find.py` — CP-SAT (OR-tools 9.15) on the type-split model of §3. `findk.py` — generic CP-SAT model with no
  structural assumption (used only to find labellings). Log: `cpsat_runs.out`. CP-SAT's INFEASIBLE answers are not
  proof-logged.
- `check.py` — solver-free verifier for a labelling file: rebuilds the graph from the definition, checks the
  bijection onto 1..q, checks adjacent sums differ, prints the distinct sums.
- No SAT/DRAT route was needed (and no SAT solver or drat-trim is installed on this box).

## 6. Labellings

An independent referee's own generic CP-SAT model (audit/AUDIT.md) is INFEASIBLE on five of the six cases of the exhaustive split for (2,3,2); the sixth is INFEASIBLE in 0.2 s after adding two constraints that follow directly from adjacency. The Lean proof (lean/Counterexample.lean) is the authoritative check for (2,3,2).

## 7. What failed / was not done

- No human proof of non-existence for general even a with m < b outside Theorem C's range ((4,3,2), (6,3,2),
  (8,3,2), (4,5,4), …). The LP duals (`lpdual.py`, exploration only) show the needed inequality combination changes
  with the type vector; I did not find a uniform argument. These cases are computer-only (R6).
- No general construction for m > b. Only individual labellings from CP-SAT.
- Theorems B and C are not formalised in Lean; only the instance (a,b,m) = (2,3,2).
- The b = 1 cases the scout tried are outside the conjecture (b = 2s+1 ≥ 3) and were not studied.
- Literature: only the scout's earlier check (SHORTLIST.md §5) — I did not redo a search for later papers by
  Lau–Shiu that might already retract or settle Conjecture 4.1. Do that before any write-up.

## 8. Re-run commands

```
cd research/antimagic-lau-shiu   # code/ holds the scripts
PY=python3   # needs ortools
python3 atoms.py 2 3 2            # exhaustive filter, smallest case -> 0 survivors
python3 atoms2.py 4 3 2 1         # a b m [limit per type vector]
python3 coverage.py               # which (a,b,m) Theorems B/C cover
$PY find.py 2 3 2 01 60           # type-split CP-SAT: a b m types timelimit [out.json]
$PY findk.py 2 3 2 4 300 lab/k4_2_3_2.json && python3 check.py lab/k4_2_3_2.json
./runs.sh > cpsat_runs.out        # all CP-SAT runs of this report (4 workers, sequential)
for f in lab/*.json; do python3 check.py $f; done
# Lean: see §4
```
