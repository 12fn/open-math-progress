> **Note added 20 December 2026.** This is the original working report, written before the prior-work audit. Every case k ≤ 15, including all of GP(n,2), was already proved by Kang, Lee, Lee and Oh (October 2026); only the remaining orders with 16 ≤ k ≤ 30 are claimed as new. See [README.md](README.md).

# Star 5-edge-colourings of generalized Petersen graphs GP(n,k) for fixed k (Zhu–Shao conjecture)

Date: 2026-12-18.

## 0. One-paragraph summary

> **Historical.** This section predates the audit. Its lists of open cases are out of date: every case with k ≤ 15 is prior work.

For every k in the range listed in section 2 and **every** n > 2k (n ≥ 4 for k = 1), the generalized Petersen graph
GP(n,k) has a star edge colouring with 5 colours. In particular **χ′_s(GP(n,2)) ≤ 5 for all n ≥ 5**, which includes the
cases the literature lists as open (n odd, and n ≡ 2 mod 6). The proof is a periodic block construction: a finite
certificate per k (a base word A and a few longer words that share a long prefix with A^∞), plus a short gluing
argument that is uniform in n. The whole chain "certificate ⇒ theorem for all n" is **Lean-kernel-checked** for every
k from 1 to 30 (axioms: propext, Classical.choice, Quot.sound only). The runs for k = 13..30 were added on 20 December 2026.

The full conjecture (all k simultaneously) is **not** proved. See section 5.

## 1. The problem and what the literature says

> **Historical.** This section predates the audit. Its lists of open cases are out of date: every case with k ≤ 15 is prior work.

Source read: B. Omoomi, M. Vahid Dastjerdi, *Star edge coloring of generalized Petersen graphs*, arXiv:2410.15024v1. Quotes:

- Definition (abstract): "the smallest integer k for which G admits a proper edge coloring with k colors such that
  every path and cycle of length four is not bicolored."
- GP(n,k), n ≥ 2k: vertices u_0..u_{n-1}, v_0..v_{n-1}; edges u_i u_{i+1}, v_i v_{i+k}, u_i v_i.
- "Conjecture 2. [9] If GP(n,k) ≠ GP(3,1), then χ′_s(GP(n,k)) ≤ 5." ([9] = Zhu, Shao, Discuss. Math. Graph Theory
  41(2), 2021.)
- What [9] proved, as summarised there: χ′_s = 4 iff n ≡ 0 (mod 4) and k odd; 5-colourable for d = gcd(n,k) ≥ 3
  "with the exception of the case that d = 3, k ≠ 3 and n/3 = 1 (mod 3)"; and "partial results" in the cases
  "n = 0 (mod 2), k = 1 (mod 2), and d = 1", "n ≥ 5 and k = 1", "n = 0 (mod 6), and k = 2".
- What arXiv:2410.15024 proves: Theorem 1: "If GP(n,k) with n ≥ 2k is a generalized Petersen graph which
  GCD(n,k) ≥ 3, then" it has a 5-star edge colouring. Theorem 2: "Let n ≥ 2k, GCD(n,k) = 2, and t be the minimum
  positive integer which tk = 2 (mod n). Then, GP(n,k) admits a 5-star edge coloring in the following cases.
  (1) n = 0 (mod 6). (2) n = 2 (mod 6), t = 2 (mod 3). (3) n = 4 (mod 6), t = 1 (mod 3)."

Open cases that follow from this (my reading; the paper has no explicit list of open cases):

- d = 1, apart from what [9] covers (n even and k odd; k = 1). So d = 1 with n odd, or with k even, is open.
- d = 2 outside Theorem 2: n ≡ 2 (mod 6) with t ≢ 2 (mod 3); n ≡ 4 (mod 6) with t ≢ 1 (mod 3).
- For k = 2: n odd gives d = 1 with k even (open). n even gives d = 2 and t = 1, so n ≡ 0, 4 (mod 6) are covered and
  **n ≡ 2 (mod 6) is open**. This matches our earlier notes.

Caveats on the literature claim: I did not read Zhu–Shao [9] itself, only its summary in arXiv:2410.15024. A fresh arXiv
API search (2026-12-18) for "star edge coloring" + Petersen and for "star chromatic index" returned nothing newer on
generalized Petersen graphs than arXiv:2410.15024 (newest hit overall: a 2025 paper on cubic Halin graphs). An earlier search
had already checked zbMATH and the other registries. "New" below means "not found in that search", nothing stronger.

## 2. Statements proved, with verification status

Notation: StarEdgeColorable5(G) = there is c : E(G) → {0,..,4}, proper, such that no path with four edges and no
4-cycle has all its edges in two colours.

| # | Statement | Status |
|---|-----------|--------|
| T1 | For all n ≥ 4: StarEdgeColorable5(GP(n,1)) | **Lean-kernel-checked** (`lean/CertK1.lean`, `StarGP.star_GP_1`) |
| T2 | **For all n ≥ 5: StarEdgeColorable5(GP(n,2))** | **Lean-kernel-checked** (`lean/CertK2.lean`, `StarGP.star_GP_2`) |
| T3 | For all n ≥ 7: StarEdgeColorable5(GP(n,3)) | **Lean-kernel-checked** (`lean/CertK3.lean`, `StarGP.star_GP_3`) |
| Tk | For each k = 4, 5, …, 30 and all n ≥ 2k+1: StarEdgeColorable5(GP(n,k)) | **Lean-kernel-checked** (`lean/CertK{k}.lean`, `StarGP.star_GP_{k}`) |
| L  | Covering lemma, locality lemma, gluing lemma (section 3), for arbitrary k ≥ 1 | **human proof** (section 3) and **Lean-kernel-checked** (`lean/StarGP.lean`: `star_of_good`, `Good0.congr`, `glue_ok`) |

`#print axioms` output for every Lean theorem above:
`'StarGP.star_GP_k' depends on axioms: [propext, Classical.choice, Quot.sound]`.

The Lean statement, unfolded (`star_GP_2_explicit`):

```lean
def GP (n k : ℕ) : SimpleGraph (Bool × ZMod n) :=
  SimpleGraph.fromRel fun x y =>
    (x.1 = false ∧ y.1 = false ∧ y.2 = x.2 + 1) ∨      -- rim   u_i u_{i+1}
    (x.1 = false ∧ y.1 = true ∧ y.2 = x.2) ∨           -- spoke u_i v_i
    (x.1 = true ∧ y.1 = true ∧ y.2 = x.2 + (k : ZMod n))  -- inner v_i v_{i+k}

structure IsStarEdgeColoring (G : SimpleGraph V) (c : Sym2 V → α) : Prop where
  proper : ∀ x y z, G.Adj x y → G.Adj y z → x ≠ z → c s(x, y) ≠ c s(y, z)
  star : ∀ v0 v1 v2 v3 v4, G.Adj v0 v1 → G.Adj v1 v2 → G.Adj v2 v3 → G.Adj v3 v4 →
    v0 ≠ v2 → v0 ≠ v3 → v1 ≠ v3 → v1 ≠ v4 → v2 ≠ v4 →
    ¬ ∃ a b : α, ∀ e ∈ [s(v0, v1), s(v1, v2), s(v2, v3), s(v3, v4)], c e = a ∨ c e = b

theorem star_GP_2_explicit (n : ℕ) (hn : 5 ≤ n) :
    ∃ c : Sym2 (Bool × ZMod n) → Fin 5, IsStarEdgeColoring (GP n 2) c
```

(The `star` clause covers paths (v0..v4 distinct) and 4-cycles (v4 = v0); v0 ≠ v4 is deliberately not assumed.)
`lean/Sanity.lean` checks that the definitions are not vacuous: GP(5,2), GP(7,2), GP(7,3) are 3-regular, GP(5,2) has
no triangle, the expected edges are edges, and a constant colouring is rejected.

What is new relative to section 1 (to my knowledge): T2 for n odd and n ≡ 2 (mod 6); for k ≥ 3, all (n,k) with
gcd(n,k) = 1 and (n odd or k even), and the gcd = 2 cases outside Theorem 2 of arXiv:2410.15024. Together with that
paper (which handles n = 2k and is not re-proved here), Conjecture 2 holds for every GP(n,k) with k ≤ 30
(Lean-checked on our side). Recall GP(n,k) ≅ GP(n,n−k), so k < n/2 is no restriction.

## 3. The proof (human-readable)

Fix k ≥ 1. Colours are 0..4. A *letter* is a triple (r,s,c) of colours; a *word* is a finite sequence of letters.

**The infinite graph.** G_∞ = GP(∞,k) has vertices u_i, v_i (i ∈ ℤ) and edges R_i = u_i u_{i+1}, S_i = u_i v_i,
C_i = v_i v_{i+k}. The *label* of each of R_i, S_i, C_i is i; the *index* of u_i and v_i is i. A sequence
Φ : ℤ → letters colours G_∞: R_i, S_i, C_i get the three entries of Φ(i). A word w of length n colours GP(n,k) the
same way (indices mod n); call this colouring φ_w, and let w^∞ be the n-periodic sequence i ↦ w[i mod n].

**Bad walks.** A walk is non-backtracking if consecutive edges differ (v_{t+2} ≠ v_t). In a coloured graph a *bad walk*
is a non-backtracking walk with 2 edges of the same colour, or a non-backtracking walk with 4 edges coloured x,y,x,y.

**Lemma 1 (descent).** Let n > 2k and let w be a word of length n. If w^∞ has no bad walk in G_∞, then φ_w is a star
edge colouring of GP(n,k).

*Proof.* The map π : G_∞ → GP(n,k) reducing indices mod n is a graph homomorphism that maps the three neighbours of
each vertex bijectively onto the three neighbours of its image (u_{i+1}, u_{i-1}, v_i have distinct images because
n ≥ 3; v_{i+k}, v_{i-k}, u_i have distinct images because n ∤ 2k, which holds as 0 < 2k < n), and the colour of an
edge of G_∞ under w^∞ is the φ_w-colour of its image. Hence every walk x_0 x_1 … x_m in GP(n,k) lifts, from any chosen
lift of x_0, to a walk in G_∞ with the same colour sequence, and if x_{t+2} ≠ x_t then the lifted vertices differ too.
(i) If two distinct edges xy, yz of GP(n,k) had the same colour, the lift of x y z would be a bad 2-walk. So φ_w is
proper. (ii) Let x_0 … x_4 be a path with four edges or a 4-cycle (x_4 = x_0) whose edges use at most two colours.
By (i) consecutive edges have different colours, so the colours are x,y,x,y; the walk is non-backtracking because
x_0 ≠ x_2, x_1 ≠ x_3, x_2 ≠ x_4; its lift is a bad 4-walk. ∎

(The converse also holds, which is why the Python/C checkers may test the finite graphs GP(n,k) directly: a bad walk
in G_∞ projects to a non-backtracking walk with the same colours; for a proper colouring a non-backtracking 4-walk
coloured x,y,x,y cannot have x_0 = x_3 or x_1 = x_4, since then two distinct edges of colour x, or of colour y,
would share a vertex, so it is a path or a 4-cycle. The Lean development does not need the converse because it
checks windows of G_∞ directly.)

**Lemma 2 (locality: the window a walk can touch).** A walk with at most 4 edges starting at a vertex of index j only
uses edges with labels in [j − 4k, j + 4k].

*Proof.* Every edge joins vertices whose indices differ by 0, 1 or k, so by at most k (k ≥ 1); thus the t-th vertex
of the walk has index within tk of j. The label of an edge is the index of one of its two ends (R_i: u_i; S_i: u_i;
C_i: v_i). The t-th edge (t ≤ 4) has both ends within tk ≤ 4k of j. ∎

So "no bad walk starts at index j" depends only on the *window* Φ(j−4k), …, Φ(j+4k) (8k+1 letters, 3(8k+1) edge
colours). Call the window at j *good* if no bad walk of Φ starts at a vertex of index j. Φ has no bad walk iff all
its windows are good. A word W is *good* if all windows of W^∞ are good; by periodicity it is enough to check the
windows at j = 0, …, |W|−1, a finite check (2 start vertices × 3^4 move sequences per window).

**Lemma 3 (gluing).** Let A, B be good words of lengths a ≥ 1 and b ≥ 8k such that
B[m] = A[m mod a] for all 0 ≤ m < 8k (B starts with the first 8k letters of A^∞). Then for every x ≥ 0 the word
w = B A^x (B followed by x copies of A), of length n = b + ax, is good.

*Proof.* Let Φ = w^∞. Three facts about Φ on the interval [0, n + 8k):
- (a) Φ(z) = B[z] for 0 ≤ z < b.
- (b) Φ(z) = A[(z − b) mod a] for b ≤ z < n + 8k. For z < n this is the definition of w. For n ≤ z < n + 8k:
  z − n < 8k ≤ b, so Φ(z) = B[z − n] = A[(z − n) mod a] by the prefix hypothesis, and (z − n) ≡ (z − b) mod a
  because n − b = ax.
- (c) Φ(z) = B[z mod b] for 0 ≤ z < b + 8k. For z < b this is (a). For b ≤ z < b + 8k: z mod b = z − b < 8k (as
  b ≥ 8k), so B[z mod b] = B[z − b] = A[(z − b) mod a] by the prefix hypothesis, which is Φ(z) by (b)
  (note b + 8k ≤ n + 8k).

Take any window of Φ. Φ is n-periodic, so we may translate its centre to J with 4k ≤ J < n + 4k; the window then
occupies [J − 4k, J + 4k] ⊆ [0, n + 8k).
- If J < b + 4k, the window lies in [0, b + 8k), where by (c) Φ coincides with B^∞. It is a window of B^∞, hence good.
- Otherwise J − 4k ≥ b, the window lies in [b, n + 8k), where by (b) Φ coincides with the translate
  z ↦ A^∞(z − b) of A^∞. It is a window of A^∞, hence good. ∎

Note that the seam windows are exactly the ones handled by (b) and (c): a window that straddles the B|A seam at b, or
the wrap-around seam A|B at n, or (when ax < 8k) both at once, is still inside [0, b+8k) or inside [b, n+8k). There is
no case where a window sees a pattern that is neither a factor of B^∞ nor of A^∞. Inner chords C_i that span a seam
are covered because they are just edges with label i in the window.

**Theorem (for a given k with a certificate).** For k = 1 replace 2k+1 by 4 throughout, since GP(3,1) is the exception. A *certificate* for k consists of integers a ≥ 2k+1 and N0 ≥ 8k and
good words W_n of length n for every 2k+1 ≤ n < N0 + a, such that for N0 ≤ n < N0 + a the word W_n starts with the
first 8k letters of (W_a)^∞. Given a certificate, GP(n,k) is star 5-edge-colourable for every n ≥ 2k+1.

*Proof.* If n < N0 + a, W_n is good, so Lemma 1 applies. If n ≥ N0, put b = N0 + ((n − N0) mod a) and
x = (n − b)/a; W_b (W_a)^x is good by Lemma 3 and has length n; apply Lemma 1. ∎

(For k = 1 the range starts at n = 4, since GP(3,1) is the exception.)

### The certificate for k = 2 (a = 5, N0 = 20)

Letters written as rsc (rim, spoke, inner). Base word A = W_5 = `030 421 314 242 130` (a star 5-edge-colouring of the
Petersen graph). W_20..W_24 begin with A A A `030` (16 letters) and end with:

```
W_20: … 421 321 042 143
W_21: … 421 312 020 141 234
W_22: … 421 321 403 203 412 104
W_23: … 123 424 312 201 040 132 423
W_24: … 421 321 403 024 214 313 421 104
```

W_6..W_19 are unconstrained good words. Full data: `cert/cert_k2.json` (and `.txt`).

## 4. Certificates and checks

Certificates: `cert/cert_k{k}.json` = `{k, a, N0, W: {n: [[r,s,c],…]}}` (and a plain-text copy `cert_k{k}.txt`).
Parameters found: a = 2k+1 for k ≥ 2 (a = 4 for k = 1); N0 = 4a for 2 ≤ k ≤ 6 (N0 = 8 for k = 1), N0 = 5a for
7 ≤ k ≤ 30 (N0 = 4a was UNSAT for k = 7..12 and not tried beyond).
They were found by `comp/make_cert.py` (SAT, CaDiCaL from the Lean toolchain); the search code is **not trusted**.

Checks (all re-runnable, section 6):

1. `comp/check1.py` (Python, shares no code with the search). Builds the finite graph GP(n,k) from the definition and
   enumerates all paths/cycles with four edges. Checks (C1) every W_n is a star edge colouring of GP(n,k);
   (C2) the prefix condition; (C3) as an end-to-end test of Lemma 3, the glued word for every n from N0 to 600
   directly on GP(n,k).
2. `comp/check2.c` (C, different algorithm: union-find on each two-colour subgraph, components must have ≤ 3 edges).
   Same (C1), (C2), and (C3) for all n ≤ 4000.
3. Mutation test `comp/mutate.py`: every single-colour change of the certificate (each edge of each word, each of the
   4 other colours) plus 3 structural corruptions. Result for k = 2: 3483 mutants, 2 accepted by both checkers;
   k = 3: 6891 mutants, 24 accepted by both; **0 disagreements between the checkers**. The accepted mutants are
   genuinely valid alternative certificates (a recoloured edge that still gives a star colouring and does not touch
   the prefix); every other mutant is rejected by both.
4. Lean: `lean/StarGP.lean` (definitions, Lemmas 1–3, generic in k), `lean/CertK{k}.lean` (generated by
   `comp/gen_lean.py` from the JSON: the words, `decide +kernel` proofs that each word is good and that the prefix
   condition holds, and the final theorem). Lean mutation test: changing one colour of W_22 (k = 2), outside or inside
   the prefix, makes `decide` fail ("proved that the proposition … is false") and the theorem picks up `sorryAx`.
   No `sorry`, `admit`, `native_decide`, `axiom`, `implemented_by`, `extern` in any file (`run_all.sh` greps).

Note on (C1) versus the Lean check: the Python/C checkers verify each W_n on the finite graph GP(n,k); the Lean files
verify the windows of W_n^∞ in G_∞. These are equivalent by Lemma 1 and its converse, and both were run.

## 5. What was NOT achieved

- **The conjecture for all k is not proved.** The method gives one finite certificate per k. For every k tried
  (1 ≤ k ≤ 30) the SAT search succeeded at the first or second parameter choice tried (a = 2k+1, N0 = 4a or 5a; about 1–3 minutes each), which suggests a uniform construction exists,
  but I have none.
- I did not prove any lower bound (χ′_s = 5 exactly). By Zhu–Shao (as quoted), χ′_s = 4 iff n ≡ 0 (mod 4) and k odd,
  so the bound 5 is tight in the other cases, but that is their theorem, not checked here.
- n = 2k (the non-cubic case allowed in arXiv:2410.15024) is not treated; it is covered by that paper
  (gcd = k ≥ 3, or GP(4,2) by Theorem 2(3), or GP(2,1)).
- I did not read Zhu–Shao's paper directly; "open" rests on arXiv:2410.15024 plus the searches described in section 1.
- The Lean files were checked with `lake env lean` (elaborator + kernel); I did not additionally run an external
  kernel re-checker (`lean4checker`).

## 6. How to re-run everything

```sh
cd star-edge-colouring-gp
./run_all.sh                          # both checkers for k = 1..30 and the mutation tests
REF=1 ./run_all.sh                    # also the first referee's checker
FC=DIR LEAN_KS="1 2 3" ./run_all.sh   # also Lean for k = 1, 2, 3 (DIR: a Lean 4.33.1 + Mathlib project)
FC=DIR ./run_all.sh                   # also Lean for k = 1..12
FC=DIR LEAN_KS=all ./run_all.sh       # also Lean for k = 1..30: about 9 hours and up to 30 GB of memory
```

`run_all.sh` requires all 30 certificates, stops at the first failure, regenerates each Lean file and compares it with the
shipped one, and checks the axioms printed for each theorem. The second referee's checks have their own scripts in
`audit-astra/`.

Single commands:

```sh
cd comp
python3 check1.py ../cert/cert_k2.json 600
gcc -O2 -o check2 check2.c && python3 export_txt.py ../cert/cert_k2.json | ./check2 4000
python3 mutate.py ../cert/cert_k2.json
python3 make_cert.py 2 5 20          # re-find a certificate (overwrites cert/cert_k2.json; output may differ)

FC=<any Lean 4.33.1 + Mathlib project>; D=$PWD/../lean
cd $FC
lake env lean --root=$D $D/StarGP.lean -o $D/olean/StarGP.olean
lake env bash -c "LEAN_PATH=$D/olean:\$LEAN_PATH lean $D/CertK2.lean"
```

Lean timings observed (one core, niced, shared machine): k = 2: 9 s; 3: 14 s; 4: 28 s; 5: 44 s; 6: 63 s; 7: 2 m 40 s;
8: 2 m 49 s; 9: 3 m 16 s; 10: 4 m 20 s; 11: 10 m 12 s; 12: 13 m 23 s. Peak RSS: 13.3 GB (k = 9) to 15.5 GB (k = 12).
For k = 13..30, with four running at once: 7 min and 13 GB (k = 13), 9 min and 19 GB (k = 16), 15 min and 22 GB (k = 20), 28 min and
27 GB (k = 25), 73 min and 29 GB (k = 30); 8.3 hours in total.
Run the Lean checks one at a time.

## 7. Files

- `REPORT.md` (this file), `run_all.sh`, `logs/`
- `cert/cert_k{k}.json`: certificates
- `comp/find_blocks.py`, `comp/make_cert.py`: SAT search (untrusted); `comp/find_joint.py`: exploratory
- `comp/check1.py`, `comp/check2.c`, `comp/export_txt.py`, `comp/mutate.py`: checkers
- `comp/gen_lean.py`: JSON → Lean
- `lean/StarGP.lean`, `lean/Sanity.lean`, `lean/CertK{k}.lean`
