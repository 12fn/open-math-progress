SOUND WITH FIXES

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*

The theorem and its proof are correct for every N ≥ 2, every w in [0,1], and all ties. The Lean file proves the stated inequality. The fixes are to the prose only. CONJECTURES.md §1 (every fixed initial count) now has a proof in `EXTENSION.md`, which is unreviewed.

## What was checked

**1. Source definitions (arXiv v3, 29 Nov 2022, PDF fetched and read).**
- Fitness is eqs (1)–(4), p. 3: divided by N−1, self excluded, `1−w+w·payoff`, w in [0,1], payoffs strictly positive. This matches the claim.
- The process is birth–death with selection on birth (pp. 3–4, eqs (5)–(7)). The formula is (8)–(10), p. 4. Other update rules are mentioned (p. 4) but not studied.
- The paper sets w = 1 "for most of our analysis" (p. 4), so its test is presumably at w = 1. General w reduces to this through the effective entries, so the theorem covers slightly more than the test.
- The property tested is ρ_{N+1} < ρ_N for every N ("always decreasing", eq. (11)). The §3.1.1 quotation on p. 11 is verbatim. The same sentence is in the 2024 thesis and the author copy.
- Other readings. With self-interaction included the result holds, more easily. For birth–death with selection on death (death ∝ 1/fitness) the down/up ratio is the same, so it holds. For death–birth, where the N−1 survivors compete, it is **false**: (a,b;c,d) = (1,100;2,101), w = 1 gives ρ₂ = 1/2 and ρ₃ = 14000/25413 ≈ 0.551.

**2. Coverage of Theorems 1 and 2.** I rederived both conditions. The table is right for the paper's distinct-entry orders. With ties, the part of {a ≤ c, b ≤ d} not covered by either theorem is exactly

    {a > b, c > d}   ∪   {a ≤ b, c < d, bc > ad, c + d < 2b}.

I checked this on all 2,025 integer games with entries 1–9. The table omits the tie cases. In the row d>b>c>a, the paper's inequality (21) already settles every N ≥ (d−c)/(d−b), so for each such game only finitely many N were open. The two rows marked "Entire order" are where the result is new at all sizes.

**3. Proof.** Every step was checked by hand.
- The reduction to effective entries, the ratio B_i/A_{i−1}, the telescoping, and the interleaving x'_j ≤ x_j ≤ x'_{j+1} for j ≤ m are correct.
- §2 (ratio falls): the weight identity is correct, there are m+1 strict inequalities, and a·P'_{m+1} = T'_{m+1}.
- §3 (ratio rises): the case a ≥ b is correct. For a ≤ b, the recursion for V, the determinant a(b−a)/(m(m+1)), the induction over 0 ≤ j ≤ m, and the final decomposition are correct.
- N = 2 to 3 (m = 1) uses only j = 0, 1 and causes no trouble. w = 0 gives 1/N. w = 1 is the raw game. Δ = 0 and a = b fall in both branches consistently.

**4. Numerics (`ref_check.py`, my own code, exact rationals).** The chain was solved from the raw probabilities (5)–(7), without using formula (8). There were 11,108 comparisons at k = 1, with extreme payoffs, ties and w in {0, 1/50, 1/2, 49/50, 1}. All were strict.

**5. Lean.** Rebuilt in a scratch copy. It has no `sorry` or `native_decide`, and only the three standard axioms.
- `Moran.decline` states strict decline of the explicit formula (8) with fitness (3)–(4), for real payoffs, 0 ≤ w ≤ 1 and N ≥ 2. It is faithful.
- `Moran.harmonic_decline` is about any two solutions of the first-step equations. It does not show that a solution exists. Existence is elementary, but it is not in the file.
- `faithfulness.md` is honest. It says no path measure is built. It should also mention existence.

**6. `check_counts.py`.** It is not used in the proof. It is evidence only for the separate coefficient conjecture. The script reruns with the stated totals. My separate expansion for N = 2–7 also found no negative coefficient. Calling these "certificates" is misleading.

## Required fixes

1. **RESULT.md**, heading and first sentence under the table's introduction. Replace "The advance over those theorems is the all-size comparison on the following remaining regions, written in effective entries $`u\mapsto1-w+wu`$." with:
   > The advance over those theorems is the all-size comparison on the following remaining regions, written in effective entries $`u\mapsto1-w+wu`$. The table lists the paper's orders, which have distinct entries. With ties allowed, the part of $`a\le c,\ b\le d`$ covered by neither theorem is exactly $`\{a>b,\ c>d\}\cup\{a\le b,\ c<d,\ bc>ad,\ c+d<2b\}`$.

2. **RESULT.md**, after the table. Replace "Their large-population observation there is also prior work." with:
   > Their inequality (21) also settles every $`N\ge(d-c)/(d-b)`$ in that order, so for each such game only finitely many sizes were open.

3. **RESULT.md**, link. Replace "[Theorems 1–2](https://arxiv.org/pdf/2207.07716#page=10)" with:
   > [Theorem 1](https://arxiv.org/pdf/2207.07716#page=7), [Theorem 2](https://arxiv.org/pdf/2207.07716#page=9) and [their joint coverage](https://arxiv.org/pdf/2207.07716#page=10)

4. **RESULT.md**, reproduction list. Replace "recomputes the three polynomial certificates for starting sizes 2–23." with:
   > recomputes coefficient counts for starting sizes 2–23. These support only the separate conjecture in CONJECTURES.md §2 and are not used in the proof.

5. **lean/faithfulness.md**, Scope. After "The theorem on first-step systems takes the equations as hypotheses." add:
   > It does not prove that a solution exists. Existence is elementary (normalized partial sums of the products) but is not formalized.

6. **RESULT.md**, end. Replace "The theorem makes no comparison between different games, different intensities, or arbitrary starting counts." with:
   > The theorem makes no comparison between different games or intensities. It is specific to update rules whose down/up ratio is the fitness ratio $`g_i/f_i`$. For death–birth updating it fails: $`(a,b;c,d)=(1,100;2,101)`$, $`w=1`$ gives $`\rho_2=1/2<\rho_3=14000/25413`$.

If `EXTENSION.md` survives its own review, CONJECTURES.md §1 and the corresponding part of the research plan should be rewritten as a theorem.

## Not checked

- Novelty beyond four arXiv API abstract queries, which found nothing overlapping. Web search was unavailable. I did not re-screen the citing papers, Zenodo, DataCite or the problem boards.
- The journal's typeset version (I read arXiv v3, and searched the author copy and thesis for the quoted sentence only).
- The coefficient conjecture (CONJECTURES.md §2) beyond the finite checks.
- `EXTENSION.md` is not in Lean.
