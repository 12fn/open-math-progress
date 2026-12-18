# Nim on Boolean matrices (Curran–Locke–Low, Conjecture 1): already solved

**Status: not new.** The conjecture is proved in the literature, and the full classification below
is already kernel-checked in Lean by someone else. What is in this directory is an independent
rediscovery plus checkers. Nothing here should be published as a new result.

## 1. The target and what the literature says

Source (read here, `src/xg4.pdf`, from the Integers site): S. J. Curran, S. C. Locke, R. M. Low,
*A variant of Nim played on Boolean matrices*, Integers 23 (2023) #G4. Game (Section 2): a (0,1)-matrix;
a move deletes a nonzero row or column; last mover wins; zero lines may be dropped (Remark 1).
U_n is the n × n matrix with 1 at (i,j) iff i ≤ j. **Conjecture 1 (p. 4): Gr(U_n) = 0 for every even n ≥ 2.**

The same game has two other names.

| Name | Paper | Relevance |
|---|---|---|
| Grim (delete a vertex, isolated vertices vanish), here on the half graph | Adams, Dixon, Elder, Peabody, Vega, Willis, arXiv:1507.05673 (read in full); Barretto, Basi, Miyake, PUMP J. 1 (2018) 48–61 (read in full, Wayback copy) | Complete, complete multipartite, paths, cycles, wheels, automorphism trick. Nothing on half, chain or threshold graphs. Adams Thm 4 does not apply to the half graph (the only candidate involution r_i ↔ c_{n+1−i} maps some vertices to neighbours). |
| Grim, compensation variant | Davis, Donovan, Hoots, PUMP J. 7 (2024) | **Abstract only** (journal site returns 403, no archived PDF). It is a different rule set. |
| **CRIM** (Column-Row Impartial Merge: delete any row or column of a Young diagram) | Bašić, Gottlieb, Krnc, *CRIM: A Natural Game on Integer Partitions*, arXiv:2606.16828v1 (15 June 2026), read (`src/2606.16828.pdf`) | **Same game on Ferrers shapes. U_n is the staircase S_n.** |

Prior results that settle the target:

1. **Conjecture 1 of Curran–Locke–Low is Proposition 15 of Bašić–Gottlieb–Krnc**: "The staircase S_n is in P if
   and only if n is even", proved from their Theorem 1 (OAE-partitions are P-positions; a pairing strategy).
   Neither paper cites the other. Curran–Locke–Low's Theorems 13–16 (strong partitions) are also special cases
   of the rule in Section 2 (checked by hand for the even-k case).
2. **The full P/N classification (Theorem A below) is already proved and kernel-checked.** Bašić–Gottlieb–Krnc
   left "every P-position has even rank" open as their Conjecture 1. Left to Solve lists it as solved
   (`lefttosolve.com/p/arxiv-2606.16828`: proved 2026-11-28 by Denyven's agent, pull request 17107 of
   lefttosolve2/open-math-agents; a shorter proof by Cameron-Lyons later). The proof file is in this
   workspace at `open-math-agents/proofs/arxiv-2606.16828.lean` (1262 lines). Its lemma `q5` states: a word is a
   P-position iff its length is even and `score = min(#pairs, p + q)` is even, with `p`, `q` the same
   peel counts as below. That is exactly Theorem A.
   I re-checked that file here: statement and proof concatenated into
   `upstream-check/Combined_arxiv_2606_16828.lean`, compiled with the local Mathlib, exit 0, and
   `'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]` (log: `upstream-check/combined.log`;
   the one `sorry` warning is the statement stub `main`, which `OMA.solution` does not use).
3. Partial results in between: Mehat, Zenodo 10.5281/zenodo.22070744 (P-positions for at most six parts, Lean);
   Ma–Zhang, Zenodo 10.5281/zenodo.24406584 (four parts); DannyExperiments, Zenodo 10.5281/zenodo.24641853
   (Grundy values for at most four rows). Earlier survey notes (not published) list more Zenodo deposits on CRIM Conjectures 2–5.

Still open as far as these sources show (not searched in depth): the Grundy values. Gr(U_n) for odd n is
1, 1, 1, 2, 2, ... (2 for n = 7..19 by an earlier survey computation); Bašić–Gottlieb–Krnc Conjecture 4 says 2 for all
odd n ≥ 7. Those notes list Zenodo deposits against their Conjectures 2–5, which I did not read.

Not checked: GitHub (off limits), so formal-conjectures issue 9843 and the pull requests themselves were not
read; OpenAlex and Semantic Scholar citing-work lookups (both rate limited). Queries: `queries.log`.

## 2. The rediscovered result

**Word model (confirmed).** Order the lines of U_n as r_1 c_1 r_2 c_2 ... r_n c_n. Row r_i has a 1 in column c_j
iff i ≤ j iff r_i stands before c_j. A set of surviving lines is a word over {r, c}; a row is zero iff no c
follows it, a column is zero iff no r precedes it. So a position is a word that is empty or starts with r and
ends with c, and a move deletes one letter and then strips leading c's and trailing r's. U_n = (rc)^n.
Every Ferrers shape arises this way (r-runs are multiplicities of equal parts, c-runs are gaps between
distinct part sizes), and the word length is (number of parts) + (largest part), so "even length" is "even rank".

Write a word by its run lengths (a_1, ..., a_{2k}) (r-run, c-run, ..., k pairs). Let
p = the largest number such that pairs 1..p are all (1, odd), q = the largest number such that the last q pairs
are all (odd, 1), and score = min(p + q, k).

**Theorem A.** A word is a P-position iff its length is even and its score is even.

**Corollary (Curran–Locke–Low Conjecture 1).** For (rc)^n: p = q = k = n, score n, length 2n. So U_n is a
P-position, i.e. Gr(U_n) = 0, iff n is even.

### Proof of Theorem A (argued on paper by me; see Section 3 for what is machine-checked)

Induction on length. A deletion that does not remove the whole first run or the whole last run changes the
length by exactly 1. Deleting the first run (a_1 = 1) also strips run 2 and leaves pairs 2..k; call this a
*left peel* when a_2 is odd (then the length parity is kept). Right peel likewise.

**Lemma 1.** From an even word, the options of even length are exactly its peels (at most two).

**Lemma 2.** For an even word with p ≥ 1, the left peel has score exactly score − 1; same on the right.
Also score = 0 iff no peel exists.
*Proof.* The peeled word has k − 1 pairs, p − 1 left pairs and min(q, k − 1) right pairs. If p + q ≤ k then
q ≤ k − 1 and the new score is p + q − 1. If p + q > k the new score is k − 1. ∎

**Lemma 3.** Every odd word has an option of even length and even score.
*Proof.* In an odd word p + q ≤ k − 1: if the chains met, every run would be odd and the length even. Put
s = p + q and let the middle block M be pairs p+1..k−q: m = k − s ≥ 1 pairs (b_1, b_2), ..., odd total length,
first pair not (1, odd), last pair not (odd, 1). L and R denote the two chains.

*m = 1, M = (x, y), x + y odd.*
- s even, x = 1 (so y even): delete that r. If p = 0 the block is stripped and R remains, score q = s.
  If p ≥ 1 the pair before it becomes (1, a_{2p} + y), still (1, odd); now k' = s and p' + q' ≥ s, score s.
  The case y = 1 is the mirror image.
- s even, x, y ≥ 2: one of them is ≥ 3; reduce it. No pair becomes peelable, score s.
- s odd, x = 1: reduce y. The pair becomes (1, odd), so p' + q' ≥ s + 1 = k, score s + 1. Mirror for y = 1.
- s odd, x = 2 (so y odd): reduce x to get (1, odd), score s + 1. Mirror for y = 2.
- s odd, x, y ≥ 3: p ≥ 1 or q ≥ 1; say p ≥ 1. If a_{2p} ≥ 3 reduce it: pair p becomes (1, even), score s − 1.
  If a_{2p} = 1 delete it: pairs p, p+1 merge to (1 + x, y), not peelable on either side (y ≥ 3), score s − 1.

*m ≥ 2.* The last pair of M is never touched below unless stated, so q' = q.
- s odd, p ≥ 1 (else mirror): reduce a_{2p} if it is ≥ 3, else delete it. Pair p becomes (1, even), or merges
  with (b_1, b_2) into (1 + b_1, b_2), which is not (1, odd) and is not the last pair of M. So p' = p − 1,
  k' ≥ k − 1 ≥ s, score s − 1.
- s even, b_1 ≥ 3: reduce b_1. s even, b_1 = 2, b_2 even: reduce b_1, giving (1, even).
  s even, b_1 = 2, b_2 odd ≥ 3: reduce b_2, giving (2, even). In all three p' = p, score s.
- s even, (b_1, b_2) = (2, 1): delete b_2. The first two pairs of M merge into (2 + b_3, b_4); this is not
  (1, odd), and if m = 2 it is not (odd, 1) because (b_3, b_4) was not. p' = p, q' = q, k' = k − 1 ≥ s + 1, score s.
- s even, b_1 = 1, b_2 even: let j be the number of leading (1, odd) pairs of the sequence
  "pairs 2..m of M, then R". Deleting b_1 gives p' = p + j, k' = k − 1 (for p = 0 the pair is stripped; for
  p ≥ 1, pair p becomes (1, a_{2p} + b_2), still (1, odd)). Reducing b_2 gives p' = p + 1 + j, k' = k. With
  t = p + j + q the two scores are min(t, k − 1) and min(t + 1, k): consecutive integers. Take the even one. ∎

*Theorem A.* Odd word: by Lemma 3 it has an option that is P by induction, so it is N. Even word: its
odd-length options are N by induction, and by Lemmas 1 and 2 its even-length options are its peels, with
score − 1. If the score is even, no option is P. If the score is odd, it is ≥ 1, a peel exists and is P. ∎

## 3. What is checked, and how

| Claim | Status |
|---|---|
| Theorem A (word game) | Kernel-checked in the upstream Lean file (lemma `q5`, by Denyven's agent, not by me); I re-ran the kernel check here. My own proof above is argued on paper only. |
| "Every P-position of CRIM has even rank" for partitions as multisets (`OMA.S_arxiv_2606_16828.main`) | Kernel-checked upstream (`OMA.solution`), re-run here, axioms [propext, Classical.choice, Quot.sound]. |
| Gr(U_n) = 0 for even n, as a statement about matrices | On paper: Bašić–Gottlieb–Krnc Prop. 15; and Theorem A plus the word model. **Not** stated in Lean anywhere I found. |
| Theorem A against brute force | `check_rule.py 22`: all 2,097,151 stripped words of length ≤ 22, 0 mismatches. |
| The moves of Lemma 3 and the claim of Lemma 2 | `check_strategy.py 24`: 2,796,202 odd words of length ≤ 24 (the chosen move always lands on even length, even score), 5,592,405 even words. A deliberately wrong move is rejected. |
| Word model = matrix game | `check_matrix.py 8`: all 38,828 reduced submatrices of U_n, n ≤ 8, played as matrices, 0 mismatches with the rule. |
| Examples in arXiv:2606.16828 Section 5 ([4,1], [4,4,4,1], [3,1,1], [3], [4,3], [5^5,3^7,1^7], [7^5,5^7,3^7]) | Agree with the rule (by hand). |

## 4. Reproduce

```sh
cd research/boolean-matrix-nim-crim
python3 check_rule.py 22        # about 9 s
python3 check_strategy.py 24    # about 9 s
python3 check_matrix.py 8       # under 1 s
cd $FC   # a Formal Conjectures checkout with its Mathlib cache
PATH=$HOME/.elan/bin:$PATH lake env lean \
  /path/to/Combined_arxiv_2606_16828.lean   # statement + proofs/arxiv-2606.16828.lean of open-math-agents, concatenated (not included here)
```
