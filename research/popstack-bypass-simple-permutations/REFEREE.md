# Referee report: proof.md (simple permutations sortable by two parallel pop stacks with a bypass)

Referee: Opus 5.5 (independent read plus independent code), 2026-12-18.
Target: `proof.md`, which claims the §9.2 conjecture of Cioni–Ferrari–Smith, arXiv:2503.08285v1.

## Verdict

**Correct.** I checked every lemma line by line and found no mathematical error and no gap that
needs new ideas. The issues below are expository. Some are small omissions that take a sentence to
fix. One point about the statement should be made explicit: the §9.2 heading in the paper says
"in series".

Independent exhaustive computation agrees with the theorem for every n ≤ 12. That is one size
beyond the requested n ≤ 11.

## 1. Statement versus the paper

* **Machine.** The paper's §8 says entries are processed left to right. PUSH_j inserts the current
  input entry into S_j. POP_j "pours the whole content of S_j into the output" (top first). BYPASS
  sends the current entry to the output. Any sequence of operations is allowed, and sortable means
  some run outputs 1 ⋯ n. proof.md §0 matches this exactly.
* **Conjecture.** The paper gives a_0 = a_1 = 1, a_2 = 2, a_n = F_{2n−5} − 1 for odd n ≥ 3, and
  a_n = F_{2n−5} for even n > 3. Its Fibonacci convention (§4) is F_0 = 0, F_1 = 1, which is A000045.
  proof.md §0 matches. Its unified form, F_{2n−5} − [n odd] for n ≥ 3, is the same statement.
* **Simple.** The paper never defines "simple". proof.md uses the standard definition: no interval
  of size 2 to n−1, so 1, 12 and 21 are simple. This is the only reading that fits the paper's
  a_2 = 2 and a_3 = 0. My simple-permutation counts reproduce A111111 for n ≤ 12.
* **Heading typo.** The paper's §9.2 heading reads "…sortable by two pop stacks in **series**".
  The conjecture's text says "in parallel", and the surrounding text refers to A374165, which is
  the parallel machine. proof.md silently takes the parallel reading. That reading is right, but
  it should say so explicitly (see issue 1).

## 2. Step-by-step assessment

| Item | Status |
|---|---|
| Lemma 1.1 (stacks hold consecutive runs; push order is decreasing) | Complete. |
| Canonical run, invariants (I1)–(I3), table of legal entries, effect of moves on the gaps | Complete. I re-derived each row. |
| (I4) (a stack is popped at the first time all smaller values are read) | Complete, though compressed. |
| **Lemma 1.2 (greedy run never stuck ⇔ sortable)** | **Complete.** The argument looks only at the stuck configuration and never simulates R step by step, which is the right way to do it. The key step says no stack of R meets both A and B: if g1 = ∅, then min B precedes max A in π, so the canonical run held min B as the top of that very stack when it processed max A. It must therefore have bypassed max A or pushed it onto that stack. This is valid. One small omission is issue 2. |
| **Theorem 2.1 (N0–N3)** | **Complete.** I checked every case: mode 2 with V ⊆ g1 or V ⊆ g0 (three subcases), mode 1 with V ⊆ H, the subcases (γ), (α) both bullets and (β) of V ⊆ G, and mode 0. In (β), A(q) ⊔ B(q) = [u, max B] forces g1 = ∅, so τ is the time at which A and B are popped together. This is correct. Small omission: issue 3. |
| Lemma 2.2 (bond table) | Complete. I re-derived the full list. Nothing is missing and nothing extra. |
| Lemma 2.3 ((N3) ⇔ ¬(S3)) | Complete. "Before B is popped" is the same as "at times t+1, …, τ", because the move at τ is an l-move. |
| Lemma 3.1 (a)–(c) (words ↔ sortable permutations) | Complete. (c) is the key technical point: it ensures that n-, d-, a- and l-moves are realised with the right gap sizes, and its induction is correct. The surjectivity step is terse but checkable (issue 5). |
| **Theorem 3.2 Part 1 (simple ⇒ w ∈ W_n)** | **Complete.** Step 2 is correct: an l″ that closes a d-started stretch violates (S3) at the time just before the d-move, where \|G\| ≥ 3. Steps 5 and 6 derive C, C°, (i) and (ii) from the bond table and (N2). |
| **Theorem 3.2 Part 2 (w ∈ W_n ⇒ simple)** | **Complete.** (L3) and (★) follow from the backward rule plus (c). I checked every adjacent pair against Lemma 2.2. The (S3) and (N2) arguments are correct. Injectivity comes from Lemma 3.1(b). |
| Exceptional family n u (ab)^j a b l″ ↔ π = k+1, 2k+1, k, 2k, …, 2, k+2, 1 | Correct. Its first n−1 entries form an interval. |
| Uniqueness of the factorisation | Correct. Only l, a, b occur inside a block. A u…l′ block is a final block exactly when the next letter is l′. |
| §4 generating-function algebra | Correct. I redid every line: e/f recursion, E, F, C, C°, U, D, 𝒯, Y, 𝒯_0, Φ, 1 − U𝒯, the assembly, the (ii) correction, the identity F_{k+2} = 3F_k − F_{k−2}, and the second closed form. |

## 3. Issues, by severity

None are serious. Items 1 and 2 are worth fixing before anyone else reads the proof. The rest are
optional polish.

1. **(Minor, about the statement.)** Add one sentence to §0 saying that the paper's §9.2 heading
   says "in series", but the conjecture's text, A374165 and the surrounding §8 all concern the
   parallel machine, which is the one proved here. Without it, a reader comparing the heading may
   think the wrong machine was treated.
2. **(Minor, Lemma 1.2.)** The parenthetical shows that A lies in a single stack of R. The proof
   then uses, without saying so, that B also lies in a single stack. This follows by the symmetric
   argument; say so. Also say explicitly that every element of R's stacks is read, which is used
   when the values in (x, min A) or (x, min B) are excluded.
3. **(Minor, Theorem 2.1.)** Mode-1 cases use (N3) with t = p − 1, which needs t ≥ 1. This holds
   because time 0 is in mode 0, so mode 1 at time p − 1 forces p ≥ 2. State it once.
4. **(Minor, (I4) and Theorem 2.1 mode 2, V ⊆ g0.)** Two claims rest on facts stated only in
   passing: g0 only shrinks while A is present, and the maximum of the current g0 changes only
   when that maximum is read. A one-line justification would help.
5. **(Minor, Lemma 3.1(b) surjectivity.)** The check "x_t is unread and lies in [1, n]" is spelled
   out for n and u but only implicit for l in mode 0. Fine as is, but the lemma is long enough that
   a reader would appreciate it.
6. **(Cosmetic.)** §0 cites "Discrete Math. 349 (2026) 114964". I could not verify this citation
   (no web access in this review); check it before circulating. The arXiv identifier and §9.2 are
   correct.
7. **(Cosmetic.)** §5 records checks only up to n ≤ 8 for the exhaustive machine. The independent
   results below go further and could be cited instead or as well.

## 4. Independent computation

All code is mine, written from the paper's definition. None of it reuses `scripts/`. It is
in `referee-code/`: `machine.c`, `check.py`, `extra.py`,
`patterns.py` and `gfcheck.py`.

**Machine (`machine.c`).** A memoised exhaustive DFS over all runs: any interleaving of PUSH1,
PUSH2, POP1, POP2 and BYPASS. It uses only two prunings, and both are trivially sound: the output
must stay a prefix of 1 ⋯ n, and no stack may hold a larger entry above a smaller one. It enumerates
all n! permutations and tests simplicity directly.

| n | sortable | simple | simple ∧ sortable | F_{2n−5} − [n odd] |
|---|---|---|---|---|
| 4 | 23 | 2 | 2 | 2 |
| 5 | 97 | 6 | 4 | 4 |
| 6 | 418 | 46 | 13 | 13 |
| 7 | 1800 | 338 | 33 | 33 |
| 8 | 7717 | 2926 | 89 | 89 |
| 9 | 32969 | 28146 | 232 | 232 |
| 10 | 140558 | 298526 | 610 | 610 |
| 11 | 598590 | 3454434 | 1596 | 1596 |
| 12 | 2547851 | 43286526 | 4181 | 4181 |

The sortable column equals the coefficients of the paper's generating function (2), A374165. The
simple column equals A111111.

**Lemmas (`check.py`, `extra.py`), each against the exhaustive machine.**

* Lemma 1.2: the canonical run (my own implementation of §1's rules) succeeds exactly on the
  exhaustively sortable permutations. 0 mismatches over all n! permutations, n ≤ 10.
* Theorem 2.1: not simple ⇔ N0 ∨ N1 ∨ N2 ∨ N3, with 0 mismatches over all sortable π, 3 ≤ n ≤ 10.
  Lemma 2.3, (N3) ⇔ ¬(S3): 0 mismatches, n ≤ 10.
* Lemma 2.2: for every adjacent pair of every sortable π (n ≤ 10), bond ⇔ the pair is in the list.
  0 mismatches.
* Lemma 3.1: w is injective, and the set of words equals the set of all well-formed (L3) words. I
  generated those words separately, by brute force over Λ^n. The backward size annotation equals
  the actual gap sizes at every time. All three hold for n ≤ 9.
* Theorem 3.2: I generated W_n directly from the grammar (Smirnov sets, blocks, tenure words, (i)
  and (ii)). It equals {w(π) : π simple and sortable} as a set, for 3 ≤ n ≤ 12. The number of
  derivations equals |W_n|, so the grammar is unambiguous.
* Exceptional family, k = 2..6: the word is n u (ab)^{k−2} a b l″, and the permutation is not
  simple.
* Mutation tests show the checks have teeth. Dropping (ii) gives |W_7| = 34 instead of 33. Dropping
  N2 from Theorem 2.1 gives 1 mismatch at n = 7, and dropping N3 gives 16.

**Generating functions (`check.py`, `gfcheck.py`).**

* Both closed forms in §0 expand to F_{2n−5} − [n odd] for 3 ≤ n < 60.
* A DP straight from the grammar's definitions, using none of §4's closed forms, gives
  |W_n| = F_{2n−5} − [n odd] for 3 ≤ n ≤ 80.

**Side check (`patterns.py`).** Not needed by the proof. The exhaustive machine-sortable set equals
Av(2341, 25314, 42513, 42531, 45213, 45231, 52314, 642135, 642153) as a set for n ≤ 8, which
confirms the paper's Proposition 8.2 in that range.
