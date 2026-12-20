# Adversarial audit: s(e) = Theta(sqrt e) for unit dyadics in NoGo

Auditor: Opus (referee pass), 2026-12-20. Scope: RESULT.md, proof.md, construct.py (used only to print
boards), cert/*.json, and the folder's check.py, replay.py, tests.py and Lean (run, not trusted). Everything in
this directory (`engine.py`, `graphcheck.py`, `cgt.py`, `pn.py`, `descent.py`, `mutate.py`, `balance.py`,
`solve_small.py`) is my own code. It does not import check.py or replay.py.

## Verdict: SOUND (minor gaps of exposition only)

I could not break it. The lower-bound CGT argument is correct. Every board I examined has exactly the claimed
value, is legal and balanced, and is reachable by Black-first alternation. The building blocks compose as a true
disjunctive sum, and the conflict structure is exactly H + (-P_{e-1}) with no hidden higher-order constraints.

## 1. Lower bound: line-by-line

* **Order characterisation.** `G >= H` iff (no G^R <= H) and (no H^L >= G). This is the standard definition. Correct.
* **Descent lemma** (G >= u_{i+1}, G not>= u_i implies some proper follower = u_i). I checked every step:
  - `G not>= u_i` has two possible witnesses: some G^R <= u_i, or u_i^L = 0 >= G. The second is impossible
    because G >= u_{i+1} > 0. So there is a T = G^R <= u_i, and T is a **proper** follower.
  - G >= u_{i+1} forbids G^R <= u_{i+1}, so T not<= u_{i+1}. If T >= u_i then T = u_i, and we are done.
  - Otherwise T not<= u_{i+1} also has two possible witnesses: u_{i+1}^R = u_i <= T, which is excluded in this
    branch, or some T^L = Z >= u_{i+1}. And T <= u_i forbids T^L >= u_i, so Z not>= u_i. Z meets the hypothesis
    again and lies two moves deeper. Finiteness ends the descent.
  - This answers the "canonical form vs. actual follower" worry. The lemma gives an actual follower that is
    **equal** to u_i, not merely canonically related to it. The lemma does not need intermediate followers to be
    numbers, and none of the steps uses canonical forms of G.
  - **Empirical check:** `descent.py` built 200k random non-canonical games. Of these, 3,686 met the hypothesis
    for i = 0, 1 or 2, and 0 violated the lemma.
  - Equality G = u_{i+1} gives G not>= u_i because u_{i+1} < u_i. Correct.
* **Counting.** Each follower step is at least one placement, and NoGo never removes stones, so each step
  removes at least one vacancy. That gives e steps from u_e to a position equal to 1. Then:
  - A position equal to 1 is not <= 0, so it has a Left option. That is one more placement.
  - The placed stone's group needs a liberty, so at least one vacancy remains.
  - In total, vacancies >= e+2.
  - The empty board is color-symmetric, so it equals 0. A balanced board with value 2^-e therefore has at least
    2 stones, which gives s^2 >= e+4. Correct.
* **Lean.** `vacancy_bound`, `area_bound` and `reachable` compile with only the standard axioms. I checked the
  definitions:
  - `Legal` (every color-closed monochrome set touches a vacancy) and `Move` match the NoGo rules.
  - `Loses` matches the target game -u_k. Left goes to -u_{k-1}; Right goes to 0.
  - `Exact` means Loses for both starters, which is G - u_e = 0.
  - The theorem statements match the claim.

## 2. Upper bound: independent verification

**Own NoGo engine (`engine.py`).** Legality is decided by union-find over the original groups plus the added
stones. Every merged component must touch an empty point. This is literal NoGo with no abstraction.

**(a) Exact game value on the literal board, without the graph lemma** (`solve_small.py`). I compute
the outcome of G - u_e from both starters by memoised search on the real board:

| e | side | vacancies | states | G - u_e |
|---:|---:|---:|---:|---|
| 0 | 4 | 2 | 6 | 0 (P-position) |
| 1 | 21 | 5 | 17 | 0 |
| 2 | 28 | 10 | 157 | 0 |
| 3 | 31 | 15 | 1,203 | 0 |
| 4 | 34 | 20 | 10,203 | 0 |
| 5 (first right turn) | 35 | 25 | 83,607 | 0 |
| 6 | 38 | 30 | 782,882 | 0 |

**Sanity check.** For e = 1..4 the same engine finds G - u_{e-1} < 0 and G - u_{e+1} > 0. So the zero test
discriminates.

**(b) Rigorous conflict-graph extraction** (`graphcheck.py`), with an argument different from check.py's.
1. Points that are singly illegal for both colors are dead forever, by heredity. Groups touching such points are
   permanently live.
2. For each color I enumerate **every** connected set C of non-live groups and c-playable points that:
   - is closed under same-color adjacency, and
   - has a boundary that is entirely opponent-playable.

   These are exactly the components that could ever die.
3. For each such C, I assert that F(C) is illegal and contains an illegal colored pair. Hence a set of additions
   is legal iff it contains no illegal pair. So the board **is** the colored independent-set game on the pair
   graph, and its components add disjunctively.
4. I then compared the graph, up to colored-tree isomorphism (AHU encoding), with H + (-P_{e-1}).

**Result:** a match, with no two-color points, for every e = 0..140 and for e = 200, 257, 300, 500, 777
and 1024 (the saved cert; e = 2000 was stopped for time before finishing). These cover:
* r up to about 35,
* short final runs ending on both sides,
* left and right turns,
* both parities of delta.

**(c) The checker does not pass vacuously** (`mutate.py`). I made 300 random local stone swaps near
vacancies of the e = 2..4 boards. Each mutant was solved exactly and compared with the graph checker:

| Outcome | Count |
|---|---:|
| Graph matched and value 0 | 23 |
| Graph differed and value nonzero | 55 |
| Rejected for higher-order conflicts | 56 |
| Illegal | 166 |
| **Graph matched but value nonzero** | **0** |

**(d) Imported chain lemma** (`pn.py`, own canonical-form CGT). P_n = 1/2 - 2^-(n+1) holds exactly for
n = 0..12. For example, P_1 = {0|{0|1}} = 1/4.

H = {-1, 0 | 1}. Its value 1/2 is implied by (a): the e = 1 board is H alone, and it solves to exactly 1/2.

**(e) Legality, balance, reachability and size bound** (`balance.py`):
* **Every e = 0..140 and the large samples:**
  - The initial board is legal.
  - X equals O.
  - The side lies within both ceil(sqrt(e+4)) and the claimed upper bound.
* **Every board with side <= 110:**
  - An explicit Black-first alternating replay (row-major within each color) is legal at every step.
  - I check this with my own flood-fill test.
  - For larger boards, reachability follows from heredity, which I re-derived and which Lean proves as `reachable`.
* **e = 2..300,000:**
  - The layout arithmetic holds: k >= 2, 8k+7 <= s, 8+6r < s, (r-1)k < n <= rk, integral L in [0, ps], and
    s <= ceil(sqrt(53n)) + 21.
  - `Packing.fit` proves this for all n in Lean.

**Their checkers.** I ran check.py, replay.py and tests.py under `MemoryMax=6G`, and all pass
(`their_verify.log`):
* replay reports 19,919 direct comparisons and exact value 1/32;
* the tests reject all 6 damaged inputs.

Lean 4.33.1 compiles Lower.lean and Packing.lean with `-DwarningAsError=true`. There is no sorry and the only
axioms are propext, Classical.choice and Quot.sound (`lean.log`).

## Issues

| # | Location | Severity | Issue |
|---|---|---|---|
| 1 | proof.md §3-4 | Minor (exposition) | The geometric lemma (tiles, turns, background paths and frozen corners realise exactly the graph) is prose only. It is convincing, and I verified it rigorously on every e <= 140 and samples up to 1024. Because the construction is periodic, every local configuration (both turn types, a short final run on either side, an F next to a turn column, padding of both parities) appears in that range. Still, the theorem for **all** e rests on the paper argument, not on a machine check. A formal "finitely many local windows" argument would close this. |
| 2 | proof.md §2 | Minor (dependency) | P_n = 1/2 - 2^-(n+1) for all n is imported from base/ (audited SOUND earlier). I re-verified it for n <= 12 only. |
| 3 | verify.sh / lean.sh | Minor (repro) | Inside a `systemd-run --user --scope` the shell lacks `~/.elan/bin` on PATH, so `lean: not found` (rc 127). The one-command "full run passed" claim depends on the caller's PATH. Fixed locally by passing PATH; then both Lean files compile. |
| 4 | RESULT.md | Cosmetic | The lower bound is weak (constant 1 vs 53). The writeup is honest about this: it says the leading constant and the existence of the limit are open. |
| 5 | check.py | Cosmetic | Its "every new group contains just one added stone" argument is right, but it leans on the tests "no adjacent like-colored playable points" and "no shared friendly group". Those tests are sufficient, not necessary, so check.py would reject some valid boards. That is harmless for soundness. |

I found no error in the CGT, in the counting, in independence of components, or in legality, balance or reachability.
