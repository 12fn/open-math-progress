# Knight-free chessboards: two of Chatham's open problems, for every board size

**In plain English.** Fill an m × n chessboard with as many pieces as possible, using no knights, so that no piece attacks another. Doug Chatham found the maximum number. Chatham then asked how many different fillings reach it, how many of those use something other than pawns, and what the maximum becomes if all pawns must have the same colour. We give exact formulas for all three, for every board size. With one pawn colour the answer is simple: fill every other row, or every other column, whichever holds more. That part was already known when there are no rooks.

> **Checking status (22 December 2026):** paper proofs written by an AI agent. **Not checked in Lean.** A blind AI referee found the proofs sound and confirmed the counts with its own programs on 812 boards. That referee was a separate session of the same AI model as the author. A second AI referee, from a different model family, worked without opening the first referee's report and wrote its own programs before opening ours. It found the mathematics sound, and its counts agree on 176 boards. **No human expert has reviewed it.**

> **Prior-work audit (22 December 2026): partly known.** Chatham already settled many sizes, and the one-colour maximum without rooks is a theorem of Jha and Klavžar. The remaining totals, the remaining non-pawn counts and the short extension to rooks were not found elsewhere. The search of citing papers is incomplete, because OpenAlex refused the queries.

**Source.** D. Chatham, "How many mutually non-attacking, non-knight pieces can we place on an m × n chessboard?", *Recreational Mathematics Magazine* 13(22) (2026) 21–30, [DOI 10.2478/rmm-2026-0002](https://doi.org/10.2478/rmm-2026-0002), §5, items 2 and 3. Our folder [chatham-full-capacity](../chatham-full-capacity/README.md) treats item 1, where knights are allowed.

> 2\. As mentioned in Section 4, given that the knight-free capacity of an m × n board is c, how many ways are there to place c pieces on the board so that no piece attacks another? Also, how many of those arrangements include pieces other than pawns?
>
> 3\. What is the maximum number of mutually non-attacking (non-knight) pieces if the pawns are all the same color?

**Conventions.** The board has m rows and n columns and is fixed, so reflections count separately. The six labels are white pawn, black pawn, bishop, rook, queen and king. Attacks ignore piece colour and blocking. White pawns attack one row up, black pawns one row down.

## Exact statement

**Item 3.** For all m, n ≥ 1 the maximum with one pawn colour is

```math
\max\bigl(n\lceil m/2\rceil,\; m\lceil n/2\rceil\bigr).
```

**Item 2.** Let C be the maximum number of pieces, A the number of arrangements reaching it, and N the number of those containing a non-pawn. Write m = 3a + r with 0 ≤ r ≤ 2, k = 2a + r and b = ⌊n/2⌋.

- **Thin boards.** (C, A, N) = (1, 6, 4) on one square, (s, 3^s, 3^s − 2^s) on a line of s ≥ 2 squares, and (2n, 1, 0) for m = 2, n ≥ 2.
- **Odd n ≥ 3, m ≥ 3.** Every optimal piece is a pawn, so N = 0. For m = 3, C = 2n + 1 and A = 2·4^(b+1). For m ≥ 4, C = kn + 2 − r and

```math
A=\sum_d M_m(d)\,2^{(b+1)(m-2-3d)},
```

  summed over 0 ≤ d ≤ ⌊(m−2)/3⌋ when n = 3, and with the single term d = m − 2a − 2 when n ≥ 5. Here M_m(d) counts the d-element subsets of {3, …, m−2} without 4 or m−3 and with no two elements differing by 2 or 4. PROOF.md gives it in binomial coefficients.
- **Even n, m ≥ 3.** C = kn, A = (P + E)² and N = A − P², with P and E as follows.

| r | P | E when n = 2 | E when n ≥ 4 |
|---|---|---|---|
| 2 | 1 | 0 | 0 |
| 1 | (ab + 1)·2^b | a + 1 | 0 |
| 0 | formula (1) in [PROOF.md](PROOF.md) | 5a(a + 1)/2 | 4 if a = 1 or b = 2, otherwise 0 |

**Example, seven rows.**

| Width n | Pieces | Arrangements | With a non-pawn |
|---|---|---|---|
| 1 | 7 | 2,187 | 2,059 |
| 2 | 10 | 81 | 45 |
| 3 | 16 | 1,056 | 0 |
| even n ≥ 4 | 5n | (n + 1)²·2^n | 0 |
| odd n ≥ 5 | 5n + 1 | 2·4^((n+1)/2) | 0 |

## What was already known

For item 2, all of the following is [Chatham's](https://reference-global.com/download/article/10.2478/rmm-2026-0002.pdf):

- the capacity C (Proposition 4 for m ≥ 3 and n ≥ 2, §4 for thinner boards);
- the total number of arrangements on boards with one row, one column or two rows (§4), and on boards with 2 to 8 rows and columns, by computer (Table 1);
- uniqueness when n is even and m ≡ 2 (mod 3) (Proposition 5);
- the totals for boards with 3, 4 or 6 rows and any odd number of columns from 3 up (Propositions 6–8);
- two families of arrangements on seven rows (Proposition 9).

Proposition 9 prints 8b + 4 pieces for width 2b + 1. Its constructions actually have 10b + 6, which agrees with Chatham's Proposition 4. We count at that capacity.

For item 3, the maximum **without rooks** is known. Kings, queens and bishops can be replaced by pawns, and pawns of one colour are then an independent set in the direct product of two paths. That independence number is in P. K. Jha and S. Klavžar, "Independence in direct-product graphs", *Ars Combinatoria* 50 (1998) 53–63, Zbl 0963.05069. For G and H each a path or a cycle, they show α(G × H) = max{α(G)|H|, α(H)|G|}. This is Theorem 3.3 in the [authors' preprint](https://users.fmf.uni-lj.si/klavzar/preprints/JhaIndep.pdf). We used the preprint, not the journal version, so the number may differ there.

**Not found elsewhere:** for item 2, the totals for the remaining board sizes and the number of arrangements containing a non-pawn, except where Chatham's Propositions 5–8 already force all pawns (even n with m ≡ 2 mod 3; odd n with m = 3, 4, 6). On a single line the non-pawn count is not new either, since it is Chatham's total minus the all-pawn fillings. For item 3, a short extension of the theorem of Jha and Klavžar: allowing rooks does not raise the maximum. We claim nothing beyond these.

## Proof idea

Full proof in [PROOF.md](PROOF.md).

- **One colour.** Two neighbouring lines of length s hold at most 2⌈s/2⌉ pieces. On an odd square, two strips along adjoining edges cannot both be full.
- **Odd widths.** Every three-column strip starting in an odd column must be full. A full strip is determined by a set of missing rows, and overlapping strips share that set.
- **Even widths.** The board splits into its two square colours, and each pair of columns into zigzags. Two boundaries describe each zigzag, and each boundary can move at most once across the board. Counting those moves gives P. Bishops fit only at a few places, which gives E.

## Checks

The programs are independent tests. No step of the proof uses them.

| Check | Result |
|---|---|
| [count.py](count.py) | Evaluates the formulas, for example `python3 count.py 7 5` |
| [brute.py](brute.py) | Raw attack rules: 25 one-colour sizes and 47 two-colour sizes agree ([brute.out](brute.out)) |
| [check.py](check.py) | All 49 entries of Chatham's Table 1. Pawn-only counts for heights 1–30, widths 1–8. Totals including bishops for heights 2–15, even widths 2–14 ([check.out](check.out)) |
| [audit/raw.cpp](audit/raw.cpp) (written by the referee) | Exhaustive search from the raw rules on all 482 boards with at most 100 squares, for both questions and each pawn colour ([audit/raw.out](audit/raw.out)) |
| [audit/review.py](audit/review.py), [audit/certify.py](audit/certify.py) (referee) | Row-by-row counts on 330 further boards, up to 60 × 8 and 18 × 16 |
| [audit/structure.py](audit/structure.py), [audit/stress.py](audit/stress.py), [audit/compare.py](audit/compare.py) (referee) | Tests of individual proof steps, large random inputs, and a comparison with our programs |

**Referee fixes applied.** §1 now says that the upper bound uses a relaxation that survives transposition, although full legality does not. "Occupied" was added where only occupied centres are meant (§2.2), and the terminal blocks in §2.5 are specified by an even lower endpoint. In count.py a needlessly huge intermediate power was removed, and the option for printing totals above 4,300 digits is documented. The referee asked human reviewers to look first at the contacts across group boundaries in §2.4 and the temporary equalities in §2.5.

**Rerun.** `sh check.sh` takes under a minute on one core. It needs Python 3.10 or later and a C++17 compiler.

## Prior-work search, 22 December 2026

We searched the arXiv API, zbMATH Open, Zenodo, Semantic Scholar, OpenCitations, Crossref, MathWorld, Left to Solve and the indexed web, and a second audit added the theorem of Jha and Klavžar credited above. We found no earlier source for the parts listed as not found elsewhere. **Searches of citing papers were incomplete because OpenAlex refused the queries.** The other three citation services showed no citations of the paper, but it appeared only this year. We make no claim of priority.

## What is open

- The number of optimal arrangements when knights are allowed.
- Counts up to reflection of the board.
- A Lean formalisation.

## Use of AI

The results, proofs and programs were produced by an OpenAI GPT agent. A second session of the same model was the first referee. It refereed them blind and wrote the programs in `audit/`. The second referee was a separate Anthropic Claude agent. Another Claude agent applied the referees' fixes, adjusted file paths in the programs, reran everything and wrote this page.
