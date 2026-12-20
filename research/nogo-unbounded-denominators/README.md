# NoGo denominators are unbounded

> **Checking status (20 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex), attacked by an independent AI referee from a different vendor (Anthropic Claude) that wrote its own code, and audited for prior work on the web. Not checked by any human.
>
> **Second-machine check (20 December 2026):** **CONFIRMED for the explicit boards; the general theorem by reading only.** An independent engine on whole boards (no splitting) gives exactly 15/16 (4×4), 7/16 (18×18) and 1/16 (33×33), and rejects values 1/64 higher or lower. The placement orders are legal and alternate, and the 33×33 board has 531 stones of each colour. Panels of 1–5 blocks rebuilt from the text give 1/4, 3/8, 7/16, 15/32 and 31/64. The induction, lattice check and joining step were read with no gap found. The 4×4 Lean proof was not rebuilt. Prior work was not re-audited there.

**Prior work and verification (20 December 2026).** We found no earlier answer to Nowakowski's question B12 in either direction, and no claim of the all-dyadics theorem. The integer construction and the alternating-reachability technique have precedents. An independent [Opus referee](audit-opus/AUDIT.md) wrote its own grid NoGo engine and canonical-form game-value code. Computing whole boards with no decomposition, it confirmed the values exactly: 15/16 (4×4), 7/16 (18×18) and 1/16 (33×33). Using its own region decomposition, it got exact values for many further boards up to 321×321, each with equal stone counts and a legal alternating replay from empty. The positions are constructed, not typical play. Unpublished.

**Verdict — DONE.** Every dyadic rational $p/2^e$ occurs as the exact
normal-play game value of a legal position on a finite square grid with
equal stone counts, reachable from empty by alternating play with Black
first. In particular $1/16$ itself occurs.

The audited milestone in item 4 (unpublished note) is
“Exhibit a 2D NoGo denominator of at least 16”.
The source question is Richard J. Nowakowski,
[*Unsolved problems in combinatorial games*, Games of No Chance 6,
B12, printed p. 75](https://library.slmath.org/books/Book71/files/GONC6-04.pdf#page=21).

> Is there a limit to the denominator of the fractions found on the two-dimensional board?

**No.** This concerns reduced numerical values over varying finite board
sizes. The [arXiv paper cited in the scout notes](https://arxiv.org/abs/2611.33127)
is the separate grid complexity paper. The quoted question is in the survey.

## Witnesses and trust

| Square | Exact value | Evidence | Setup |
|---|---:|---|---|
| [4×4](cert/small.json) | $15/16$ | 356 comparison entries and independent Lean kernel proof | O first, 9 placements |
| [18×18](cert/chain.json) | $7/16$ | Paper proof, 1,524 comparison entries and independent graph reconstruction with 39 maximal sets | X first, 308 placements |
| [33×33](cert/unit.json) | $1/16$ | Paper proof and independent graph reconstruction with 429 maximal sets and components worth $7/16,-6/16$ | Equal counts, X first possible |

The small square proposed in the shortlist (unpublished note) is

~~~text
XO.X
XO..
....
OXOO
~~~

X is Left (Black), O is Right (White), and dots are vacant. This small
example has one more O than X. Use either of the larger squares if Black
must start. The 18×18 and 33×33 boards are from the construction here.

[proof.md](proof.md) gives a self-contained mathematical proof.
The key chain of $n$ blocks has value $1/2-2^{-(n+1)}$ by a simultaneous
induction on the end conditions. A six-row NoGo panel implements the
chain. Joining two panels of consecutive lengths with opposite colors
realizes their difference. Repetition, color exchange and padding give
the theorem. No computation or unproved pattern is needed for this part.

**Trust level.** The 4×4 result has a kernel-checked theorem under the
explicit [Lean definitions](lean/NoGo.lean) and [faithfulness mapping](lean/faithfulness.md).
Lean 4.33.1 printed only propext and Quot.sound for NoGo.witness.
The other boards have independently reproducible exact finite checks.
The universal theorem is a paper proof, without a Lean formalization.
The programs use only integers and exact fractions for game comparisons.
Section 5 of the proof explains the file formats and why the checks suffice.

## Reproduction

Run from this directory on a host with user systemd scopes, Python 3.10+
(standard library) and the indicated Lean toolchain. The full verification
uses the saved certificates without importing the generators.

~~~sh
export FC="$HOME/lean/formal-conjectures"
sh verify.sh
~~~

For individual checks the following are the commands used by the wrapper.

~~~sh
systemd-run --user --scope -q -p MemoryMax=6G python check.py
systemd-run --user --scope -q -p MemoryMax=6G python graph_check.py
systemd-run --user --scope -q -p MemoryMax=6G python mutate.py
systemd-run --user --scope -q -p MemoryMax=6G sh lean/run.sh
systemd-run --user --scope -q -p MemoryMax=6G sh lean/mutate.sh
~~~

The two Python checkers are standalone. The first replays histories and
both inequalities by recursive game order. The second reconstructs
the full legal-set description directly from the grid and evaluates
component differences. The negative tests require rejection of altered
histories, comparisons, replies, roots, values and component claims.
The Lean mutation deliberately reports a false proposition for the 7/8
comparison. That script succeeds only on the expected rejection.

To regenerate the three JSON files, overwriting them deterministically,
and rerun all checks, use

~~~sh
systemd-run --user --scope -q -p MemoryMax=6G python generate.py
sh verify.sh
~~~

For other dyadics, the function dyadic(p,e) in [generate.py](generate.py)
returns the rows for $p/2^e$. It materializes the entire square, so
arbitrarily large input should be treated symbolically via Section 4.
The optional [search experiments](search/README.md) explain discovery.
They are unnecessary for verification.

## Scope and prior work

The [prior-work rerun](PRIOR.md) found no earlier solution in the
sources checked as of 20 December 2026. Coverage was incomplete,
including citation-index rate limits. I make no priority claim.
The argument gives no minimum board size and leaves B12's separate
nim-dimension question untouched. See also [the work log](NOTES.md),
[conjectures](CONJECTURES.md) and [assessment](ESCALATION.md).
