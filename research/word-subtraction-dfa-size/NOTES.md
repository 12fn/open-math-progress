# Work log (UTC, 2026-12-19)

## 10:27

Read the v2 PDF (especially Prop. 1.2, Defs. 1.5 and 2.1, Thm. 2.9
and Problem 2.1) before opening the scout. Checked Miklós–Post's Def. 3,
Lemma 6.1 and Thm. 6.2. The suffix implementation looks sound with their
negative-index seed padded on the left. The displayed interleaving in
the preprint needs care (block lengths and index order). Will give the
seed lemma explicitly and avoid relying on their period proof.

A first independent binary construction uses the phases of (10^{n-1})*
and one move per phase, deleting i whole cycles in phase i. This
would give an lcm lower bound. A stronger idea now being checked:
use a permanent set of losing residues 0,1,4 to rule out all but
selected gate positions in each unary block. Two anchors 0,1 alone
leave reflected positions. Use three asymmetric anchors and sparse
gate differences instead. If it works, implement a serial counter
with long delays and no external seed.

## 10:33

Found a unary construction that is even exponential in total length.
Use one time step per 200 positions. Fixed offsets 0,1,4 always lose.
An annealing search (layout_search.py) supplied eight more offsets for
NOR gates. The short moves cover every other offset from an earlier
anchor within the block. The 14 gate edges have unique ordered
differences for their distinct endpoint pairs, modulo 200. Three
have delay n, so even the sum of the lengths is linear. Using a clock
from a delayed anchor avoids n separate pulse-inhibition rules.
The clock starts by itself and a serial binary adder increments on each
group of n steps. Trial play looked correct.

Lean 4.33.1 checked the finite conditions with the kernel and the full
recurrence, addition, state separation and linear size bounds
(Layout through Words). A virtual-memory cap interfered with Lean's
memory mapping, so the wrapper now uses Lean's own memory limit and
a CPU affinity mask. Remaining tasks include polynomial growth,
standalone verification, exposition, and the prior-work check.

## 10:39

Both polynomial impossibilities now pass in Lean for arbitrary real
polynomials. Also proved the exact least eventual period 200 n 2^n,
preperiod 41 and sharp unary state count 41 + 200 n 2^n (Period,
Exact, Sharp). The adjacent anchors force a period shift to preserve
the 200-block phase. The pulse forces n-block alignment and the
counter value forces divisibility by 2^n.

The two independent Python checks pass. The first attempt at a bad
wire still gave a unique residue difference, so it failed on an
unknown input instead. Replaced that test by a genuine collision,
and added a separate legal-residue wrong-delay test. Six mutations
reject for the expected reasons. For the scout route, expanding the
padded short seed into n chunks of length 4n resolves the interleaving
question. A proof by extending the rows of a small cyclic word avoids
relying on omitted edge cases in the preprint.

## 10:49

Main proof, separate complete seed proof, and negative-control tests are
written. A decisive prior-work correction: title and ID search missed
matching results. OpenAlex's incoming citations to W7225653828 found
Zixuan He's DataCite record (10.5281/zenodo.25026943), with a direct
binary argument for Problem 2.1. The Zenodo item itself gave HTTP 410.
Incoming citations to Miklós–Post found Yanbang Liang's exponential
ordinary periods. A DataCite title search turned up QingCaiA's
one-varying-move result. Its priority notes led back to the September
2026 paper and Lean source under karthiksrikumar with a 26-move
counter. Checked these statements directly. All of those unary period
theorems already imply both DFA answers. They also anticipate the
method of the 122-move construction found and formalized here before
this follow-up check. No priority claim.

## 10:54

Finalized a stronger statement for the same family. The explicit DFA
resets on letters other than a, which gives the same sharp state
count over every alphabet. Lean now verifies that reset by cancellation
of suffixes, the exact move count and both length formulas, and the
combined theorem exactSize. Rebuilt every local module against the
requested Mathlib checkout. Only the three permitted axioms occur.
Both independent Python checkers and the Python and Lean mutation
tests passed on rerun. The priority search and its access limitations
are in PRIOR.md. Neither mathematical proof needs the prior results.
