# Work log, 20 December 2026 (UTC)

## 16:33–16:34
Read Friedman's November 2011 question and both live rook tables first.
They are the primary source. Item 7 has no source preprint, so I also
read the relevant arXiv paper Mertens v2, especially Theorem 1. It counts
dominating placements. The question marks and the positive-frequency
interpretation agree with the shortlist. The large tables have a stray N
under the Rooks heading. There is no probe code in this copy of scout.

Tested a fresh loop in empty-line counts. Basic rook capacity leaves
candidates. Even the two-bin upper bound for mixed squares cannot discard
(7,2,3,5) in n,b,r,c order. But k = 4 = number of active rows then
forces at least 20 single attacks against a quota of 15. For b = 1
the active rectangle has to be full. For b > 2 the high bins plus the
rooks must fit in the active rectangle. Combined these appear to exclude
all seven. Plan a general proof in Lean, a checkable short arithmetic
certificate and an independent verification. No large board search needed.

## 16:35–16:38
For b ≥ 3 there is an all-size obstruction. If u,v are active line
counts, M = uc + rv ≤ 2rc implies n(r+c) ≤ 4rc ≤ (r+c)².
Since rc > 0, u ≤ c and v ≤ r. The active rectangle therefore fits at
most rc squares, but must include rc triple attacks and at least one rook.
This even allows arbitrary higher counts. A draft inequality without
positivity failed at r=c=0, fixed using the positive zero bin.

Lean 4.33.1 checks Rooks.item7 and the general lemma with only the three
permitted dependencies. OneTest compares mixed squares to singles, TwoTest
uses rectangle capacity and the equality case of projection cardinality.
The three small reductions over ordered pairs use decide +kernel. Next,
produce a separate certificate and checker for all targets and exercise it
on damaged input. The proof no longer needs the full scout sieve.

## 16:38–16:42
The arithmetic generator and independent verifier are in place. The
verifier expands all six exceptional ordered rectangles and traces rays
on actual boards, without using either the singleton inequality or the
gap equation. All checks passed. Mutations of every exclusion code, a
deleted case, a duplicate case, row deletion, trailing input, removing
or moving one rook all failed verification as intended.

Checked the illustrated 8×8 [0,2] cell too. To beat 16, the two small
possibilities up to transpose are (u,v,k)=(4,3,4),(5,2,10). The first
forces more than 20 singles when both directions are counted. The second
is a full rectangle. Its internal empty line equation is 5x+2y=18 for
the double attacks (the scout's right side 8 would not be this quota).
Neither works. Extending Lean with a uniform singleton bound and the
full-rectangle calculation. A rewrite of n inside Fin n failed because
it changed the dependent type, so I first bound by complement cardinality.

## 16:42–16:48
Lean now proves Rooks.minimum_eight, including the concrete position via
kernel reduction, and Rooks.item7 after the singleton bound refactor.
The proof in proof.md replaces even the small parameter loops by hand
inequalities. Added checks of Lean dependencies and negative kernel tests.

Reread the live November 2011 source. It still marks exactly the target
cells with question marks. Rechecked related papers, citation records,
OEIS, MathOverflow, user-specified trackers and AI catalogues. No prior
answer found. Incoming citations are incomplete because OpenAlex and
some Semantic Scholar searches were rate-limited. Direct PDF checks
found citations of Mertens in papers on kings and other graphs.
The source itself has no arXiv version trail. More detail in PRIOR.md.

## 16:49–16:51
Completed the proof, mapping, prior-work record and final documents.
The full bash verify.sh run passed, including byte comparison with the
generated certificate, the independent ray scans for both orientations
of each exception, all Python mutations, the five Lean dependency checks
and the two failed decisions on deliberately altered inputs. Checked
local documentation links and file sizes. All seven exclusions and
the adjacent minimum are settled under the stipulated rules. No
remaining conjecture from this work.
