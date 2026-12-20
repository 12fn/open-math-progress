# Work log (UTC, 2026-12-20)

## 07:27

Located §4 in the shortlist. Read Adamyk et al., arXiv:1410.2353v4,
§1, §5, §8 and the reference to [15]. Checked the linked OEIS definition
and the Stanford group poster/slides. The paper poses no separate numerical
conjecture at these four lengths. The instance is the cdr-only positive
identity count. On negative endpoints the prose about pointer sides conflicts
with the formulas. Restrict to internal pointer indices and use the displayed
formulas with sign reversal, consistent with Example 5.12 and the OEIS
length-two example. No cycle filter suffices. Only markdown files are
present in scout/. No probe code is being used.

Planning two independent exact enumerations using integer masks and a
certificate with more information than a single total. Tested systemd user
scopes and located the requested Lean toolchain. No new counts verified yet.

## 07:31

Forward search uses contraction after one move, unsigned rows and sign
masks by magnitude. Backward checker uses only the identity as a seed,
undoing a move at any signed adjacency with an arbitrary distinct second
cut, without contracting anything. Both ran single threaded under ./run.
First runs took about 47 and 65 seconds. All the truth bits agree at
lengths 1 through 10. The four target totals are 216716, 3509912,
63560355, 1274757190. Kept the full temporary bit stream for testing,
with counts.txt as a small permanent stratified certificate. No failed
runs so far. Next up are corruptions and a Lean proof of the inverse
relation and the saturation argument. Kernel reduction of billions of
word states is not the intended numerical trust base.

## 07:41

Mutation run rejected a balanced histogram error, one altered truth byte
and an off-by-one final total. Added local.py, a short independent Python
check of the same-length equations, and a mutation for it. First full local
check accepted (about 4 minutes including CPU contention). A clean replay is
running.

Lean now checks the exact inverse rule, validity, termination and correctness
of arbitrary nonempty worklist batches, strict adjacency progress, and the
local equation criterion. Debugging involved integer negation lemma names,
list association, and a simplification of set difference during the termination
proof. All printed theorem dependencies are within the requested three axioms.
Planning to check the bit permutation operation too.

Priority search so far found the same OEIS cutoff and arXiv v4. The DOI
citing-works filter on OpenAlex and Semantic Scholar returned 429. Followed
OpenCitations records, individual OpenAlex records, text searches and
catalogues instead. No conflicting table found. Details to follow in
PRIOR_WORK.md.

## 07:48

Finished the formal bit permutation proof and the paper's example moves.
The sign-index argument splits toggling into addition or subtraction of
one power of two. Lean needed an explicit upper bound on the subtracted
index for rewriting. The final kernel runs are clean. Full Lean evaluation
of the numerical table was not attempted at this scale.

A fresh run matched counts.txt and truth.bin byte for byte. Both checkers
accepted all ten layers and the four corrupted certificates were rejected
at the specified checks. The replay took 7m56s, with some CPU contention.
A further GCC undefined-behavior sanitizer run (2m54s) matched both
certificates, accepted all counts in the independent counts-only mode
and emitted no diagnostics. The persistent binary is the complete truth
table (about 467 MiB). The forward and backward executables can be rebuilt
from the provided source.

Final four values unchanged. Wrote RESULT.md, proof.md, the Lean mapping,
prior-work audit, conjecture and escalation files. The only significant
search limitation for priority was incomplete public coverage, including
rate-limited citation queries. Work finished within the first half hour.
