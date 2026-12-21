# Research log (UTC, 21 December 2026)

## 14:26

Started at 14:25. Read arXiv 2401.14914v1, especially Model pp. 3–4,
Theorem 3, discussion p. 10 and the weighted construction. Cross-checked
the PLOS discussion. Target is the local one-graph existence question in
scout/CANDIDATE.md. The paper suggests a direction, not this precise
quantified open problem. The only other scout file here is REJECTED.md.
No probes or referenced NOTES.md were in the copy. No scipy in the local
interpreter. Plan to solve the *forward* quadratic potential equations with
a custom solver and give strict slack to every disagreement, so that a
direct drift comparison covers a whole interval. No result yet.

## 14:31

Independent C++ conjugate gradient on the reversible product Dirichlet
form gives positive estimated slopes relative to baseline on the scout's
102 and 128 vertex examples. A short search (explore.py generating C++)
tried replacing the central leaf with chords or longer attachments and
varying the terminal cycle. It did not find a smaller witness, and does
not prove a minimum. Large uniform slack 1e-6 in the 128 case used almost
all the dB margin. Used 5e-9 and scale 10^10 instead. Standalone exact
Python verification and black-box corruptions now pass. Main result
obtained, including 0 < r-1 <= 1/330000 via the row sum bound 65.
Model.lean proves a finite-horizon harmonic comparison lemma. Working
toward a kernel proof of local existence.

## 14:41

Moran.simultaneous compiled, including both full 128 by 128 checks with
decide +kernel and only the three allowed axioms. Finite checks now
import Init separately to keep memory use modest. A first pass at prior
work found no earlier settlement. The arXiv listing only showed v1.
OpenAlex was rate limited, so checked the Semantic Scholar and Europe
PMC citation lists. Recent Zenodo dB work by Correia uses clique-ended
paths, but I found no simultaneous conclusion in the paper. Next try to
include the explicit endpoint in Lean too. Binary states imply the
extra rate times (parent bit minus target bit) is termwise nonnegative,
even for dB, simplifying the estimate.

## 14:47

Moran.interval compiled with the explicit endpoint and the three allowed
axioms. A clean rebuild succeeded, as did real kernel rejection tests on
two altered tables. A first mutation script had a Lean indentation error,
caught by its diagnostic check and fixed. The optional slope survey covers
lengths 0 through 120 plus five longer examples with the leaf and six
controls without it. The first verification attempt outran file generation
and rejected an incomplete file. Reverification on complete files passed.
Increased precision at lengths 103 and 104 since the first enclosures
overlapped there. The standalone decoded survey test and its mutation
passed. The sign threshold in the sampled family is length 47. Developing
a meeting-time reduction for the still unproved continuation to all lengths.

## 14:54

Final survey expanded to every no-leaf length 0 through 120, yielding
247 variants in all. Strict integer residuals give the outward-rounded
transcript and all comparisons reported in proof.md. The archived
certificate passed independent decompression/checking and the survey
mutation failed on the intended inequality. Both principal mutation
tests passed again. Final clean Lean rebuild added a separate adjacency
and degree theorem (Moran.layout). All three reported theorems use
only propext, Classical.choice and Quot.sound. The arm-length sign
reduction in proof.md is complete but gives no control of the three
exceptional remeeting quantities uniform in length. Recorded remaining
questions, exact evidence, prior searches and dependencies separately.
