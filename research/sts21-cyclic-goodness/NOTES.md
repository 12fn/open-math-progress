# Work log, 20 December 2026 (UTC)

## 15:35

Read the source, Erskine–Griggs arXiv:2204.02732, especially §4 p. 8.
The question is implicit in the final paragraph. The asymptotic upper
estimate in Theorem 1.3 does not decide this order. Only three Markdown
files were supplied in scout/, so I rebuilt the computations.

A first exact Python check of the scout vector by gaps found no negative
legal block. The maximum legal gap is 14 (a window of seven points
spans six steps). I initially tested C1 from the paper. For a simpler certificate,
looking for three disjoint difference triples covering 1–10 except 7
gives a witness in natural order with starters 0,1,10 / 0,2,6 / 0,3,8
and the short orbit. The vector admits a two-case inequality, avoiding
enumeration. Current result is a hand proof of both bounds, pending
independent verification and formalization. No failed search required.

## 15:40

Both upper and lower theorems now check in Lean 4.33.1. The universal
statement quantifies over a set of three-element blocks on any point type,
and a bijection sending points to positions. A first lower proof left an
implicit argument unfolded so simplification could not recognize membership.
Giving the third point explicitly fixed it. The full clean run succeeded
with only the permitted axioms. Two separate Python checkers agree. Both
reject changes that lose strict negativity, local nonnegativity, unique
pair coverage or cyclic window avoidance. No heavy design search needed.

Prior-work audit in progress. The arXiv record still shows only v1.
Blackburn–Etzion Theorem 13 has an additive error and a large-order
hypothesis. OpenAlex reports two citations but its reverse endpoint
returns HTTP 429. Checking other indexes and direct records.

## 15:46

The paper proof, result, prior-work record, Lean definition map and
follow-up files are complete. Consolidated Lean in one source file and
reran both standalone checks, their four mutations and the kernel proof.
The Lean mutation test first reconstructs the tables from the two text
files. It then preserves the weight total and pair coverage while breaking
the two local conditions. The kernel rejected both at the targeted lines.
All final checks passed.

Semantic Scholar identified the Horsley–Ó Catháin citation. OpenAlex's
other citation is assigned to 2013 and remains unexplained. No previous
exclusion surfaced in the accessible records. Direct OEIS access failed,
so I also read relevant entries in the public export. See PRIOR_WORK.md
for the other searches and limits. Best result is the exact maximum 6,
with no symmetry assumption in the upper bound. No unresolved proof step.
