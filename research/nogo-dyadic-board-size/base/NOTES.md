# Work log (UTC, 2026-12-20)

11:59 — Read item 4, the cited GONC6 survey B12 on p. 75 and the rules and
reachability argument of arXiv:2611.33127v1. B12 asks about a uniform bound.
The shortlist sets the smaller target of 16. Only the scout Markdown files
are here. Its two boards are unverified leads. Plan to verify the square and
look for an extensible construction using liberty constraints. Confirmed
systemd user scopes work and the specified Lean toolchain file is present.

12:04 — Explored independent-set placement on colored paths, then rooted
trees. Alternating paths heated up, and some small branching candidates
stopped halving after a few steps. A tree extension with one Right leaf per
three Left spine vertices looks extensible. Write T = A-B-C with Right
leaf E at B (ABC Left), D a Right separator. The candidate is (TD)^n.
Working out an induction with both end vertices optionally removed and
auxiliary fragments ending D-A. Need a physical realization and an
independent check. No general claim yet.

12:05 — Candidate physical strip of width 6n and six rows. Bottom single
stones serve as private colour gates. The O between consecutive Left points
within a triple enforces a conflict. The centre relies on vacant E and the
outer Left points (except the first) on adjacent D, so opposing moves
conflict too. A frozen corner keeps the X background alive. For odd n≥3
padding by monochromatic columns above should give a balanced square.
Candidate proof needs checks of all end cases, including a dangling D
without a tile left on its side.

12:08 — generate.py (bit sets, winning play in a difference) and check.py
(reverse flood from liberties, recursive order) agree on 7/16 for n=3 and
15/16 on the scout square. The first setup test caught the scout square's
unequal counts. Its alternating history must start O when colors are as
printed. Fixed generator to choose the majority first and replay every
placement. chain is balanced, starts X. Both passed the negative tests.
Plan to kernel-check the 4x4 in Lean, and check the n=3 physical graph
correspondence over all its followers in addition to the direct strategies.

12:12 — Lean 4.33.1 accepted a kernel computation and a soundness lemma for
the 4x4, printing only propext and Quot.sound for the witness. Changing
the comparison to 7/8 fails. Found a two-column join for opposite panels
and a cap/padding arrangement for squares, giving candidates for every
dyadic. graph_check.py reconstructs conflicts, checks every maximal
compatible set and evaluates components independently. Confirmed all 39
maxima in the 18x18, all 429 in the 33x33, and component values 7/16 and
-6/16 for the latter. This checks the graph on all followers by heredity
without having to traverse every move sequence. Current best result is
an apparent full answer, writing the detailed order induction now.

12:21 — Wrote the proof, including the estimates modulo infinitesimal
differences, simultaneous induction, isolated bottom gates, two-column
gaps, cap row and balancing inequalities. Result now proves every dyadic
on a balanced square subject to final review. Next rerun literature and
public-claim checks and audit correspondence with the programs.

12:25 — Prior-work rerun in PRIOR.md. Found no earlier solution.
OpenAlex list queries and Semantic Scholar rate-limited, OEIS direct
queries blocked, so also used DataCite, OpenCitations and streamed OEIS
names. Reread the induction. Clarified H with one M-ended block by
defining it as an extension of G(f,F), removing ambiguity. The initial
exploratory path script labeled the colors backwards. Corrected the sign
for reproducible path experiments. Neither proof nor checks use those
path estimates.

12:31 — Regeneration matched byte for byte. Both independent checkers
and all mutation tests passed, including Lean's negative comparison.
The LL-tail variant also admits an induction (search/tail.md). In final
review I caught a description error in the grid proof. The two O stones
between moves in row 4 each have another O immediately beneath, hence
they form vertical pairs. The liberty pairs and the boards are unchanged.
Corrected the group descriptions in Section 3.

12:32 — Final rerun of sh verify.sh passed after review. Checked document
links and file sizes. Delivering the paper proof for all dyadics, the
independent 4x4, 18x18 and 33x33 checks and the 4x4 Lean theorem. No
unresolved step in the denominator argument known to me. No priority
claim. The infinite proof has not been formalized.
