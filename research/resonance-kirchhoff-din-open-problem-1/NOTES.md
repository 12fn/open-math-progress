# Working record (UTC, 2026-12-21)

## 17:25–17:26
- Read the citation and the original MATCH paper (the supplied candidate gives no arXiv ID for Din). Checked definitions, tables, Thm 13, and the distinct questions in §§7–8. Only the two Markdown leads are present in scout/.
- Read Fowler–Myrvold–Jenkinson–Bird §7(iii) and Chou–Li–Witek Eq. (22) from the papers. Prior matching counts confirmed. Will follow up their references.
- The best approach so far is to split the three disjoint rooted ladders at the three edges of conductance 1/M. Symmetric rail differences diagonalize independently. The other modes have tridiagonal inverse A⁻¹ and the free circulation through the three joins removes a single square. Tentative formula uses the inverse trace, root entry and squared root column per arm. A direct use of the acene eigenvalue formula would miss the exceptional matching and changed conductances. Need derivation and independent checks.

## 17:29
- Derived a continuant formula. Three scalar statistics per arm from det(A+tI) and its root minor suffice. Tested formula.py on the 16 sorted positive triples of total ≤8 plus Din's four small examples. check.py independently reconstructs a honeycomb, enumerates matchings, and verifies a grounded inverse identity. All pass.
- While checking the comparison to Thm 13 I found that §7 Open Problem 1 fails at h=4. A first experiment gluing faces by cyclic indices actually made the two turns in the same direction (the face list reverses on each attachment). The coordinate checker caught the label mismatch. Fixed the embedding in the producer, checked both turn choices and the straight chain. Both values are strictly smaller than the linear value. Added certificate mutations, including changing an arm to an invalid ordering so it tests coverage specifically.
- Lean works with specific imports from FC. I plan to prove the pairwise formula by eliminating columns from the tip with fixed root potentials and closing the 3 connectors by a scalar quadratic optimum. Then give the sum over pairs. The linear-time compression can be proved independently on paper.

## 17:36
- Lean now proves Star.starphene for arbitrary natural arms with the edge-cover constraints, uniform frequencies and variational effective resistance. The compressed expression is a separate paper derivation. The 4-ring certificates also pass Lean kernel evaluation. Reducing Lean to two jobs resolved a thread allocation failure under the memory cap.
- The trivalent face connects three large components through reciprocal probabilities of order (a+1)(b+1)(c+1). A general face calculation gives an upper bound via a sum of triple products of straight segment lengths. Investigating stability to settle the maximum for sufficiently large size. An O(h^4) error in the index alone cannot distinguish one extra off-arm ring, or a one-unit imbalance. Need a second bound near a dominating junction and continuity of smaller terms in the formula.

## 17:42
- Full draft proof.md gives the closed 2-by-2 product and the formal pair-sum version. Derived and proved a six-state product over a general cell tree (general.md). In that derivation the retained terminal must follow the four local interiors to avoid a singleton minor sign error. general.py agrees with the independent certificates on both cell orders.
- maximum.md now has a paper proof of the eventual maximum. Use rooted matching ratios, route a comparison flow across the cell path, and concentrate a sum of segment products. A uniform O(h^4) error was too large. Reusing a single rail through each straight run and estimating the few remaining cells resolves off-arm perturbations. Scaling out the path weights, eliminating odd positions, and squeezing root energies gives the continuity needed for near-balanced rounding. No effective threshold obtained.
- A fresh prior-art audit, proof review and evidence log are next.

## 17:47
- Rechecked arXiv, citation metadata and problem databases. No resolution located. Direct OpenAlex citing-work list was rate-limited but the article record and three other citation indices were accessible. Found armchair-mathematics under incrediblecrab and reviewed the public index, results and arXiv sweeps pages. Collected read-only query URLs and paper checksums in audit/.
- Expanded positive regression range through total 12. 53 triples, 70 distinct balancing moves and 95 single-arm extensions passed the independent verifier. Evidence of strict increase under both moves. Matching count alone fails even at fixed total (1,5,5 vs 2,2,7). No proof of global move signs. The six-state implementation agrees in both input orders. Added a Lean negative check with an off-by-one scale, rejected by kernel decision.

## 17:51
- Completed review of the cell-tree sign convention, variational normalization, maximum proof, links and formal mapping. Streamed the rail terms in formula.py so only a bounded number of running scalars is needed.
- The complete offline workflow passed again from a clean build. Saved output in audit/check.log. All regenerated certificate files matched, both root orders passed, seven Python mutations and a separate bad Lean scale were rejected. Star.starphene uses exactly the allowed three axioms. Removed temporary paper copies and local build products. See README.md for scope and limits.
