# Checkpoint, 21 December 2026

**DONE. The general question is settled negatively.** No earlier checkpoint was present. [README.md](README.md) gives the statements and verification commands. [proof.md](proof.md) gives a self-contained proof. There is no remaining step to meet the success rule in TARGET.md.

## Route and failed approaches

* The prior-work check (unpublished note) preceded the attack. OpenAlex citation requests were rate-limited, so the citation screen also used Semantic Scholar. Some indexes had restricted or incomplete access. I found no prior settlement in the material checked.
* The proposed positive construction via normal pairs cannot extend to all full binary trees. I looked for a column with no quadratic move on its square. Restricting to zero 01 counts makes the zeros a union of descendant subtrees, so a single 10 transition cuts off one subtree. A first screen based only on the set of subtree sizes gave a false candidate at three internal vertices. Two disjoint subtrees can have equal sizes and can be cut in one factor. Accounting for multiplicities led to the tree with two side leaves above a perfect subtree of height three.
* Counting internal and leaf ones replaces the search entirely in the final proof. For a factor of the square, at most four internal ones are available, so no deep leaf can be one. This isolates the square of (14,0,1,3) even though its cube has alternatives. The cubic fiber has three elements after identification. The isolated cube suffices to rule out all quadratic orders.
* The stronger construction puts d−1 further side leaves late on a path, with perfect trees everywhere else below the two initial side leaves. This gives a different tree for each d ≥ 3, with a two-element fiber of coprime monomials and unbounded generator degrees. The exact two-element claim concerns this family, separate from the small example.

## Verification and possible follow-up

The exhaustive Python check passed with 524,288 words and 488 columns. A clean build with `bash runlean.sh` passed on Lean 4.33.1 and prebuilt Mathlib. The printed axiom lists for `substitution`, `nineteen`, `everyDegree` and `twoMonomials` contain only the standard three axioms. See [lean/README.md](lean/README.md) for precise scope. The algebraic consequences on paper include the term-order exclusion and indispensability. No known proof gaps remain.

For an independent review, rerun the commands in README.md and check the identification of the two initial side leaves with vertices 9 and 10 in check.py. Any further search for a smaller counterexample or a theorem restricted to combs would be separate work. Neither minimality nor the comb-only theorem is claimed.

Final state contains sources and documentation only. The temporary Lean probe and local compiled modules were removed after verification. The build script regenerates the modules.
