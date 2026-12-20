# Working log (UTC, 2026-12-20)

## 12:00
Read the actual Friedman table and index and checked §6 of arXiv:2605.04850v2. The arXiv paper linked for 4–6 is about congruent pieces. The record is on the website. No item-specific arXiv source is given. Verified the available Lean version and systemd scope.
For the bound try a general separator in the form u + x v with triangle outward unit normals u,v and 0 ≤ x ≤ 1. Its negative has coefficients 1,1−x on the other pair. One square pays F(x) = f(u)+x f(v)+f(u+xv) in twice-support units. An endpoint chord for F looks too strong at x=1/2 (align a square with the separator). Need only a weighted lower bound using the individual side cap. No search needed so far.

## 12:04
Found an analytic proof. In the square's frame F(x) is twice the sum of the spans X,Y of 0,u,u+xv. The box area satisfies XY ≥ x√3/2 by the determinant estimate, and X²+Y² ≥ 1. Thus F(y) ≥ 2+7x/5 for y ≥ x, 0 ≤ x ≤ 1/2. For the far side F(1−x) ≥ F(1)−3x. The one-square estimate F(1) ≥ 2+√3 follows by taking a wall normal with maximal absolute first component. The margin 7/5−3q is positive. At equality x=0 and the sides must be q,q². Lean has checked the one-square proof. Debugging the centered-interval lemma for the determinant. No discrete search or empirical bound is required.

## 12:08
Lean now checks optimum (IsGreatest) and equality_sides. Both axiom reports are exactly propext, Classical.choice, Quot.sound. Corrected proof-script issues with the interval center and extensionality of linear functionals. No mathematical gap in the value theorem remains. Will record the equality geometry, independently verify a finite arithmetic certificate, test mutations and redo the priority audit.

## 12:17
Extended the checked implications to wall contacts, separator and orientations at equality. A centered horizontal pair alone would miss smaller squares resting on a sloping side of the residual triangle. Exact Python checker accepts all three representatives with a fixed base, and the black-box mutations and Lean mutation pass. The proof needs no enumeration. Saw Friedman's two-square GIF in memory and confirmed the parallel arrangement. Repeated searches including arXiv v2 and Singh §3, direct OEIS and MO lookups, Left to Solve public catalogue and pull titles, Is It Solved, armchair's sweep, other AI listings, deposit searches and citations. No matching proof located. OpenAlex returned HTTP 429 on filtered lists, so used Semantic Scholar, OpenCitations and individual records. Writing the detailed audit separately.

## 12:22
Final result DONE. The exact maximum is 18−10√3 with the equality description in proof.md. Completed the prior-work record, model guide and rerun instructions. Rebuilt with the local compiled files removed. All four commands in RESULT.md passed, including the decimal enclosure, all Python mutations, all three Lean axiom checks, and rejection of the changed Lean conclusion. Removed regenerated local compiled files after testing. No heavy search, external submissions, or paper or scrape files.
