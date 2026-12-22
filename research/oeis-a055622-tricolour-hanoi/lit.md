# Literature for A055622 (tri-colour / "Rainbow" Tower of Hanoi)

Searched 2026-12-18 (web search plus the pages below). Copies of the pages that were read are in `lit/`.

## Bottom line

The puzzle is **not new and the recurrence is not new**. It is the "Towers of Hanoi rainbow
problem" (R. Neale's "Temple of Hanoi", 1982) with three colours. The OEIS entry does not cite
any of this.

- **S. Minsker, "The Towers of Hanoi rainbow problem: Coloring the rings", Journal of Algorithms
  10(1) (1989), 1-19, doi:10.1016/0196-6774(89)90020-5.** Rule: rings of the same colour may not
  touch. Per the search-engine summary of the abstract: a simple recursive algorithm, optimal for
  many colourings but not all; a second algorithm that is optimal in moves and time; the analysis
  concentrates on rings coloured alternately (cyclically) with M colours. M = 3 is A055622.
  **I could not read the paper** (ScienceDirect returned 403; Semantic Scholar, Crossref and
  OpenAlex carry no abstract). So I cannot say whether it states the order-10 recurrence
  explicitly, or exactly what it proves for M = 3. Someone with library access should check
  before anything is claimed as new.
- **W. F. (Fred) Lunnon, "The Tower of Hanoi and Variations" (documentation of the HanoiVar
  program), section "Rainbow Hanoi".** Read in full (mirror at nozimica.github.io/hanoi/java/,
  copy in `lit/lunnon_hanoivar_page.html`). It states exactly the rule of A055622, introduces
  coloured bases, reduces 64 problems to 11, gives the 12x12 matrix of the linear system, its
  characteristic polynomial
  `E^10 - E^9 - 2E^8 - 7E^7 + 5E^6 + 8E^5 + 14E^4 - 2E^3 - 4E^2 - 4E - 8 = (E-1)(E^5-3E^2-2)(E^4-2E^2-6E-4)`
  (which is Paulsen's recurrence), the asymptotics DDD(n) ~ 0.6576 * 2.3117^n, and a **sketch**
  of optimality: three problems (DDD, CDD, CDC) have a choice between two and three
  sub-problems, the tie CDC(3) = 11 is noted, and the choice is settled by a positivity argument
  on the factor recurrences. It says "detailed proofs have been prepared in particular by Lunnon
  and by Minsker"; Lunnon's are cited as unpublished notes (hanoi1/2.tex). The page is undated
  (references run to 2008) and carries editorial notes marking the section unfinished.
  Our system in `proof.md` is the same as Lunnon's after renaming (Lunnon's C, B, A, D are our
  1, 2, 0, N; Lunnon's order is left/middle/right = source/other/target): same 11 problems, same matrix.
- **R. Neale, "The Temple of Hanoi", Games Magazine 6(7) (Nov 1982), 70.** Origin of the puzzle
  according to Lunnon. Not read.

## The OEIS entry and Paulsen's page

- OEIS A055622 (read at oeis.org/A055622/internal): name "Minimum solution for tri-color tower of
  Hanoi, restricted so like colors can't be together", offset 1, 29 terms, author W. H. Paulsen
  (2000), recurrence as a formula line without the word "conjecture", g.f. proposed by M. Voznyy
  and corrected by R. J. Mathar (2009). No comments, no references, no cross-references; the
  only link is Paulsen's page.
- Paulsen's page (dead; Wayback copies of `hanoi.htm`, `movers.htm`, `pegs.htm`, `instruct.htm`
  in `lit/`). The JavaScript confirms the rule used here: a disk may not go on a smaller disk,
  and not on a disk whose number differs from its own by a multiple of 3; the goal is the whole
  tower on either other peg; 9 disks need 1239 moves. The instructions state the recurrence
  ("there is a way to predict how many moves are required") with **no proof and no reference**.

## Other things checked

- Hinz, Klavzar, Milutinovic, Petr, "The Tower of Hanoi - Myths and Maths" (2013, 2nd ed. 2018):
  could not access the text. Minsker's rainbow paper is the kind of item its bibliography would
  list; not verified.
- Different puzzles with similar names, not relevant: Anderson's 3-colour puzzle on cut-the-knot
  and OEIS A290187 (three towers of n discs); the Magnetic Tower of Hanoi (Levy); Lunnon's
  "Reversi"/"Domino" variants; "Cyclic-Colors Tower of Hanoi" (arXiv 2612.09902, a search hit,
  different rule, not read).
- Web searches for the sequence terms, "1239 moves", the factor polynomials, "tri-color tower of
  Hanoi" found nothing else.
