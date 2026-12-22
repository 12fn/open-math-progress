# Literature

**The puzzle is the "Tower(s) of Antwerpen" and its minimum is already known.** The formula
12·2^n − 8n − 10 is not new.

## Confirmed from a quoted source

- Hinz, Klavžar, Milutinović, Petr, *The Tower of Hanoi – Myths and Maths* (Birkhäuser 2013), Ch. 6
  "Variations of the Puzzle", §6.2 "The Tower of Antwerpen", pp. 218–219 (read as archive.org OCR text
  by a subagent; not checked against a clean scan, and the 2018 second edition was not checked):
  - "The Tower of Antwerpen (TA) was proposed in 1981/82 by Wood [345, Variant 2] ... three pegs, a set of
    n black discs ..., a set of n yellow discs, and a set of n red discs. ... the goal is to reach the state
    in which the three colored sets again form towers but such that each tower rests on a different peg
    than originally. ... discs of the same size may be put on top of each other during execution."
  - "The problem was solved eight years later by Minsker in [236]. Clearly, for n = 1 five moves are
    optimal, otherwise the following holds: Theorem 6.2. Let n ≥ 2. Then the TA puzzle with 3n discs can
    be solved in the optimal number of 3·2^(n+2) − 8n − 10 moves." (OCR reads "n > 2", "2n+ 2"; read as
    n ≥ 2 and 2^(n+2).)
  - "for n = 1 ... three optimal solutions ... for n = 2 there are 30 optimal sequences of moves, see [236]."
  3·2^(n+2) = 12·2^n, so this is our formula. Our counts of optimal solutions (3, 30; `count_opt.py`)
  match, which confirms it is the same puzzle.
- Stockmeyer and Lunnon, "New variations on the Tower of Hanoi" (PDF read directly): "the multi-stack
  Towers of Antwerpen puzzle posed by Derrick Wood [7] and solved by Steven Minsker [4]", contrasted with
  their own strict size rule. [4] = S. Minsker, The towers of Antwerpen problem, Inform. Process. Lett.
  38 (1991) 107–111. [7] = D. Wood, The Towers of Brahma and Hanoi revisited, J. Recreational Math. 14
  (1981–82) 17–24.

## Not obtained

- Minsker's 1991 paper itself (DOI 10.1016/0020-0190(91)90230-F): publisher and zbMATH pages returned 403.
  Only a search snippet of the abstract: three stacks (red, white, blue) of N rings; "An optimal algorithm
  for the problem is presented and its performance is analyzed." So Minsker's own statement, range of N,
  and method of proof are unverified; whether that proof resembles ours is unknown.
- Related Minsker papers, not read: Little Towers of Antwerpen (IPL 94 (2005) 197–201, two stacks);
  Cyclic Towers of Antwerpen (Discrete Appl. Math. 179 (2014) 44–53; one-directional moves; summary says
  two of its three variants have no proved optimum — a possible open target, unverified).

## OEIS and cut-the-knot

- OEIS: no entry found for 22, 62, 150, 334, 710 and none mentioning "Antwerpen" (subagent search,
  2026-12-18). A290187 does not cite Wood, Minsker or the book.
- cut-the-knot (Hanoi3c and Anderson's algorithm page, 2006): no citation of Wood/Minsker; Anderson says
  of the algorithm "it will not be possible to prove that it solves the puzzle in the minimum number of
  moves" and "it may not be optimal".

## Consequence

What is new here is only: (a) the observation that A290187's data are not the minimum and that the
entry is the Tower of Antwerpen; (b) an independent, partly computer-assisted proof of the known theorem.
