# Literature check: diameter of cyclic Hanoi digraphs

Date: 2026-12-18. Web search only; nothing fetched from github.com.

## Verdict

**The statement is very probably already in the literature, for every number of pegs:**
D. Berend and A. Sapir, *The diameter of Hanoi graphs*, Information Processing Letters 98 (2006),
no. 2, 79-85, doi:10.1016/j.ipl.2005.12.004.

I could not read the paper itself (ScienceDirect, ACM DL, ResearchGate, zbMATH and the BGU
repository all returned HTTP 403 to the fetcher, and a direct download attempt was blocked by the
sandbox). What I have is secondary:

1. The Semantic Scholar machine summary (TLDR) of that paper, obtained through the Semantic Scholar
   API for the DOI, says (paraphrased, the tool would not return it verbatim) that one of the main
   results identifies the pairs of perfect configurations that are the diameter cases for the
   Cyclic_h variants (h pegs on a one-way circle): those where the destination peg is right before
   the source peg. "Destination right before source" is exactly "h-1 steps ahead".
2. A search-engine summary of the ScienceDirect abstract page
   (sciencedirect.com/science/article/abs/pii/S002001900500342X) says the same, and a second snippet
   attributes to the Berend-Sapir work the statement that the diameter of the configuration graph of
   Cyclic_h equals a_{h-1,n} (their notation for the perfect task h-1 steps ahead).
3. Berend and Sapir, *Exponential vs. subexponential Tower of Hanoi variants*, J. Graph Algorithms
   Appl. 20 (2016) 461-479 (read in full text) define D_n(G) (diameter) and the "little diameter"
   d_n(G) (maximum over perfect tasks), and quote Corollary 1 of the 2006 paper: D_n <= (2n-1) d_n
   for every variant graph. So the 2006 paper is about exactly this comparison. The 2016 paper does
   not restate the cyclic result.

**Someone with journal access must read the 2006 paper before any novelty claim is made.** In
particular check (a) that the cyclic theorem is stated for all h >= 3 and all n, (b) whether it
includes uniqueness of the diametral pairs and the explicit per-disk deficit bound of Theorem 2 in
proof.md, (c) how their proof compares with the pruning argument here.

## What would and would not be new

- "Diameter of Cyclic_4(n) = perfect task three steps ahead": not new if the reading above is right.
- "Diameter of Cyclic_4(n) = A338089(n), with the closed recurrence": this is the 2006 theorem
  combined with the 2026 proof of the A338089 formula. A corollary worth one sentence, not a paper.
- Possibly new, to be checked against the 2006 paper: the quantitative form
  d(s,t) <= h - sum_i ((s(i)-c-1) mod p) - sum_i ((c-t(i)) mod p), uniqueness of diametral pairs,
  and the eccentricity formulas (Corollary 3 in proof.md).

## Other sources looked at

- M. D. Atkinson, *The cyclic Towers of Hanoi*, Inform. Process. Lett. 13 (1981) 118-119: three pegs,
  perfect tasks only (as cited in the JGAA paper; not read).
- D. Berend, A. Sapir, *The cyclic multi-peg Tower of Hanoi*, ACM Trans. Algorithms 2 (2006)
  297-317: exponential growth for Cyclic_h, bounds for perfect tasks. Only the abstract of the
  corresponding 2004 seminar talk was read; it does not mention arbitrary configurations.
- Eppstein, Frishberg, Maxwell, *On the treewidth of Hanoi graphs* (arXiv:2005.00179) and Wikipedia
  "Hanoi graph": cite Berend-Sapir 2006 for diameter 2^n - 1 of the ordinary three-peg graph and say
  the diameter for more than three pegs (ordinary, undirected) is unknown. That open problem is about
  the unrestricted graph, not the cyclic one.
- C. Holz auf der Heide, *Distances and automatic sequences in distinguished variants of Hanoi
  graphs*, thesis, LMU Munich 2016 (text searched): discusses diameters of H_p^n and Sierpinski
  graphs only, nothing on cyclic diameters.
- arXiv:2605.20243 (*God numbers for graphs, games and groups*): abstract only; mentions Hanoi as an
  example.
- arXiv:2304.03857 (*On the restricted Hanoi graphs*) and arXiv:1102.4885 (Path_h): cite the 2006
  paper in the bibliography; no statement about cyclic diameters in the text.
- Hinz, Klavzar, Petr, *The Tower of Hanoi: Myths and Maths*: not accessible; not checked.
