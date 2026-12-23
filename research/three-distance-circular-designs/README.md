# Three-distance circular balance at additional orders

> **Checking status (22 December 2026):** the finite orders are checked in Lean; the infinite family is a paper proof with exact computer checks. Written by an AI agent (OpenAI GPT-6.3 Astra, via Codex), then attacked by a separate AI referee from another vendor (Anthropic Claude), which found no error in the main results and asked for corrections to one false sentence, the credit and the wording, all applied. Re-checked on our other machine by a separate AI session: sound. It rebuilt the finite circles and ten members of the infinite family with its own program and read the multiplication lemma line by line. It did not check the quotations or the priority statements. **No human expert has reviewed it.**

**Circular words balanced at distances one, two and three exist for every order from 18 through 33 and for every odd multiple of 243.** The infinite family is the residue class 243 modulo 486. *(Later on 22 December 2026: a [second page](../circular-designs-every-distance/README.md) proves that every order from 1,700,000 on works, and that for any number of distances all large orders work. A [third page](../three-distances-from-408/README.md) lowers 1,700,000 to 408.)* It is built from two explicit circles on 27 letters.

## Question and verdict

R. E. L. Aldred, R. A. Bailey, B. D. McKay and I. M. Wanless, [*Circular designs balanced for neighbours at distances one and two*, Biometrika 101 (2014), 943–956, end of §5, p. 949](https://users.cecs.anu.edu.au/~bdm/papers/CircularDesigns.pdf#page=7), exhibit order 17 at distances one, two and three and write

> It remains an open question as to what other examples of this type exist.

[Section 8, p. 955](https://users.cecs.anu.edu.au/~bdm/papers/CircularDesigns.pdf#page=13) asks again about existence at the same minimal length. The result answers that existence question with infinitely many orders. It leaves the full list of orders open.

Precisely, for each order n stated above, there is a **single** cyclic word s of length L = n(n−1) on n letters. For each d in {1,2,3}, the map from positions i to (s(i), s((i+d) mod L)) is a bijection onto all ordered pairs of different letters. Thus no self-pair occurs at those distances. The theorem concerns neither larger lags nor optimality in a statistical model.

## How the proof works

* **Short witnesses.** A row of n−1 residues, with one special symbol prepended, is developed by translation as in Proposition 1 of Aldred, Bailey, McKay and Wanless. The complete circles pass separate pair counts at all three distances. Order 17 reproduces the paper. The rows for 18–33 were found by computer search. Order 18 can also be read off public tables made for another purpose (see below). We found no earlier example for 19–33.
* **Multiplication.** At 27 there is also a circle that includes each self-pair once at each lag. The two circles have matching stretches of 15 letters after relabelling. This lets us join copies at four cuts. Added coordinates distinguish the copies, and the return permutation runs through all states in a single cycle. The proof gives both kinds of circle again, with a new common stretch, at multipliers 9b and 27b for every positive b coprime to 6. Iteration gives the stated progression.

The full argument and exact finite tests are in **proof.md**. The input data are **rows.txt**, **strong.txt**, **nine.txt** and **join.txt**. The last two files are permutation tables. No search program is needed to establish the result.

## Trust and reproduction

**What has been checked.** The existence proofs for orders 17 to 33 and for the auxiliary circle at 27 are checked by the Lean 4.33.1 kernel. The multiplication lemma, and so the infinite family, has a written proof that is not formalized. Its finite inputs are checked in Python and again in Lean, by programs written by the same AI agent. A separate AI agent checked the written proof line by line and tested nine orders up to 10935 with its own program.

Start in this folder. The checkers use only Python 3's standard library. These commands are cumulative if combined as `sh verify.sh examples lean`.

| Command | What it checks |
|---|---|
| `sh verify.sh` | Rebuilds every short circle, enumerates all ordered pairs, verifies the auxiliary circle, common window, slope table, both permutation cycles and twelve projections. Mutations must be rejected. |
| `sh verify.sh examples` | Also constructs and checks both complete circles at 243, 729, 1215, 2187 and 3645. Tests the new match and corrupts each ordinary example. |
| `sh verify.sh lean` | Also regenerates and compares the Lean source and checks it with one worker. Requires Lean 4.33.1 and its standard library. |

All three checks passed. The Lean existence theorems report only `propext` and `Quot.sound`. The auxiliary test equalities report no axioms. **lean/faithfulness.md** explains the encoding. The explicit expansions are additional checks of the implementation. The proof of infinitely many orders depends on the lemma, independently of those samples. The generator materializes whole circles, so its practical range is limited by memory and integer storage.

## Prior work and limits

Aldred, Bailey, McKay and Wanless are the source of the order 17 example, the row development and the general theorem at distances one and two. [MathOverflow 457784](https://mathoverflow.net/questions/457784/eulerian-trails-in-complete-graphs) treats undirected edges and two-step endpoints. [Zhang, *Short k-radius sequences, k-difference sequences and universal cycles*](https://doi.org/10.1002/jcd.21711) cites the source and also introduces "k-difference" sequences. We could read only its abstract, so we cannot say how close that notion is to this problem. Order 18 was already within reach: tables published by Tufte (August 2026) and Davarashvili (December 2026) for recursively differentiable quasigroups turn into such circles after a short relabelling, though neither author says so. Splitting the pairs among several shorter circles is a well-studied weaker problem (perfect Mendelsohn designs), and it was already solved for most of these orders. We found no earlier single circle for 19–33 or for any odd multiple of 243 in the sources we could read. **PRIOR_WORK.md** lists the searches and their limits, including incomplete citation coverage and blocked Zenodo queries. Priority for the infinite family is uncertain.

Balance at three distances implies balance at distances one and two, and the source reports (p. 949) an exhaustive search showing that this is impossible for orders two to five. We exclude no other order. Orders 6, 7 and 8 were excluded later by exhaustive computer search, see [circular-designs-every-distance](../circular-designs-every-distance/README.md). Orders 9 to 16 are not settled. Stopping a row search at 34 gives no evidence of impossibility there. **CONJECTURES.md** separates the observed patterns from the theorem.
