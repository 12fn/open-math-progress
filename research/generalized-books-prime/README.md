# Prime labelings of generalized books, widths 8 to 16

**In plain English.** Write the numbers 1, 2, …, 12 in a row. This is the *spine* of a book. Each *page* is one more row of 12 numbers. It is attached to the spine place by place: its first number to the 1, its second number to the 2, and so on. In a book with n pages, all numbers from 1 to 12(n + 1) must be used, each once. The rule is that **neighbours have no common factor** larger than 1. Neighbours are numbers next to each other in the same row, and a number on a page and the spine number to which it is attached.

Can this be done for every number of pages? The natural order fails at once, because the first page would have 24 attached to 12. But other orders work. Here is a book with two pages:

| | | | | | | | | | | | | |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| page 1 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 13 | 24 | 23 |
| **spine** | **1** | **2** | **3** | **4** | **5** | **6** | **7** | **8** | **9** | **10** | **11** | **12** |
| page 2 | 30 | 31 | 34 | 33 | 32 | 29 | 36 | 35 | 26 | 27 | 28 | 25 |

You can check by hand that 14 and 1, 15 and 2, 16 and 3, …, and also 14 and 15, …, 22 and 13, 13 and 24, 24 and 23 have no common factor, and the same for page 2.

**The result:** the *width* of a book is the length of its rows, here 12. For each width from 8 to 16, and for **every** number of pages, there is such a labeling, given explicitly. For width 12 four orders are enough, and the proof can be checked by hand.

**What was known before, and it is much:**

1. **Widths 3 to 7, the question and the method.** Diefenderfer, Ernst, Hastings, Heath, Prawzinsky, Preston, Rushall, White and Whittemore proved in 2016 that these books have such labelings for the widths 3 to 7. They conjectured it for every width. Our labelings use the periodic method of their Theorem 5.1.
2. **All large books, of every width.** A theorem of **Haxell, Pikhurko and Taraz from 2011** implies that **all but finitely many generalized books have such a labeling**. They do not mention books, but the deduction is short. We give it [in full](PROOF.md#5-what-the-theorem-of-haxell-pikhurko-and-taraz-gives). Their theorem gives no bound for "finitely many" and no explicit labeling.
3. **What is added here:** explicit labelings for all numbers of pages at the widths 8 to 16. For these widths it was known only for large books, without a bound, and for one or two pages (Serraj, December 2026). At width 12 a talk by three of the authors reports a labeling that works for more than 205,626 rows. Here four orders and a hand check cover every number of pages.
4. **The conjecture for all widths is not settled here. By point 2 only finitely many books are left.** We do not know which.
5. **Width 16 is only where our search stopped.** We know of no obstacle at 17.
6. **Status:** see the next two notes.

> **Checking status (22 December 2026):** hand proof for the reduction and for width 12. For the other widths the proof is finished by a finite check of printed lists. **Nothing is checked in Lean.** Written by one AI agent (OpenAI's GPT-6.3 Astra), then checked by one separate AI referee (Anthropic's Claude) with its own program. The referee found no error and asked for some additions, which are made here. After that the text was rewritten and the deduction in point 2 was added. A second AI referee (also Claude) checked this version, the deduction and all nine lists with its own programs, without reading the first report. It found no error in the proofs and asked for small corrections, which are made here. **There has been no peer review, and no human expert has checked it.**

> **Prior-work audit (22 December 2026): partly known.** A separate AI audit found the theorem of 2011 and its consequence for books. For the widths 8 to 16 and every number of pages we found no earlier proof. **Later the same day GitHub was searched for the topic and for the arXiv number of the source, in issue titles and texts and in the files of four public proof projects, with no hit.** GitHub search does not cover everything, and one citation service refused the audit's request. We make no claim of priority.

## The source

Nathan Diefenderfer, Dana C. Ernst, Michael G. Hastings, Levi N. Heath, Hannah Prawzinsky, Briahna Preston, Jeff Rushall, Emily White and Alyssa Whittemore, [*Prime vertex labelings of several families of graphs*](https://doi.org/10.2140/involve.2016.9.667), Involve 9 (2016), 667–688 ([arXiv:1503.08386](https://arxiv.org/abs/1503.08386)). Theorem 5.1 (p. 683) says:

> All $`S_n\times P_m`$ with $`3\le m\le7`$ are prime.

and on p. 687 they write:

> In addition, we conjecture that every generalized book has a prime vertex labeling. But our pairwise matching approach would need to be replaced in order for this conjecture to be realized.

Here $`S_n`$ is the star with n leaves, $`P_m`$ is the path with m vertices, and *prime* means that a labeling as above exists.

**Width 12.** Michael Hastings, Hannah Prawzinsky and Alyssa Whittemore stated this case as a conjecture of its own in a [talk on 28 February 2015, slide 26](https://speakerdeck.com/dcernst/new-results-on-prime-vertex-labelings-iii?slide=26): "$`S_n\times P_{12}`$ is prime. We have found a prime labeling that works for more than 205,626 rows (2,467,524 vertices)." The slide does not say how this was computed.

**What stands.** Everything in the paper and in the talk. Our labelings use the method of Theorem 5.1.

## The result

**Theorem.** For $`8\le m\le16`$ and every $`n\ge1`$, the generalized book $`S_n\times P_m`$ has a prime vertex labeling. Its spine is labeled 1, 2, …, m in order, and page r uses the labels mr + 1, …, mr + m in an order that repeats with the period below.

| Width m | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Orders on the list | 11 | 9 | 6 | 26 | **4** | 57 | 26 | 19 | 81 |
| Period in r | 105 | 70 | 21 | 210 | 385 | 2310 | 2145 | 2002 | 15015 |

Together with what was known every book of width at most 16 is prime. Width 1 is a star, with 1 in the centre. Width 2 is due to Seoud and Youssef: put 2r + 2 next to 1 and 2r + 1 next to 2 on page r. The widths 3 to 7 are Theorem 5.1.

**The certificate for width 12.** Page r uses the labels 12r + x, with x in one of these four orders. For p = 5, 7, 11 the table shows the one remainder of −12r modulo p for which the order may **not** be used:

| Order of x | mod 5 | mod 7 | mod 11 |
|---|---:|---:|---:|
| 2 3 4 5 6 7 8 9 10 1 12 11 | 1 | 1 | 1 |
| 6 7 10 9 8 5 12 11 2 3 4 1 | 3 | 5 | 4 |
| 12 11 2 3 4 5 6 7 8 9 10 1 | 4 | 6 | 10 |
| 12 11 8 9 10 1 2 3 4 5 6 7 | 0 | 2 | 6 |

In each column the four numbers are different. So each of the three primes can rule out at most one order, and **at least one of the four is always left**. The primes 2 and 3 never rule out anything. (Their marked remainders are 1 for 2, and 1 and 2 for 3, in all four lines. But 12r leaves the remainder 0.) Larger primes cannot matter. The remainders of −12r modulo 5, 7 and 11 are those of 3r, 2r and 10r. For page 1 they are 3, 2, 10, and the first order works. For page 2 they are 1, 4, 9, and the second order is the first that works. This is the example above.

**The other widths** work in the same way with longer lists. All nine lists are printed in [CERTIFICATES.md](CERTIFICATES.md), with the marked remainders for all primes, 2 and 3 included.

**How the proof works.** Pages are not joined to each other, so each page can be treated alone. A common factor of two neighbours must divide a column number or the difference of two numbers x of the same page. Both are at most m. So only the remainders of r modulo a few small primes count, and finitely many cases remain. The proof is in [PROOF.md](PROOF.md).

**Large books.** That all but finitely many generalized books are prime follows from Theorem 2 of Haxell, Pikhurko and Taraz, because a book is bipartite, each part of it contains a vertex with at most two neighbours in that part, and it falls into small pieces when few vertices are removed. As their theorem is stated, its assumption can hold for a book of width 2 or more only if the book has at least $`e^{e^{2000000}}`$ vertices. The authors say that they did not try to optimize the constants. So the explicit lists cover a range that the theorem does not reach.

**A remark on other graphs.** A separate short file explains how another expectation of the source paper follows from a paper of Robertson and Small: [cycle-pendant-stars.md](cycle-pendant-stars.md).

## What is ours and what is not

**Not ours:**

- **Diefenderfer and coauthors (2016):** the conjecture, the widths 3 to 7, and **the method**: the spine 1, …, m, a permuted block of m consecutive numbers on each page, and a pattern that repeats. For width 7 they use 10 orders and the period 30.
- **Hastings, Prawzinsky and Whittemore (2015):** the conjecture for width 12 and the labeling for more than 205,626 rows.
- **Penny Haxell, Oleg Pikhurko and Anusch Taraz,** [*Primality of trees*](https://doi.org/10.4310/JOC.2011.v2.n4.a1), Journal of Combinatorics 2 (2011), 481–500 ([authors' copy](https://opikhurko.warwick.ac.uk/E/HaxellPikhurkoTaraz11jc.pdf)), Theorem 2, p. 482: all large books. The deduction for books was made by our audit. We found it nowhere in print. For grids Serraj makes the same step from Corollary 3 of that paper.
- **Seoud and Youssef (1999):** width 2, as cited in the source.
- **Karim Serraj,** [arXiv:2612.12601](https://arxiv.org/abs/2612.12601) (preprint, December 2026), Theorem 1.2: all rectangular grids. This covers the books with one or two pages, of every width.

**Ours, as far as the audit found:** the nine lists of orders, and the four lines for width 12.

The name "generalized book" is also used for cycles that share an edge (Carlson 2006). Those are other graphs.

## What stays open

- **The conjecture for widths from 17 on.** Only finitely many books are left, by the theorem of 2011, but no list or bound is known to us.
- **A pattern in the lists.** We found them by a search and see no rule for all widths. Their length goes up and down with the width. We did not try to find the shortest lists.
- **The general problem behind it:** for a given width, find orders whose marked remainders leave no common gap. This is a covering problem for remainders. A solution for infinitely many widths would be a real step forward.

## Check it yourself

```sh
sh check.sh        # a few seconds, needs only Python 3.9
sh check.sh all    # also the searches and the referee's programs, about 10 seconds, needs Python 3.10
```

| Program | What it does |
|---|---|
| [verify.py](verify.py) | Checks the nine lists directly with greatest common divisors, for all 22,263 classes of pages, and the table for width 12. It also builds 189 labelings for the remark on cycle pendant stars ([verify.out](verify.out)) |
| [tables.py](tables.py) | Prints [CERTIFICATES.md](CERTIFICATES.md) from the files `rows8` to `rows16`, and checks for each class that the first permitted order works |
| [example.py](example.py) | The book with two pages above, and complete books with 2500 pages for each width, all edges tested ([example.out](example.out)) |
| [palm.py](palm.py) | For the remark: 461 labelings with the method of Robertson and Small ([palm.out](palm.out)) |
| [generate.py](generate.py), [four.py](four.py) | The searches that found the lists: `four.py` the one for width 12, `generate.py` the others. The proof does not use them |
| [audit/books.py](audit/books.py) (by the referee) | The lists again, with complete graphs for 1 to 7 pages and for one book beyond the period, for each width. The largest has 481,073 edges ([audit/books.out](audit/books.out)) |
| [audit/stars.py](audit/stars.py) (by the referee) | For the remark: 892 complete labelings, and 22,080 small cases of the matching theorem ([audit/stars.out](audit/stars.out)) |

**Referee fixes applied.** The marked remainders for 2 and 3 are shown, the reason why larger primes do not matter is given for all widths, all lists are printed together with a rule which order to use, and the text says that 16 is only where the search stopped. After the audit the theorem of Haxell, Pikhurko and Taraz and the paper of Serraj were added, and the result on cycle pendant stars became a remark.

## Not checked

- We compared the quotations with the published paper, the slide and the authors' copy of the paper of 2011. We did not check the proofs in any of them. In particular, the statement on all large books rests on Theorem 2 of Haxell, Pikhurko and Taraz.
- The statements on Seoud and Youssef and on Carlson are cited from other papers. We take Serraj's theorem from the preprint and did not check it.
- The audit covers what was public and findable on 22 December 2026. GitHub was only searched, not read. Several authors are publishing on prime labelings at present, and recent work may be missing.

## Use of AI

The original proof, the lists and the programs `verify.py`, `generate.py` and `four.py` were written by an AI system (OpenAI's GPT-6.3 Astra). The programs in `audit/` were written by the AI referee, and the prior-work audit, with the deduction for large books, was made by an AI as well (both Anthropic's Claude). Another Claude agent checked that deduction again, and wrote this page, PROOF.md and the remark in their present form, `tables.py`, `example.py`, `palm.py` and `check.sh`. A second AI referee (Claude) checked these. That agent also changed a file path in `audit/books.py`. The work was directed by Finnegan Norris. Please cite Diefenderfer and coauthors for the conjecture and the method, and Haxell, Pikhurko and Taraz for all large books.
