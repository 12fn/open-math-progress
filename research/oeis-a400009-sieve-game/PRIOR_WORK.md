# Prior-work recheck, 20 December 2026

**Finding.** I found existing recurrence implementations and the same
symmetry principle. I found no public value for even the first requested
new term, no public extension through 76 and no paper posing these eleven
terms as a conjecture. The supplied scout report itself contains the
entire candidate vector. This search cannot establish priority.

## Sequence and public code

* Read [A400009](https://oeis.org/A400009), the
  [internal entry](https://oeis.org/A400009/internal),
  [history](https://oeis.org/history?seq=A400009) and
  [b-file](https://oeis.org/A400009/b400009.txt). The latest revision
  shown was #5, approved by Sean A. Irvine on 28 November after the
  submission by Pietro Tiaraju Giavarina dos Santos on 22 November 2026.
  The b-file still ends at 65. Its first 65 values agree with the
  computation. The comments already discuss the isolated primes and
  matching cofactor sets. The entry cites Gale on Chomp, with no direct
  arXiv source for this extension.
* OEIS searches for [the tail](https://oeis.org/search?q=18%2C19%2C21%2C16%2C17%2C16%2C17%2C16%2C21%2C6%2C1),
  the overlapping block starting 20,19,10,18,19,21,16,17 and the old
  losing indices 3,7,11,23,32,54,62 found no matching sequence. The
  [name query](https://oeis.org/search?q=%22sieve+game%22) led to A400009.
* The author's [Python entry and notes](https://github.com/pietrotiaraju/oeis-python-golf/tree/main/seq/A400xxx/A400009)
  describe literal search, the advantage of removing isolated primes
  and a 65-term draft. [Metadata](https://github.com/pietrotiaraju/oeis-python-golf/blob/main/seq/A400xxx/A400009/meta.json)
  requests 30 test terms. 146 is a program length. The current
  [jOEIS source](https://github.com/archmageirvine/joeis/blob/master/src/irvine/oeis/a400/A400009.java)
  implements general memoized mex on bitsets. Neither page reports a
  term above 65. The Java history page returned HTTP 429.
* Public HTML [README search](https://github.com/search?type=repositories&q=%22A400009%22+in%3Areadme)
  returned the author's repository. Searching for “sieve game” and
  “Grundy” also found Algolume, whose description lists a sieve and
  game theory as separate topics. Searched issues for the ID with
  “sieve”. Signed-out search does not cover all code.

## Papers and citations

* Checked the arXiv submission histories of [Fenner and Rogers](https://arxiv.org/abs/1505.07416)
  (latest v2, 24 June 2015) and [Clow and Finbow](https://arxiv.org/abs/2101.09402)
  (v1, 23 January 2021). Read the relevant sections in the
  [first PDF](https://arxiv.org/pdf/1505.07416) and
  [second PDF](https://arxiv.org/pdf/2101.09402). See also the
  [Integers version](https://math.colgate.edu/~integers/vb6/vb6.pdf).
  These cover poset games, symmetry and nimber calculations. The
  fixed-integer Divisors game in §1.1.1 of the first paper has a
  different board. The [2022 JGAA paper](https://doi.org/10.7155/jgaa.00578)
  addresses general computational complexity. I read the
  [PDF via Semantic Scholar](https://pdfs.semanticscholar.org/7033/cd3de4feba94fc007afb4b5edc7517186673.pdf)
  after the primary PDF route failed.
* Screened the Semantic Scholar citing titles and available abstracts
  for [1505.07416](https://api.semanticscholar.org/graph/v1/paper/ARXIV:1505.07416/citations?fields=title,abstract,year&limit=100)
  (16 records, 12 abstracts) and [JGAA](https://api.semanticscholar.org/graph/v1/paper/DOI:10.7155/jgaa.00578/citations?fields=title,abstract,year&limit=100)
  (3 records with abstracts). The [2101.09402 record](https://api.semanticscholar.org/graph/v1/paper/ARXIV:2101.09402?fields=title,citations.title,citations.year)
  listed two papers, *Digraph placement games* and *The Ordered Join
  of Impartial Games*, also in the first list. The nearest Chomp
  titles concerned graphs, numerical semigroups or products. No title
  or available abstract identified the target computation. Some
  Semantic Scholar calls and the OpenAlex citing-list requests for
  W2160394654, W4205237161 and W4287371500 were rate limited.
  I did not read every citing paper in full.
* Searched arXiv for the ID, “sieve game” and “divisibility poset”,
  and screened the current December title lists for
  [math.CO](https://arxiv.org/list/math.CO/2026-12?show=2000),
  [cs.GT](https://arxiv.org/list/cs.GT/2026-12?show=2000),
  [cs.CC](https://arxiv.org/list/cs.CC/2026-12?show=2000) and
  [cs.DM](https://arxiv.org/list/cs.DM/2026-12?show=2000) using
  poset, sieve, Chomp, divisib, Grundy, impartial and Eratosthenes.
  Zenodo and DataCite searches for the ID, “sieve game” with “Grundy”
  and “divisibility poset” with “game” gave no matching deposit.

## Communities and active problem catalogues

Web and site queries included the ID, title, author, numerical blocks,
Chomp, multiples, sieve of Eratosthenes and divisibility posets.

* Checked MathOverflow and Mathematics Stack Exchange via web and
  Stack Exchange searches. [MO 93382](https://mathoverflow.net/questions/93382/a-modified-divisor-game)
  includes 1 and removes divisors. [Math.SE 4001572](https://math.stackexchange.com/questions/4001572/strategy-of-a-game)
  restricts the next choice using the previous number.
* Checked [Is it solved?](https://isitsolved.com/search?q=A400009)
  for the ID, sieve game, Chomp and divisibility poset, plus its
  [claims](https://isitsolved.com/claims) and
  [combinatorial games](https://isitsolved.com/tags/combinatorial-games)
  pages. Checked [Left to Solve](https://lefttosolve.com/sitemap.xml)
  problem URLs across all seven current problem sitemaps, its
  [review page](https://lefttosolve.com/review) and
  [open-math-agents PR search](https://github.com/lefttosolve2/open-math-agents/pulls?q=is%3Apr+A400009).
* Checked [armchair-mathematics](https://github.com/incrediblecrab/armchair-mathematics)
  including the [results listing](https://github.com/incrediblecrab/armchair-mathematics/tree/main/results),
  issues and PRs for the ID, plus [trureturing](https://www.trureturing.org/conjectures)
  and its issue and PR searches, [sniper](https://github.com/FlareZ123/sniper/tree/main/problems),
  [Davis's catalogue](https://itsdavis.com/solved-conjectures/catalogue/),
  [Math Discoveries](https://mathdiscoveries.org/?topic=combinatorial-games)
  and [AI Proof Watch](https://aiproofwatch.com/problems/subtopic-combinatorial-games).
  AI Proof Watch's Chomp item concerns a rectangle.
  These checks cover public listings and indexed text, with gaps
  possible for unlisted results, other languages, recently changed
  pages and work under different names.
