# Prior work checked on 19 December 2026

**Already settled.** Earlier ordinary subtraction-game constructions
imply negative answers to both size questions, including on a unary
alphabet. A separate indexed solution explicitly addresses Problem 2.1
over a binary alphabet. I found these in the follow-up citation search
after deriving the 200-position layout. There is substantial overlap in
methods. I make no priority claim for the answers, the use of counters
or NOR gates, a fixed move count, or a first Lean proof.

## Why the earlier period theorems suffice

Take the ordinary move set $A$, maximum $m$, and replace each $s$ by
$a^s$. Play on $a^h$ is exactly play on heap $h$, by induction on $h$.
A $Q$-state DFA repeats some state among the lengths 0 through $Q$.
Its subsequent acceptance bits repeat with a positive period at most
$Q$. Thus the least eventual outcome period bounds $Q$ from below.
For constant $|A|$ the total length is at most $|A|m$. Even without
constant cardinality it is at most $m(m+1)/2$. So a superpolynomial
period family suffices for both questions.

* The September 2026 manuscript
  [*Subtraction Games Can Count and Compute*, Theorem 1](https://github.com/karthiksrikumar/Exponential-Periods-in-Finite-Subtraction-Games/blob/5aff770bff04ac742df31e17f5fda0deecbfac04/paper/paper.tex)
  in the **karthiksrikumar** repository gives 26 moves for $k\ge2$,
  maximum $260k-16$, and least eventual outcome period $260k2^k$.
  I checked the paper source and the corresponding Lean statement
  [`main_exact`](https://github.com/karthiksrikumar/Exponential-Periods-in-Finite-Subtraction-Games/blob/5aff770bff04ac742df31e17f5fda0deecbfac04/lean/Sts/Exact.lean#L90-L99).
  The manuscript date predates the word-games problem. Its author
  field is empty. This is the earliest close match I found, without
  an independent determination of the date of first public release.
  The block layout, fixed losing positions, NOR computation and serial
  counter are all closely related to the proof here.
* Yanbang Liang, [*An Explicit Construction of Single-Heap Subtraction
  Games with Exponential Outcome Periods*](https://zenodo.org/records/24786705),
  [Theorem 1, §3.3](https://zenodo.org/records/24786705/files/exponential-periods.pdf),
  reports 670 moves with $\log_2 p=m/3+o(m)$ for the least eventual
  period $p$ as the maximum $m$ increases in that family. I inspected
  the December 3 PDF. The [version history](https://api.datacite.org/dois/10.5281/zenodo.24636177)
  includes an earlier November record. This is a stronger asymptotic
  rate in $m$ than the one obtained here.
* QingCaiA, [*Exponential outcome periods from one varying subtraction*](https://zenodo.org/records/25124839),
  December 12, 2026. The archived `Counter/Period.lean` theorem
  `exponential` gives a fixed base of 2189 moves plus one variable
  move $2456n-536$ for $n\ge2$ and exact period $2456n2^n$ from
  heap zero. The [accompanying priority review](https://github.com/QingCaiA/exponential-subtraction-games/blob/ad3057ff0dc2b79323733e33cbe0d8c95f11f41f/PRIORITY.md)
  led to the September manuscript.

These are prior results as stated in the sources. I did not rerun
other authors' proof packages. The local proof and checks use none of
their files. Earlier sources discussing the open status include
[Parfenov and Vyalyi, p. 2](https://arxiv.org/pdf/2606.01175#page=2).
[Miklós and Post, §6](https://arxiv.org/pdf/2312.02426#page=29)
allow prescribed outcomes. The extra step for their construction is
given in [seed.md](seed.md).

## A direct prior solution of Problem 2.1

Zixuan He, *Exponential outcome automata and near-linear Grundy
evaluation in suffix games*, dated December 10, 2026.
The [DataCite description](https://api.datacite.org/dois/10.5281/zenodo.25026943)
for DOI 10.5281/zenodo.25026943 contains an explicit construction,
also indexed by [OpenAlex](https://openalex.org/W7250207952).
**Access caveat.** The Zenodo record endpoints for 25026943 and
25026944 returned HTTP 410 in this check. I used the surviving
metadata with its detailed mathematical argument. I do not infer the
reason for removal, peer review or current publication status.

Here is my check of the argument in the description. With $m\ge1$
and $\pi$ the cyclic successor on $1,\ldots,m$, the rules are
$a^{m-j}ba^j$ and $a^{m-\pi(j)}ca^j$ for $1\le j\le m$, and
$a^{m-j}da^j$ for $2\le j\le m$. Read inputs starting with $a^m$
and extending by blocks $za^m$, $`z\in\{b,c,d\}`$. Track the win bits
at the $m$ successive positive lengths in the latest run of $a$'s.
Initially all are zero. At the $`j`$th bit in a new block, a rule must
use the latest separator, and exactly $j$ trailing letters. There is
therefore one option to the old $`j`$th bit for $b$, to the old
$`\pi(j)`$th bit for $c$, and to the old $`j`$th bit for $d$ except
when $j=1$, which is terminal. Thus $b$ complements, $c$ complements
and rotates, and $d$ complements except for writing zero to bit 1.
Here each letter denotes its complete block. Applying $b$ then $c$
rotates. Applying $d$ then $b$ sets bit 1 to one and restores the
others. Rotations and their inverses give the same operation on any
coordinate. Hence every vector occurs, and an appended $ba^j$
distinguishes vectors differing at $j$. Distinct two-bit codes for
the four letters preserve options by block alignment. The first two
rule groups each have total length $m(m+1)$ before encoding, since
$\pi$ permutes the indices. The last group contributes $(m-1)(m+1)$.
After encoding the maximum is $4m$ and the sum is $2(3m-1)(m+1)$.
Thus $2^m$ states already disprove both general guarantees. This
argument does not address unary play.

## Search trail and limits

* The [unversioned arXiv record](https://arxiv.org/abs/2611.09157)
  still showed v2, December 2, as latest. I checked the actual
  [v2 question](https://arxiv.org/pdf/2611.09157v2#page=21) and
  searched by ID, authors, title, suffix removal, DFA size,
  superpolynomial periods, seeds, exponential outcome periods,
  Flammenkamp and subtraction games. Ordinary title searches mostly
  returned the source and mirrors.
* I read the [OpenAlex citing list for the source](https://api.openalex.org/works?filter=cites:W7225653828)
  and looked up relevant records through DataCite. I also checked
  citations to [Miklós–Post](https://api.openalex.org/works?filter=cites:W4403659101),
  [Althöfer–Bültermann](https://api.openalex.org/works?filter=cites:W2019676882)
  and [Parfenov–Vyalyi](https://api.openalex.org/works?filter=cites:W7163166411).
  The [DataCite title search](https://api.datacite.org/dois?query=titles.title:%22exponential%20outcome%22)
  was especially useful for work outside arXiv. The Semantic Scholar
  request was rate limited and the Google Scholar page was inaccessible.
* Checked [OEIS A389689](https://oeis.org/A389689) for the maximum
  outcome period and [A389690](https://oeis.org/A389690) for the
  related Grundy question. The entries examined supplied no further
  proof of the required asymptotic result. I also checked
  [MathOverflow](https://mathoverflow.net/search?q=%22word+subtraction+games%22)
  and searched for periods there.
* Searched by title and ID and checked the available indexes at
  [Is it solved?](https://isitsolved.com/sitemap.xml) (including journal,
  problems, Lean and the claimed list), [Left to Solve](https://lefttosolve.com/sitemap.xml)
  (including problem sitemaps, review and solved steps), and
  [armchair-mathematics](https://github.com/incrediblecrab/armchair-mathematics/tree/main/results/arxiv-sweeps)
  (including the report, conjecture data and queue). No further match
  surfaced. Sitemaps mostly contain URLs, so an uninformative slug
  can hide a match.
* Additional checks included [trureturing](https://www.trureturing.org/research),
  [Cinna Davis](https://itsdavis.com/solved-conjectures/catalogue/),
  [LuminaBench](https://github.com/LuminaBench/solved-conjectures),
  [AFTD](https://rainwangphy.github.io/aftd-platform/blog/), public
  pull listings of [open-math-agents](https://github.com/lefttosolve2/open-math-agents/pulls)
  and [trureturing](https://github.com/the-omega-institute/trureturing/pulls),
  and indexed searches for MathDB and Palomar. The MathDB
  Flammenkamp page gave HTTP 403 and Palomar exposed little static
  content. Public web and metadata searches are incomplete.
