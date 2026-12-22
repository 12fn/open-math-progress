# All seven rook intervals are impossible

> **Checking status (21 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex), then attacked by an independent AI referee from a different vendor (Anthropic Claude) that wrote its own code, plus a web prior-work audit. **Re-checked on our other machine** by a separate AI session with its own SAT encoding and checked LRAT proofs: all seven cells are UNSAT, and for 8×8 [0,2] at most 15 rooks is UNSAT, 16 is SAT and at least 17 is UNSAT. Not checked by any human.

**Prior work, rules and verification (20 December 2026).** These are the open rook cells of [Friedman's Problem of the Month (November 2011)](https://erich-friedman.github.io/mathmagic/1111.html). **The 16-rook 8×8 [0,2] construction is George Sicherman's, published on that page in 2011.** New here: the seven impossibility proofs and the lower bound (16 is in fact the only feasible rook count for 8×8 [0,2]). Conventions: only vacant squares count, each count is used a positive number of times, and pieces block attacks. Blocking is the page's own convention: without it, Sicherman's posted board would be invalid. An independent [Opus referee](audit-opus/AUDIT.md) checked the proof line by line and confirmed all seven impossibilities and the lower bound with its own SAT encoding. Unpublished.

**Verdict for item 7.** Each of the seven question marks should read
**none**. There is no feasible position and hence no finite minimum in
any of those cells. The one illustrated nontrivial cell in these rows
also has a certified minimum.

| Board | [0,1] | [0,2] | [0,3] | [0,4] |
|---|---|---|---|---|
| 7×7 | none | none | none | none |
| 8×8 | none | **16 rooks** (extra result) | none | none |

## Exact question and conventions

The source cited in item 7 is [Erich Friedman, November 2011, Problem of the Month](https://erich-friedman.github.io/mathmagic/1111.html).
It is a web table. The relevant arXiv citation in the audit is
[Mertens on domination](https://arxiv.org/pdf/2401.00716v2), a related
paper. The exact condition in Friedman's question is

> so that the unoccupied squares are attacked some number of times in I, each number in I being used equally.

The seven entries themselves say “?” under **Rooks**, row 0, columns
1, 2, 3, 4 for size 7 and columns 1, 3, 4 for size 8. They ask for
existence and, if feasible, the fewest pieces.

Precisely, for each such pair $(n,b)$, does there exist a set of
rook squares on the $n$ by $n$ board and an integer $t>0$ such that
exactly $t$ vacant squares receive $i$ attacks for **each** integer
$0\le i\le b$, and none receives more than $b$? A rook blocks others
behind it. Rooks may attack each other. Only vacancies are scored.
The positive frequency is specified in the shortlist and accords with
the source's impossible entries on smaller boards. If frequency zero
were allowed, a full board would be the sole extra possibility.

## What is proved

The [paper proof](proof.md) gives a stronger obstruction for every board
size. Even allowing other counts, **the numbers of vacancies with 0, 1,
2 and 3 attacks cannot all be equal and positive**. The vacancies with
one active line bound the area of the active rectangle. There is no room
for the rooks once all triply attacked vacancies are counted. For endpoints 1 and 2 a few integer
inequalities finish the proof by hand.

For 8×8 [0,2], the construction credited to GS is already on the source
page. The additional result is a lower bound of 16 matching that
construction. In particular the candidate with 10 rooks would need
$5x+2y=18$ double attacks with $0\le y\le3$, an impossibility.
The right side is 18 for this count, correcting the 8 in the scout lead.

## Trust and independent checks

* **Complete mathematical proof and Lean 4.33.1 kernel verification.**
  [Rooks.lean](lean/Rooks.lean) proves `Rooks.item7` from the four rays,
  plus `no_four_equal`, `seven`, `eight` and `minimum_eight`. All five
  dependency reports contain only `propext`, `Classical.choice` and
  `Quot.sound`. The finite reductions use `decide +kernel`.
  [Faithfulness](lean/faithfulness.md) maps the formal definitions and
  results to the problem. Lean does not read the Python certificate.
* **Independent computation.** [generate.py](generate.py) uses arithmetic,
  including singleton lines and internal gaps, to generate
  [certificate.txt](certificate.txt). The standalone [check.py](check.py)
  imports no search code. It recomputes the basic bounds by counting
  intersections and replaces the two refined arguments with direct
  enumeration and ray tracing. It checks the supplied positive board in
  the same way. No solver, symmetry assumption or saved web data is needed.
* **Negative tests.** [mutate.py](mutate.py) tried every other reason and
  an unknown symbol at each certificate cell. All 1,700 changes were
  rejected, as were four structural changes and two corruptions of the
  witness. [lean/audit.py](lean/audit.py) also checks that changing the
  arithmetic board size from 7 to 6 and replacing the four active indices
  by consecutive ones both lead Lean to reject the altered claims. The damaged
  inputs exist only in memory.

## Certificate format and completeness

There is one block per $(n,b)$ in table order, each beginning with
`n b`. The $(n-1)$ rows and columns are indexed by the **empty** line
counts $r,c=1,\dots,n-1$, in order. A positive zero bin forces each to
be at least 1, and a positive single bin forces both below $n$. Write
$u=n-r$, $v=n-c$, $t=rc$, $k=n^2-(b+1)t$ and $M=uc+rv$.

| Code | Checked reason, in priority order |
|---|---|
| K | Only for 8×8 [0,2], $k\ge16$ already meets the lower bound. |
| L | $`k<\max(u,v)`$ cannot cover the active lines. |
| U | $k>uv$ cannot fit in the active rectangle. |
| M | $M$ lies outside $[t,\min(b,2)t]$ by the mixed-square argument in (1) of the proof. |
| X | All earlier tests pass. The checker must exhaust this case. |

For X the checker tries all $k$-subsets of the $u$ by $v$ array that
use every row and column. It embeds each subset in every choice of
active rows and columns, preserving their order. Each board has exactly one such
description, obtained by deleting its empty lines and remembering their
locations. Attack counts are computed **after** reinsertion. Both
orientations are checked. The final `board` block uses R for a rook and
a dot for a vacancy. The checker verifies 16 rooks and frequencies
$(16,16,16,0,0)$, including the absence of higher counts.

## Reproduction

From the project root on the supplied Linux host with Python 3, the
prebuilt Mathlib checkout and the Lean toolchain already installed, run

```bash
FC=~/lean/formal-conjectures bash verify.sh
```

This ran successfully. [verify.sh](verify.sh) runs the checks sequentially
under the requested 6 GB scope with affinity to cores 0–3. It writes no
build products. To reproduce the components separately, use

```bash
set -eo pipefail
export FC=~/lean/formal-conjectures
python3 -B generate.py | cmp - certificate.txt
systemd-run --user --scope -q -p MemoryMax=6G taskset -c 0-3 python3 -B check.py certificate.txt
systemd-run --user --scope -q -p MemoryMax=6G taskset -c 0-3 python3 -B mutate.py
bash lean/run.sh --version
systemd-run --user --scope -q -p MemoryMax=6G taskset -c 0-3 python3 -B lean/audit.py
```

For the unmodified Lean proof alone, run
`systemd-run --user --scope -q -p MemoryMax=6G bash lean/run.sh`.
The wrapper uses the supplied checkout only to locate its toolchain
version and built dependency libraries.

## Limits and prior work

There is no remaining mathematical gap for the seven cells under the
stated interpretation. Reading the source, identifying its diagrams and
relating nearest-rook visibility to occupied rays are human interpretation
steps. [PRIOR.md](PRIOR.md) records the renewed literature and public
claim checks. I found no earlier answer to these seven cells. Citation
coverage is incomplete and priority is unproved. No claim is made for
other pieces or intervals starting above zero.

See also [NOTES.md](NOTES.md), [CONJECTURES.md](CONJECTURES.md) and
[ESCALATION.md](ESCALATION.md).
