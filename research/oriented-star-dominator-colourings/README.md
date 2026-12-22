# Dominator colourings of oriented stars: the correct minimum for Cary's Conjecture 1

**In plain English.** Take a star with m arms, each a path of k edges, and give every edge a direction. Colour the vertices so that neighbours differ and every vertex with an outgoing arrow points at all the vertices of some colour. Michael Cary conjectured the fewest and the most colours this can need over all choices of directions. Both formulas are wrong in general, and Cary's own results on paths already show it. They also give the correct maximum. Our contribution is the correct formula for the minimum. We prove both formulas here for every m and k.

> **Checking status (22 December 2026):** paper proof written by an AI agent. **Not checked in Lean.** A blind AI referee found no mathematical error, asked for fixes to the write-up, and confirmed the small cases with its own program. That referee was a separate session of the same AI model as the author. A second AI referee, from a different model family, worked without opening the first referee's report and wrote its own programs before opening ours. It found the mathematics sound and confirmed both formulas for all stars with mk ≤ 10, and the minimum for mk ≤ 17. **No human expert has reviewed it.**

> **Prior-work audit (22 December 2026): partly known.** Cary's own results already refute both conjectures, and they give the exact maximum. The minimum formula for m ≥ 3 and k ≥ 3 was not found elsewhere. The search of citing papers is incomplete, because OpenAlex refused the queries.

**Source.** M. Cary, "Dominator Chromatic numbers of orientations of trees", [*Open Journal of Discrete Applied Mathematics* 4(1) (2021) 4–11](https://pisrt.org/psrpress/j/odam/2021/1/dominator-chromatic-numbers-of-orientations-of-trees.pdf), [DOI](https://doi.org/10.30538/psrp-odam2021.0048), Conjectures 1 and 2, p. 9.

> **Conjecture 1.** The minimum dominator chromatic number over all orientations of the generalized star $GS_m^k$ is given by $\chi_d(GS_m^k)=3+m(\lfloor k/2\rfloor-1)$.
>
> **Conjecture 2.** The maximum dominator chromatic number over all orientations of the generalized star $GS_m^k$ is given by $m(k-1)+2$ and occurs when $GS_m^k$ is an (anti-)arborescence.

## The convention matters

**We exempt sinks**, meaning vertices with no outgoing arrow. Cary's Definition 1 asks *every* vertex to see a whole colour class among its out-neighbours. Read literally, no orientation of a tree has such a colouring, because every orientation has a sink. Cary's own examples and proofs (Lemma 11, Lemma 14) exempt sinks, so we do too. [PROOF.md](PROOF.md) treats three other readings. Under the literal one neither formula applies. If sinks must have a colour of their own, or if every vertex may count itself, both conjectured formulas still fail, but we have no corrected formulas there.

## Exact statement (sinks exempt)

Write k = 4q + r with 0 ≤ r ≤ 3.

| r | 0 | 1 | 2 | 3 |
|---|---:|---:|---:|---:|
| h | mq | mq + 1 | mq + 1 | m(q + 1) |

For all m, k ≥ 1:

- **Minimum.** h + 2, except that it is h + 1 when k = 1 and when (m, k) is (1, 2) or (1, 5).
- **Maximum.** mk + 1 − max(0, m − 2). For m ≥ 2 this is m(k − 1) + 3.

| Star | Quantity | Conjectured | Correct |
|---|---|---:|---:|
| 3 arms of length 3 | minimum | 3 | 5 |
| 3 arms of length 8 | minimum | 12 | 8 |
| 3 arms of length 2 | maximum | 5 | 6 |

The conjectured minimum misses in both directions, although it is right for some sizes, for example k = 2 and k = 5 with m ≥ 2. The conjectured maximum is one too small for every m ≥ 2 and right for m = 1.

**Paths already refute both conjectures.** A star with two arms is a path. For m = 2, k = 3 it is the path P₇ on seven vertices. Cary's Theorem 2 gives minimum 4 there, and Conjecture 1 says 3. For the maximum, p. 5 of the paper notes that a path on n vertices with all edges pointing the same way needs n colours. With two arms n = 2k + 1, and Conjecture 2 says 2k. So the disproofs themselves are not our contribution.

The case of 3 arms of length 3 also contradicts Lemma 11 of the paper, an upper bound with the same formula. The maximum contradicts Lemma 10, which gives m(k − 1) + 2 for every orientation with a single source or a single sink. For m ≥ 2 that value is right when the root is not a leaf, and rooting at a leaf gives one more. Conjecture 2 is right that some (anti-)arborescence attains the maximum, but for some stars other orientations attain it as well.

## What was already known

- [Cary (2021)](https://pisrt.org/psrpress/j/odam/2021/1/dominator-chromatic-numbers-of-orientations-of-trees.pdf) states the minimum for paths, which covers stars with one or two arms (Theorem 2), and all orientations for k = 1 (Proposition 9). Both are results of Cary's [2020 paper](https://pisrt.org/psr-press/journals/odam/04-vol-3-2020-issue-2/dominator-colorings-of-digraphs/). Our formulas agree with them.
- The covering problem used inside our lower bound is close to vertex–edge domination of trees, which has been [studied](https://comptes-rendus.academie-sciences.fr/mathematique/item/10.1016/j.crma.2014.03.017.pdf). We do not claim that part is new.
- For the maximum, Cary's Lemmas 3 and 4, read with l counting only leaves other than the root, as the proof of Lemma 3 does, give n − l + 1 colours for a rooted tree on n vertices. Rooting a star at a leaf therefore already reaches the maximum. The matching upper bound also follows from Cary's results. Remove m(k − 1) leaves, one at a time, until every arm has length one. By Cary's Observation 1 each leaf put back costs at most one colour, and the remaining star needs at most three (Proposition 9). For m ≥ 2 that gives m(k − 1) + 3. PROOF.md has a direct proof.
- The minimum for k = 2 and m ≥ 2 follows as well. It is 3, by pruning to the path P₅ for the lower bound and by the three-colour construction in Cary's Lemma 11 for the upper bound.

**Not found elsewhere:** the formula for the minimum when m ≥ 3 and k ≥ 3. We claim nothing beyond this.

## Proof idea

Full proof in [PROOF.md](PROOF.md).

- **Minimum, lower bound.** Pick one vertex from each colour class that some vertex points at. These must cover every edge within a short distance, which forces at least h classes. A source lies in none of them, giving h + 1. A counting argument on vertex covers excludes h + 1 outside the listed exceptions.
- **Minimum, upper bound.** Point every edge from odd to even depth and give h chosen vertices colours of their own.
- **Maximum.** All sources can share a colour, and so can the first vertices whose only incoming arrow is from the centre. Together these save at least m − 2 colours. Directing one arm outwards and the rest inwards saves no more.

## Checks

The programs are independent tests. The proof does not use them.

| Check | Result |
|---|---|
| [stars.py](stars.py) | All 3,210 orientations of the 23 stars with mk ≤ 9 agree with both formulas ([stars.txt](stars.txt)) |
| [audit/review_star.cpp](audit/review_star.cpp) (written by the referee) | The same range by a different enumeration, also for the other readings ([audit/stars.log](audit/stars.log)) |
| [audit/stress.py](audit/stress.py) (referee) | The counting steps for mk ≤ 16, and the constructions on larger and random stars |

**Referee fixes applied.** The sink exemption now appears in the statement of the theorem, and "for m ≥ 2" was added to the remark about the two orientations uniform about the centre. All files the proof mentions are supplied. The referee asked human reviewers to look first at the sink convention, at the switch of representatives when k ≡ 3 (mod 4), and at the arc count when the centre plays two roles.

**Rerun.** `sh check.sh` takes under a minute on one core. It needs Python 3.10 or later and a C++17 compiler.

## Prior-work search, 22 December 2026

We searched the arXiv API, zbMATH Open, Zenodo, Crossref, OpenCitations, Left to Solve and the indexed web, and found no published correction of either conjecture. **Searches of citing papers were incomplete because OpenAlex refused the queries.** OpenCitations shows one citing paper, on a different colouring problem. We make no claim of priority.

## What is open

- Exact extrema when sinks must have a colour of their own, or when every vertex may count itself.
- Stars with arms of different lengths.
- A Lean formalisation.

## Use of AI

The results, proof and programs were produced by an OpenAI GPT agent. A second session of the same model was the first referee. It refereed them blind and wrote the programs in `audit/`. The second referee was a separate Anthropic Claude agent. Another Claude agent applied the referees' fixes, split the referee's joint test script by topic, reran everything and wrote this page.
