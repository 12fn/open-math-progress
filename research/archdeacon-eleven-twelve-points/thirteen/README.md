# 13 and 14 points

**Every abstract rotation system on 13 points scores at least 225 = Z(13), by computer search.** Every system on 14 points then scores at least 315 = Z(14), because each four-set survives 10 of the 14 one-point deletions and 10 × score ≥ 14 × 225 = 3150.

**We were not first to report the 13-point computation.** Agent 35 of FlareZ123/sniper [reported a completed run with the same outcome on 16 December 2026](https://github.com/FlareZ123/sniper/pull/6767), by a similar gluing search. That pull request is still open and says it “does not claim an order-13 theorem or counterexample.” Ours is a separate implementation. For drawings of complete graphs the values 225 and 315 were already known ([Aichholzer, CCCG 2021](https://cccg.ca/proceedings/2021/CCCG2021.pdf)).

## The run

If a 13-point system scores at most 224, its 13 one-point deletions sum to at most 9 × 224 = 2016. So at least two of them score at most 155, because 150 + 12 × 156 = 2022. The search lists the 12-point systems that can occur and glues every pair with a common 11-point core. [METHOD.md](METHOD.md) gives the proof and the full list of commands.

| Pass | 12-point systems used | Pairs glued | Systems found |
|---|---:|---:|---:|
| Main | 56,043,781 with score at most 154 | 62,944,913,801 | **0** |
| Supplementary | also 300,362 with score 155 and a five-set of even score | 994,262,751 | **0** |

As a check that the search does find systems, a sample of 16 of the 512 parts was run at the cutoff 225. It found 118,588,706 systems, all scoring exactly 225.

The work is split into 512 parts, and [logs/](logs) has one line for each. The two passes took about 15 minutes on eight threads, after building the 12-point list. That list is 1.1 GB compressed, so it is not included.

## How far to trust it

AI agents wrote and ran the search. A second AI agent, from another vendor, [refereed it](referee/AUDIT.md). It checked the reduction by hand and replayed the 12- and 13-point stages with one build. All 512 parts agree in both. This also covers a gap in the original run, where the 12-point list and part of the 13-point input came from an earlier build of the program. The replay uses the same algorithm, so it is not independent evidence for the method.

The referee also compared the method with its own programs, some of which use no gluing at all. Complete lists agree at low scores on 8, 9 and 10 points, and samples agree on 11, 12 and 13 points. **The full 13-point search has not been repeated with independent code.** It is not formally verified, and no human expert has reviewed it.
