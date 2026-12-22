# Novelty check: Cioni–Ferrari–Smith §9.2 conjecture (simple permutations, two parallel pop stacks with bypass)

Run 2026-12-18, 11:14–11:24 UTC. Novelty check only, no proving.
Rules followed: nothing fetched from github.com or raw.githubusercontent.com; no posting, email, git or gh;
authors not contacted. Two pages on `lean4human.github.io` (a static GitHub Pages site, a different host) were
fetched; see §2.9.

Claim checked: a_n = F_{2n−5} − [n odd] for n ≥ 3 (0, 2, 4, 13, 33, 89, 232, 610, 1596, 4181 for n = 3..12).

## Verdict

**UNCLEAR.** Two things are missing:

1. **A prior claimed proof exists outside the literature and I could not read it.** Web search returns GitHub
   pull request #12068 in `the-omega-institute/trureturing`, "formalize(popstack): Cioni–Ferrari–Smith
   conjecture — simple permutations sortable by two parallel pop stacks with bypass" (author handle
   AlyciaBHZ), with preregistration issue #11689 and a problem file
   `Problems/cioni-ferrari-smith-pop-stack-simple.md`. The search tool's summaries of that page say it is
   merged into the `dev` branch, that its result node carries an "OpenProblemResolutionClaim" marked
   "Proved", that it went through three Lean review rounds (two rejected, third approved), and that the
   proof splits by the position of the minimum and uses b_n = 3b_{n−1} − b_{n−2}, b_3 = 1, b_4 = 2. All of
   that is second-hand (search-engine summaries); github.com was off limits, so the PR text, its date, the
   Lean statement and whether it covers all n are **not verified**. If the summaries are right, this is a
   prior (Lean-formalised) proof of the same statement and ours is an independent rediscovery.
2. **The journal text could not be read** (ScienceDirect, FLORE, CORE and ResearchGate all 403; Elsevier API
   gives metadata only). Indirect evidence says the conjecture is unchanged there (see §1).

In the indexed mathematical literature (arXiv, Crossref, zbMATH, Semantic Scholar, OEIS, Zenodo, Hexagon,
Palomar) there is **no proof and no citing work at all**. If the GitHub PR is discounted or turns out to be
partial, the result is novel as far as checked.

To close the question: someone allowed to open github.com should read PR #12068 and issue #11689 in
`the-omega-institute/trureturing` (date, Lean theorem statement, `sorry`-free, all n or bounded n), and
the journal PDF should be read once (it is open access, CC BY-NC-ND).

## 1. Journal version

| Query | Result |
|---|---|
| Crossref `works?query.bibliographic=pop stacks in parallel with a bypass Cioni Ferrari Smith` | Two records: `10.4204/eptcs.403.17` (GASCom 2024, "Pop Stacks with a Bypass", EPTCS 403, 73–78) and `10.1016/j.disc.2025.114964`. |
| Crossref `works/10.1016/j.disc.2025.114964` | "Sorting permutations using a pop stack with a bypass", Discrete Mathematics 349 (5), article 114964, May 2026. Created 2026-01-05, VoR licence CC BY-NC-ND from 2025-12-22. 24 references, `is-referenced-by-count` 0, no `update-to`, no relation. The reference list has no item that could be a proof of the conjecture (latest items: Albert et al. 2026 Mem. AMS, Mansour 2025 DMTCS). **Citation confirmed** (the README flagged it as unverified). |
| zbMATH `document/8159850` | Zbl record: Discrete Math. 349, No. 5, Article ID 114964, **21 p.** (2026); links DOI and arXiv:2503.08285. Review text withheld ("conflicting licenses"). |
| arXiv API `id_list=2503.08285` | Only v1 (2025-03-11). No v2, no journal-ref or DOI added, so the authors never updated the preprint. |
| Unpaywall `10.1016/j.disc.2025.114964` | OA, hybrid. Locations: publisher, arXiv (submittedVersion), `hdl.handle.net/2158/1446446` (FLORE). |
| CORE `search/works?q="pop stack with a bypass"` | 2 records: 315934648 (2026, DOI above, from "Florence Research", deposited 2026-01-13) and 455780728 (2025). Full text "Not available for public API users"; `core.ac.uk/download/699422710.pdf` and `.../1060136394.pdf` 403. |
| ScienceDirect `pii/S0012365X25005722` (curl and WebFetch), `/pdfft` | 403. |
| Elsevier API `content/article/pii/S0012365X25005722` | 429 several times, then 200 with metadata only (title, journal, cover date 2026-05-31, open access true); `view=FULL` 429. |
| FLORE `handle/2158/1446446`, `retrieve/062f9046-…/1-s2.0-S0012365X25005722-main.pdf`, `retrieve/f21fae75-…/tesidottorato.pdf` | 403 (curl and WebFetch). |
| ResearchGate publication 404324619 | 403. |
| DuckDuckGo snippet of the FLORE journal PDF | "Finally, in Section 8 we consider the device consisting of two pop stacks in parallel with a bypass … and in Section 9 we give some hints for further work." Same section layout as arXiv v1. |
| Local arXiv v1 text (`paper/p.txt` l. 1454–1466) | §9.2 "Conjecture on the enumeration of simple permutations sortable by two pop stacks in series" (heading says "series", statement says "parallel"); a_0 = a_1 = 1, a_2 = 2, a_n = F_{2n−5} − 1 for odd n ≥ 3, F_{2n−5} for even n > 3. |
| arXiv:2406.16399 (GASCom version, PDF read) | Same conjecture, same wording, p. 78. So the conjecture dates from June 2024. |
| R. Smith, Permutation Patterns 2025 slides (`sites.cs.st-andrews.ac.uk/pp25/program/slides/smith.pdf`, created 2025-07-07, read) | Slide 24 states it as "Conjecture", same formula. Still open for the authors in July 2025. |
| Ferrari homepage (`people.dimai.unifi.it/ferrari/`, `web.math.unifi.it/users/ferrari/`, DIMAI staff page) | Frameset or staff page; no mention of bypass or pop stacks in the pages fetched. No information. |

Conclusion for step 1: publication confirmed. The journal text itself was not read. Nothing indicates a
changed statement or an added proof (no arXiv update, same section layout, conjecture still presented as
open by an author in July 2025, article accepted by December 2025), but this is indirect.

## 2. Citing and related work

### 2.1 Semantic Scholar
- `paper/DOI:10.1016/j.disc.2025.114964?fields=…` → paperId c47762430fc320c9fae4c16e938108b187cc316f, DBLP journals/dm/CioniFS26, citationCount 0.
- `paper/DOI:10.1016/j.disc.2025.114964/citations` → `data: []`.
- `paper/arXiv:2503.08285/citations` → 429 three times, then `data: []`.
- `paper/arXiv:2406.16399/citations` → `data: []`.

### 2.2 OpenAlex
- `works?filter=doi:10.1016/j.disc.2025.114964` → record found (count 1) but the response was cut by the shared daily budget; second query 429 ("resets at 04:53 UTC", retryAfter 63405 s). **Not usable today**; no key requested (it needs an email).

### 2.3 Crossref text search
- `query.bibliographic=pop stack bypass simple permutations`, from 2025 → only the source paper is relevant. Others (Defant–Ajran ornamentation lattices, t-stack-sortability bijection, flat POP statistics, pop-stack torsion classes) are unrelated to this class.

### 2.4 arXiv API (export.arxiv.org)
- `all:"pop stacks" AND all:bypass` → 2 (2503.08285, 2406.16399).
- `abs:"pop stack" AND abs:bypass` → the same 2.
- `all:"parallel pop stacks"` → 0.
- `all:"pop stack" AND all:"simple permutations"` → 0.
- `all:"pop stacks in parallel"` → 2 (2503.08285; 1006.1312, Claesson–Dukes–Kubitzke, unrelated).
- Note: the arXiv API searches metadata, not full text.

### 2.5 zbMATH Open API
- `pop stack bypass` → 1 (the source paper).
- `parallel pop stacks` → 6: Atkinson–Sack 1999, Smith–Vatter 2009, the source paper, three unrelated.
- `ti:"pop stack" & py:2025-2026` → 4: Li (pop-stack torsing), source paper, Ajran–Defant, Bauer–Copenhaver. None on this class.
- `pop stacks simple permutations` → 0.

### 2.6 Zenodo records API
- `"pop stack" bypass` → 6265 hits, all noise (cardiac bypass etc.) in the top 10.
- `"pop stacks" "simple permutations"` → 4, none relevant; 10.5281/zenodo.25323052 (2026-12-17, derangement proportions in permutation classes) checked: no mention of bypass or pop stacks.
- `Cioni Ferrari Smith conjecture` → noise.

### 2.7 Hexagon (hexagonmath.org)
- `search?q=pop+stack+bypass` → 0 works. `api/v1/works?q=pop+stack` → 0. Sitemap has 5 URLs, none relevant.

### 2.8 Palomar registry
- `api/v1/results?q=pop stack bypass`, `q=2503.08285`, `q=Cioni` → `entries: []` each (registry revision 2943, 2956 results).

### 2.9 Left to Solve, Emergent Mind, Lean4Human
- `lefttosolve.com/p/arxiv-2503.08285` → 404. Sitemaps `problems-1..7.xml` (3367 arXiv problem pages) have no entry for 2503.08285 and none matching pop/cioni/bypass (the 2503.* entries skip from 2503.07696 to 2503.08406). No working site-search endpoint found (`/search`, `/problems?q=`, `/api` are 404). Not listed there.
- `emergentmind.com/open-problems/enumeration-simple-permutations-two-parallel-pop-stacks-bypass` → lists it as an open problem (statement quoted from arXiv v1); no solution or status note.
- `lean4human.github.io/L4H-20261210-015015-962B-CioniFerrariSmithPopStackSimple/` (and `/en/`) → a "Proof Workspace" for "Prove or disprove one fixed proposition in Lean", pinned to trureturing commit 8a24ea4e79de, showing **"Books 0 · LEAN ✓ 0 — The library has no books yet"**. So this workspace (timestamp in the name: 2026-12-10) holds no proof. It does not say whether trureturing itself holds one.

### 2.10 Web search (WebSearch tool; DuckDuckGo html once; Bing returned junk)
Queries:
- `"pop stacks" "bypass" "simple permutations" conjecture Fibonacci Cioni Ferrari Smith proof`
- `"CioniFerrariSmithPopStackSimple" OR "Cioni–Ferrari–Smith conjecture" simple permutations two parallel pop stacks bypass Lean`
- `"trureturing" omega institute "pop stack" OR "popstack" bypass simple permutations preregistration 11689`
- `"simple permutations" "pop stacks in parallel" bypass "F_{2n-5}" OR "Fibonacci" proved 2026`
- `"formalize(popstack)" … pull request 12068 …`, `the-omega-institute trureturing "OpenProblemResolutionClaim" …`, and three variants
- `"boldly put here as a conjecture" … sciencedirect Discrete Mathematics 2026`
- `Smith Vatter "pop stacks in parallel" simple permutations enumeration; Atkinson Sack …`

Relevant hits (GitHub pages were **not opened**; what follows is from result titles and the search tool's summaries):
- `github.com/the-omega-institute/trureturing/pull/12068` — "formalize(popstack): Cioni–Ferrari–Smith conjecture — simple permutations sortable by two parallel pop stacks with bypass by AlyciaBHZ". Summaries: merged into `dev`; page mostly in Chinese; result node "OpenProblemResolutionClaim" marked "Proved"; three Lean review rounds, third approved; proof by position of the minimum with recurrence b_n = 3b_{n−1} − b_{n−2}, b_3 = 1, b_4 = 2. One summary cautions that it could not tell whether the full conjecture or only part is proved.
- `github.com/the-omega-institute/trureturing/issues/11689` — "Preregistration: Cioni–Ferrari–Smith conjecture — … counted by F_{2n-5} (minus 1 for odd n)". Summary: the issue says the surrounding literature treats it as open.
- `github.com/the-omega-institute/trureturing/blob/dev/Problems/cioni-ferrari-smith-pop-stack-simple.md` — problem statement citing arXiv:2503.08285v1 §9.2.
- `github.com/lean4human/L4H-20261210-015015-962B-CioniFerrariSmithPopStackSimple` — see §2.9.
- No paper, preprint, blog post, MathOverflow thread or OEIS entry with a proof.
- One summary mentioned "a 2025 review of permutation patterns" listing it as open; no URL was given and I could not confirm it.

Date note: the PR number (12068) is far below the repository's current issue numbers (about 45000 in the same search results), so the PR is probably not recent, but no date was obtained.

## 3. OEIS

- Search `0,2,4,13,33,89,232,610,1596,4181` → no results (`null`).
- Search `2,4,13,33,89,232,610,1596` → no results.
- Search `13,33,89,232,610,1596,4181,10945` → no results.
- Control `1,2,5,13,34,89,233,610` → A001519 (search works).
- A374165 (all permutations sortable by two parallel pop stacks with bypass): links only to arXiv:2406.16399; no comment on simple permutations; last revised 2024-06-30.
- A374162: unrelated to the conjecture; last revised 2026-10-07.

The sequence of simple sortable permutations is **not in the OEIS**, in any offset tried, and no entry says "proved".

## 4. Earlier work

- The class (two parallel pop stacks **with bypass**) was introduced in the GASCom 2024 paper; the basis and rational generating function are in arXiv:2503.08285 §8. Earlier papers treat machines without bypass: Avis–Newborn 1981 (series), Atkinson–Sack 1999 (parallel, finite basis), Smith–Vatter 2009 (parallel, rational g.f. by insertion encoding), Atkinson 1998 (generalised stacks, single pop stack with bypass counted by F_{2n−1}), Elder–Lee–Rechnitzer and Pudwell–Smith (stack/pop stack in series). They concern different classes, and none counts simple permutations of this class. zbMATH and arXiv searches for "pop stack(s)" with "simple permutations" return nothing.
- The authors themselves, who know this literature (Smith is a co-author of Smith–Vatter), state it as a conjecture in June 2024, March 2025 and July 2025. Nothing earlier implies the count.
- Not checked in full text: Smith–Vatter 2009 and Atkinson–Sack 1999 (paywalled); judged from abstracts, the zbMATH records and how the source paper cites them.

## Sources not reached

- github.com (off limits by rule): PR #12068, issue #11689 and the problem file in `the-omega-institute/trureturing`; the `lean4human` repository. This is the decisive gap.
- Journal full text: ScienceDirect, FLORE, CORE, ResearchGate (403); Elsevier API (metadata only).
- OpenAlex (daily budget exhausted; resets 04:53 UTC).
- Lapo Cioni's thesis (FLORE 403); it was not confirmed that the `tesidottorato.pdf` link is that thesis.
- DBLP API (bot challenge), Google Scholar (not tried), zbMATH review text (withheld).
- Left to Solve has no site search that I could find; checked by sitemap only.
