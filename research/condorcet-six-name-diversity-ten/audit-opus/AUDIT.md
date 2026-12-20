# Referee audit: M_6(10) = 39

**Verdict: SOUND.** The headline equality M_6(10) = 39 holds. I checked the witness with my own code, and the upper bound follows by a one-line restriction argument from the already-refereed M_6(9) = 39. The stronger side claims come out as follows. The 1,100-order witness is a maximal Condorcet domain, and its ban structure is consistent with the 11-name cutoff argument. The full uniqueness classification and the cutoff M_6(n) ≤ 38 for n ≥ 11 depend on the exhaustive ten-name search. My re-run of that search with an independent engine did not finish, so those side claims are unverified.

Referee: Opus, 2026-12-20. Everything is in this folder. No git, no network, at most 4 cores, and heavy runs use `systemd-run --user --scope -p MemoryMax=6G`.

## 1. Lower bound: the witness (own code, `ref_check.py`)

- `cert/orders.txt` has 1,100 distinct permutations of 0..9.
- **Condorcet property.** All 120 triples were checked two ways. First, Sen's never-condition: some name never occupies some position. Second, a direct search over all 3-voter profiles with repetition for a majority cycle. The two tests agree on every triple. There are **0 cyclic triples**. Every triple has exactly 4 restricted orders. A Condorcet domain on a triple can hold at most 4 orders, so every triple is saturated.
- **Six-set minimum.** Over all 210 six-subsets the histogram of distinct restricted orders is {39: 32, 40: 18, 41: 24, 42: 99, 43: 24, 44: 12, 45: 1}, with **minimum 39**. This is exactly the histogram in RESULT.md.
- **Core.** `cert/core.txt` has 140 orders and is a subset of orders.txt. It is Condorcet, with 4 orders per triple. Its histogram is {39: 91, 40: 57, 41: 40, 42: 13, 43: 9}, minimum 39, also matching.
- Why there are two checks: majority over an odd electorate is intransitive iff some triple carries a majority 3-cycle. On a triple, a cycle needs one voter of each order in a cyclic class, and three voters are enough. So the 3-voter test is exactly the "all odd electorates" definition, and Sen's condition is equivalent to it on strict orders.

So m_6(W) = m_6(C) = 39, and M_6(10) ≥ 39.

## 2. Upper bound by restriction

The argument is valid. Let D be a Condorcet domain on 10 names and S a 9-subset. Then D|_S is a Condorcet domain, because every triple inside S has the same restricted order set as in D, and a cycle in D|_S lifts to a cycle in D. The 6-subsets of S are a subset of the 6-subsets of X, and their projections are unchanged by first restricting to S. So m_6(D) ≤ m_6(D|_S) ≤ M_6(9). This needs no maximality assumption: D|_S may be non-maximal, and M_6(9) is defined over all Condorcet domains.

**Is M_6(9) = 39 really established in base/?** Yes. base/audit-opus/AUDIT.md (Opus, 2026-12-19) gives the verdict **SOUND**. It wrote an independent search engine (`ref_search.cpp`, different indexing, no shared code) that reproduces every count in base/cert/counts.txt, including **R_9(40) = 0** and R_9(39) = 40016. It reproduces cert/six.txt byte for byte, validates the engine against unpruned brute force on small cases, and checks the 486-order nine-name witness at minimum 39. The relaxation argument (D|_S ⊆ B_S(f) for one global triple-rule choice f) is the key step and is valid. The only open items there are a referee limitation (the arXiv text was not re-read offline) and the disclosed Lean trust boundary (premises supplied by C++). Neither is a mathematical gap.

Hence M_6(10) ≤ 39, and with §1, **M_6(10) = 39**.

## 3. Side claims (uniqueness, size 1,100, cutoff at 11)

Cheap checks I did (`ref_closure.py` and an inline ban count):
- **Maximality.** Let B be the set of all permutations whose every triple restriction lies in W's 4-element triple set. I computed B by insertion. |B| = 1,100 and B = W. Each triple already has 4 orders, the maximum for a Condorcet triple, so **W is an inclusion-maximal Condorcet domain**.
- **Ban structure.** Each triple has exactly one never-condition. 60 triples are "never first" and 60 are "never last", with no "never middle". So W is peak-pit. This matches the 60/60 counts used in proof.md §5. The 11-name parity argument (8q = 11·60 = 660, and 8 does not divide 660) is valid. It relies on three facts: "never first on triple T" is an intrinsic property of T's restriction, each triple lies in 8 of the 11 ten-name deletions, and every ten-name optimum has exactly 60 never-first triples. The last fact comes from the classification.
- **What the classification needs.** proof.md §3 reasons that every optimum has 4 orders on each triple, which forces the unique missing pair, so the optimum lies in a unique B(f). That reasoning is fine, but its premises come from the exhaustive ten-name C++ enumeration (13,704 locally admissible assignments, none at 40, with 12,604 killed by one-name certificates and 1,100 relabelings of F). Lean does not cover it.

### Ten-name search replay

I ran the base referee's independent engine (`ref_search.cpp` from base/audit-opus, copied unchanged) at n = 10, threshold 39, on 3 threads: `run_n10_s39.log`. It finished n = 6, 7 and 8 with counts identical to the base audit (R_8(39) = 4,216,401). I killed it during the n = 9 step when time ran out, so **the independent n = 10 replay is not done**. Uniqueness, maximum size and the n ≥ 11 cutoff are therefore **unverified by me** beyond the maximality and ban-count checks above. To finish it, re-run `ref_search_copy.cpp 6 10 39 <threads>` (about 30 to 40 min) and compare |R_10(39)| and the "none at 40" result with cert/systems.txt (13,704).

## Issues

| # | Location | Severity | Issue |
|---|---|---|---|
| 1 | RESULT.md "Unique maximal optimum", proof.md §3–4 | Low / disclosed | Uniqueness up to relabeling, "1,100 is the largest size", and the cutoff M_6(n) ≤ 38 for n ≥ 11 all rest on the exhaustive ten-name C++ search, outside Lean. RESULT says so ("classification, exact histograms and cutoff at eleven are also outside Lean"). My replay status is above. The headline M_6(10) = 39 does **not** depend on any of this. |
| 2 | Definitions (arXiv:2401.11912) | Low (referee limitation) | I could not re-read the paper offline, the same limitation as the base audit. M_6 is a max over all Condorcet domains, and W is maximal and peak-pit, so the value is the same under "maximal domain" or "peak-pit domain" readings. |
| 3 | proof.md §5 | Info | The cutoff argument is correct given the classification, but the classification is used essentially. Anyone citing "M_6(n) ≤ 38 for n ≥ 11" should cite it as computer-assisted. |
| 4 | cert/extensions.txt, verify.cpp | Info | I did not independently re-check the 13,704 per-assignment certificate lines. The independent re-enumeration was also left unfinished. |

No fake passes found. The witness files check out exactly with my own code, and the stated histograms are exact.
