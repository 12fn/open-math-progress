# Star edge colourings of generalized Petersen graphs GP(n,k): five colours for every n ≥ 2k + 1 when 16 ≤ k ≤ 30

**Source.** Zhu and Shao, Discuss. Math. Graph Theory 41 (2021) 427–439, conjecture that every generalized Petersen graph except GP(3,1) has a proper edge colouring with at most five colours and no two-coloured path or cycle with four edges. It is restated as Conjecture 2 in Omoomi and Vahid Dastjerdi, arXiv:2410.15024.

**Prior work (audited 19 December 2026).**
- **Every 1 ≤ k ≤ 15 and every n ≥ 2k + 1, except GP(3,1), which needs six colours:** Kang, Lee, Lee and Oh (HTPeo), [OpenMath 2026 report](https://github.com/lavaskiller/openmath-2026-htpeo/blob/728f0118cfe8f35b463e878fcabf4bc30e4908e0/paper/htpeo-openmath-2026.pdf), Theorem 3.1, October 2026, with a [Lean proof](https://github.com/lavaskiller/openmath-2026-htpeo/blob/728f0118cfe8f35b463e878fcabf4bc30e4908e0/entries/dms-star6/artifact/lean/pack4/src/GPAll.lean). This includes every GP(n,2) with n ≥ 5. Our results for k ≤ 15 are later, independent confirmations.
- **Many orders for general k:** [Zhu and Shao](https://bibliotekanauki.pl/articles/32083878.pdf) cover, among others, every even n with odd k coprime to n. [Omoomi and Vahid Dastjerdi](https://arxiv.org/abs/2410.15024) cover gcd(n,k) ≥ 3 and part of gcd(n,k) = 2. [Hou, Li and Wang](https://arxiv.org/abs/2010.14349) cover n = 3k.
- **Further orders that follow from those results:** some graphs with k ≥ 16 are isomorphic to one with k ≤ 15, or cover a smaller graph already handled. Examples are GP(37,16) ≅ GP(37,7) and GP(39,16), which covers GP(13,3).
- **Not fully checked:** Deng, Liu and Feng, Bull. Malays. Math. Sci. Soc. 48 (2025), article 93, is behind a paywall. Its abstract and references show no result on these graphs.

**What is new here.** For each k from 16 to 30, one uniform construction gives a star edge colouring with five colours for **every** n ≥ 2k + 1. The orders not already covered above are new as far as the audit found; for each such k there are infinitely many, for example every prime n > 15k + 1. The conjecture for all k remains open.

**What is checked, and how.**

| Part | Trust level |
|---|---|
| **16 ≤ k ≤ 30, every n ≥ 2k + 1** (the new range) | **Fully in Lean** (`lean/CertK16.lean` … `CertK30.lean`, theorem `star_GP_k`; axioms `propext`, `Classical.choice`, `Quot.sound`). Three separately written programs also accept every certificate (`comp/check1.py`, `comp/check2.c`, `audit/refcheck.py`) |
| 1 ≤ k ≤ 15 (confirmation only) | Also fully in Lean, in the same way |

**Run the Lean proof:** `FC=/path/to/mathlib-project LEAN_KS="16" ./run_all.sh` checks one value of k (about 10 minutes, 19 GB). `LEAN_KS=all` checks all thirty, one after another. That takes about 9 hours, and the largest need 30 GB of memory. The case k = 16 has also been rebuilt on a second machine.

**Idea.** For fixed k, find a short colour pattern A and a few longer patterns that all begin with the same long stretch of repeated A. Any of them can then be joined end to end without creating a bad path, and their lengths combine to give every large n. The finitely many small n are handled directly. A SAT solver found the patterns; the checkers do not trust it.

An AI referee checked the written proof and wrote the third checker (`audit/AUDIT.md`). No human mathematician has checked this, and it is not peer reviewed.

Proofs are in [REPORT.md](REPORT.md) §3, and `run_all.sh` re-runs every check.
