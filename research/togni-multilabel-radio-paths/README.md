# Radio numbers of long paths: Togni's Conjecture 1 for k = 4 and 6, and the Kola–Panigrahi conjecture for k = 5

**Source.** O. Togni, arXiv:2610.25863v2, Conjecture 1: for all k, m ≥ 1 there is an n₀ such that λ^m_k(P_n) = ⌈(k+1)²/2⌉·m − 1 for every n ≥ n₀. The case m = 1 was posed by Kchikech, Khennoufa and Togni in 2007.

**Prior work (audited 19 December 2026).**
- **k = 1, 2:** Togni.
- **k = 3, every m:** [Shunpei Shimizu, 21 October 2026](https://zenodo.org/records/23521039), by a tiling and rigidity argument, for n ≥ 9216m² + 320m; and again [Salem Levinstein, 25 November 2026](https://zenodo.org/records/24536068), Theorem 3. Our k = 3 proof below is a later, independent confirmation. The case k = 3, m = 1 was known long before.
- **Upper bound for every k, m and n:** Levinstein, Theorem 1. [google-deepmind/formal-papers-2026](https://github.com/google-deepmind/formal-papers-2026/tree/main/arxiv/2610.25863) has Lean proofs of the cases k = 1, 2 and of the upper bounds through k = 5.
- **k = 4, m = 1:** [Atta and Sinha Mahapatra (2015)](https://link.springer.com/chapter/10.1007/978-81-322-2250-7_50) claimed an optimal labelling from seven vertices on; their [erratum](https://link.springer.com/content/pdf/10.1007/978-81-322-2250-7_88.pdf) (p. E2) withdraws the optimality claim, and its exact table stops at n = 7. [Chartrand, Nebeský and Zhang (2004)](https://bibliotekanauki.pl/articles/743194.pdf), p. 20, state the value 12 for every n ≥ 13, with the case analysis omitted. We therefore do not claim this case as new; our Lean proof supplies a checked lower bound.
- **Short paths, m = 1:** [Saha et al.](https://dergipark.org.tr/en/download/article-file/1092981) give exact values in bounded ranges, up to n = 12 for k = 4 and n = 17 for k = 6.
- **k = 5, m = 1:** the value 17 for every n ≥ 18 is the case k = 5 of a conjecture of Kola and Panigrahi (2013), restated as Conjecture 2 of [Niranjan and Kola (2022)](https://ese-journals.unisalento.it/index.php/notemat/article/download/26049/21548). The upper bound is due to Chartrand, Nebeský and Zhang (2004, Theorem 4.2). [Saha et al.](https://dergipark.org.tr/en/download/article-file/1092981) prove the lower bound 16 for n ≥ 13.
- **Registration:** [trureturing issue 20194](https://github.com/the-omega-institute/trureturing/issues/20194) (22 October 2026) lists the whole conjecture as a target. No proof was posted there when we checked.

**What is new here.** Two things, as far as the audit found.

*1. The matching lower bounds for k = 4 and k = 6.* With the known upper bounds, Conjecture 1 holds for k = 4 and k = 6:
- λ^m_4(P_n) = 13m − 1 for m ≥ 2 and n ≥ 104m + 223, and λ_4(P_n) = 12 for m = 1 and n ≥ 13;
- λ^m_6(P_n) = 25m − 1 for m ≥ 2 and n ≥ 600m + 2268, and λ_6(P_n) = 24 for m = 1 and n ≥ 25.

The audit found no earlier proof for any m ≥ 2, or for k = 6 with m = 1. For k = 4 with m = 1, see the note above.

*2. The lower bound 17 for k = 5, m = 1 and every n ≥ 18*, checked in Lean. With the known upper bound it proves the Kola–Panigrahi conjecture for k = 5: λ_5(P_n) = 17 exactly from n = 18 on. Conjecture 1 for k = 5 and m ≥ 2 remains open.

**What is checked, and how.**

| Lower bound | Trust level |
|---|---|
| k = 4, 5 and 6, m = 1 | **Lean** (`lean/RadioPath.lean`: `radio4_lower`, `radio5_lower`, `radio6_lower`; axioms `propext`, `Quot.sound`). The file also confirms the known bound for k = 3, m = 1. |
| **k = 4 and k = 6, every m ≥ 1**, with the upper bounds | **Lean** (`lean/all-m/Togni.lean`: `togni4`, `togni6`; axioms `propext`, `Classical.choice`, `Quot.sound`). The statement uses Mathlib's own path distance. `Restate.lean` proves it again in plain integers. There is also a written proof (PROOFS.md §2) with certificates of 1,189 and 224,509 states |
| k = 3, all m (confirmation only) | Written proof (PROOFS.md §3) plus a 23-state certificate. Only the finite certificate is in Lean (`lean/K3Cert.lean`), not the geometric argument. |

**Idea for even k.** Draw each label as a point in a (vertex × label) strip. The discrete L1 balls of radius k/2 around the points are disjoint, so a labelling with a smaller span would need them to cover the strip almost completely, including its edges. The certificate shows that each edge wastes too much area. Averaged along a long path, the waste is at least 7/4 cells per column for k = 4 (more than 3/2 is needed) and 21/8 for k = 6 (more than 5/2 is needed). A single column can waste less.

**Run the Lean proof:** `FC=/path/to/mathlib-project lean/all-m/build.sh` (Lean 4.33.1, about 4 minutes, 4.5 GB). It was also rebuilt from clean on a second machine, with the same result.

**Checks on the written proof.** Two separately written programs accept every certificate (`check/check1.py`, `check/check2.c`), and so does a third written by an AI referee (`audit/refcheck.py`). Deliberately broken certificates are rejected. Two AI referees, from different vendors, went through the written proofs for k = 4 and k = 6 line by line (`audit/AUDIT.md`, `audit-astra/AUDIT.md`). Both found the results sound; the wording corrections from the second have been made. Where the first audit treats k = 4, m = 1 as settled in 2015, the prior-work note above replaces it. No human mathematician has checked this, and it is not peer reviewed.

**Open.** k = 5 for m ≥ 2 and every k ≥ 7. For k = 8 the same method needs edge waste above 7/2, and our estimate is about 3.5, too close to call.

Proofs are in [PROOFS.md](PROOFS.md); re-run commands are in [REPORT.md](REPORT.md).
