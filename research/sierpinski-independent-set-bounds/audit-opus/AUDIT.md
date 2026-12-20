# Adversarial audit: Chang–Chen–Yan (7.1)–(7.2) for every d ≥ 1, m ≥ 1

**Auditor:** Opus (adversarial referee), 2026-12-20. I worked offline, apart from `pip install mpmath` into
`audit-opus/venv`. I did not re-read the source PDF.

## Verdict: **SOUND**

I could not break it. The proof in `proof.md` is complete, elementary and uniform in d. I checked it line by line and found no gap.
My own recursion reproduces brute-force counts on real gasket graphs. High-precision numerics confirm (7.1) for d = 1..12 and m = 1..6.
The only thing I could not re-verify offline is the transcription of the source definitions. That is a fidelity caveat, not a math gap; see issue 1.

## 1. Definitions and recursion vs the quoted source

- Here is the transcription, taken from proof.md's quote:
  - f is the count with every outer corner empty.
  - g has one specified corner occupied and the rest empty.
  - s has every corner occupied except one specified corner.
  - t has every corner occupied.
  - α = g/f and ζ = t/s, and z = lim ln M_n / v(n) with v(n) = N(N^n+1)/2.

  This is the natural d-dimensional analogue of CCY's 2D Lemma III.3 (f, g, h, t with ζ = t/h). The "t₄" in the prose is plausibly a typo for t_d.
  I **could not re-open the arXiv/Filomat text offline** to confirm the quotes, so this is the one unverified link.
- Gasket construction: d+1 copies, with corner j of copy i identified with corner i of copy j. The vertex count is V_n = N(N^n+1)/2.
  `brute.py` builds SG_d(n) geometrically and independently of this, from integer barycentric subdivision of the simplex, and asserts that V_n matches.
- The gluing operator G and R_i(S,T) match the geometric construction. My recursion (`gasket_rec.py`) implements w_{n+1}(k) = Σ_{graphs T on N labels} ∏_i w_n([i∈S] + deg_T(i)).
  It uses a vertex-elimination DP and does not use the matching formula or any of the sweep's code.

## 2. Proof, line by line

| Step | Check |
|---|---|
| w₁(S) = I_{N−|S|} (matchings avoiding S) | Correct: w₀(S) = [|S| ≤ 1] forces T to be a matching on A∖S. |
| (2): n + r_n ≤ r_n² ≤ n+1+r_n | Re-derived. r_{n+1}² − r_{n+1} = (n+1)(r+n+1)/r². The lower half needs r² ≤ r+n+1. The upper half: (n+2)(r+n) − (n+1)(r+n+1) = r − 1 ≥ 0. |
| r_n nondecreasing implies I log-convex implies w₁ log-supermodular | Correct. I checked the index bookkeeping c = N−|S∪U|, b = N−|U|, k = |S∪U|−|S|, with c ≤ b. |
| Products composed with R_i stay LSM | Correct. Each output bit of R_i is a single input bit, so R_i is a lattice homomorphism. |
| Marginalising one bit preserves LSM | Correct. This is the standard 1-bit Ahlswede–Daykin argument. u, v ≤ X and uv ≤ XY give u+v ≤ X+Y. |
| Monotone (nonincreasing) and positive are preserved | Correct. Only copy i's factor changes when i is added. |
| (3): α ≤ w(S∪i)/w(S) ≤ ζ ≤ 1 | Correct. LSM applied to (S,{i}) and to (S∪{i}, A∖{i}). |
| α_{m+1} ≥ α_m and ζ_{m+1} ≤ ζ_m, via the termwise ratio bound in G | Correct. |
| Gh(∅) = f^N(1+r²)^C for geometric h | Correct, since Σ_i deg_T(i) = 2|T|. |
| B_{m+1}(a^N(1+r²)^C, r) = B_m(a, r) | Correct. 2C/N^{m+2} + 1/N^{m+1} = 1/N^m uses 2C = N(N−1). |
| Nesting, and width ≤ ln 2/N^m | Correct, since ζ ≤ 1. |
| Limit: f ≤ M ≤ 2^N f; a_m → z | Correct. |

**Handling of "every d":** the argument is uniform. Only N ≥ 2 is used, and there is no cut-off or finite table. d = 1 (the path, C = 1) is included and the numerics confirm it.
The Lean development and the sweep's certificate are supplementary. I did not re-run Lean.

## 3. My own computation

All runs used `systemd-run --user --scope -q -p MemoryMax=6G taskset -c <core>`.

- **`brute.py`** (output in `brute.out`) counts independent sets with every one of the 2^N pinned corner patterns on actual graphs. The cases were:
  - d = 1, n ≤ 5;
  - d = 2, n ≤ 3;
  - d = 3 and d = 4, n ≤ 2;
  - d = 5, 6 and 7, n = 1.

  **All match** the recursion exactly. Every pattern with the same |S| gave the same count, which confirms the corner symmetry the recursion relies on.
- **`cert_cross.py`**: all 20/20 rows of the sweep's `checks/certificate.json` (d ≤ 5, m ≤ 4) equal my exact integers. The sweep's own `checks/verify.py` also re-runs OK.
- **`bounds_hp.py`** (outputs in `hp_*.out`) uses fixed-point arithmetic at 2^−1600 with mpmath logs at 480 digits.
  - Double precision is useless here: U_m − L_m shrinks roughly doubly-exponentially, to about 1e−90 at d = 12, m = 6.
  - For each d = 1..12 it checks:
    - L_m ≤ L_M ≤ U_M ≤ U_m;
    - U_m − L_m ≤ ln 2/N^m;
    - L nondecreasing and U nonincreasing over all precision-resolvable stages;
    - r_k monotone at every stage.
  - Results:
    - **PASS for every d = 1..12 and m = 1..6.**
    - For example, at d = 12, m = 6: z − L₆ ≈ 2.7e−92 and U₆ − z ≈ 8.6e−91.
    - At d = 5, z = 0.26019522164801460028…, which lies inside the sweep's certified interval.
  - **Independent enclosure** of z that does not use CCY's bounds: z ∈ [a_n, a_n + ln 2/N^n]. This follows from 1 ≤ G(w/f)(∅) ≤ 2^C, which holds because w(S) ≤ w(∅) by deleting occupied corners. Using it, (7.1) is **decisively** confirmed, independently of the theorem, for:
    - all m ≤ 6 when d ≤ 9;
    - m ≤ 4 when d = 10;
    - m ≤ 3 when d = 11, 12.

    The remaining (d,m) cells have margins below that enclosure's resolution at the stages I could afford. There they are confirmed only via nesting against L_M, U_M at M ≥ 12, which is consistent but uses the theorem's own structure.

## Issues

| # | Location | Severity | Issue |
|---|---|---|---|
| 1 | proof.md "Statement and conventions"; RESULT "Exact result" | Minor (fidelity) | The source definitions are not verifiable offline. These are the meaning of s_d as all-but-one-specified-corner, t_d as all corners, and the "t₄" typo reading. If the source meant something else (e.g. s_d summed over choices of the empty corner), the theorem would be about a different expression. The sweep's reading has the same structure as CCY's 2D Lemma III.3 (zeta = t/h). I did not re-open that lemma either, but the risk looks low. |
| 2 | proof.md "The gluing operation" | Cosmetic | The bijection between independent sets and the (S,T) decompositions is asserted in two sentences. It is correct, but a referee would want "every vertex lies in some copy; shared vertices are exactly junctions" stated as a lemma. `brute.py` confirms it numerically. |
| 3 | RESULT "Trust" | Cosmetic | The phrase "z = sup L_m = inf U_m" is correct. However, U_m − L_m decays roughly doubly-exponentially in practice, far faster than the stated ln 2/N^m bound. That bound is valid but very loose and could be noted. |
| 4 | RESULT "Priority" | Note | Not independently checkable offline. The proof is short and standard (LSM plus four-functions), so a prior proof somewhere is plausible. |

No gaps in the mathematics.
