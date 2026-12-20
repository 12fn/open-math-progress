# Referee audit of irregular domination on paths

**Verdict — SOUND WITH GAPS.** The inequality and both infinite disproof ranges are sound. The original Lean file passes. The gaps concern the statement of the conjecture, the scope of the definition and the evidence supplied for finite computations. None reverses the lower bound. The README correctly leaves the exact formula open.

For the paper's parameter, Conjecture 6.2 holds exactly at **4 through 26 and 28, 30, 32, 34, 36, 38**. This classification uses the paper's exceptional predictions at 6 and 10. It combines the submitted theorem with finite search. The minimum at 27 is **16** under either zero rule.

## Source and definition

There was no local copy at intake. I started from REPORT.md §4, fetched only [Mella and Pasotti, arXiv:2410.04782v1](https://arxiv.org/pdf/2410.04782v1), and checked the PDF text directly. All paper references below are to that version. The journal numbering and the priority claims in README.md:5 and REPORT.md:30–32, 103–108 remain unverified under the network limit.

On [pp. 1–2](https://arxiv.org/pdf/2410.04782v1#page=2), coverage means equality of distance with the label. Definition 1.1 takes a set of size k with “distinct non-negative labelings that covers every vertex of V”. Immediately afterward the authors assume “there exists a vertex v ∈ S labeled by 0”. Distinctness makes it unique. Proposition 2.2 on p. 3 uses this convention and requires positive-labelled vertices to receive coverage. Section 5 on p. 13 defines the path by n vertices with successive edges. Proposition 5.5 gives existence for positive n other than 2 and 3, so the minima used in the conjecture exist.

[Conjecture 6.2 on p. 17](https://arxiv.org/pdf/2410.04782v1#page=17) starts at n = 4. Its prediction is

$$
 C(n)=\begin{cases}
 \lceil(n+1)/2\rceil & n\in\{6,10\},\\
 \lceil(n+3)/2\rceil & \text{otherwise}.
 \end{cases}
$$

| Test | Finding at lean/MomentBound.lean:16–19, 23–60 |
|---|---|
| Label domain and irregularity | `S : Finset (Fin n)` gives distinct sources. `Set.InjOn L S` assigns different natural numbers on S. Values off S have no effect. No consecutive-label rule, degree condition or extra irregularity condition occurs in the paper. |
| Who receives coverage | `∀ w : Fin n` includes S. Each w needs at least one source. Multiple hits are legal. A positive-labelled source needs coverage from another source. |
| Which vertices count | `G.dist v w = L v` gives an exact sphere. Neither an open nor a closed ball implements this rule. A source covers itself precisely when labelled 0. Zero covers just that vertex. No separate open or closed neighbourhood condition applies. |
| Distance | `Fin n` shifts the paper's indices by one. `walk_le` bounds displacement by walk length. `exists_walk` constructs the monotone walk. `path_dist` proves distance equals absolute index difference. There is no endpoint wraparound. |
| Which zero rule | On paths, `IsEIDS` captures the literal Definition 1.1. The paper's standing convention additionally needs `∃ v ∈ S, L v = 0`. Every paper labelling satisfies the weaker predicate, so a universal lower bound transfers. A witness without zero would fail to give the corresponding upper bound. Positive-only irregular domination is also covered whenever defined. |
| Very large labels | Remark 2.1 on p. 3 discusses values up to the diameter. Lean imposes no upper cutoff. A larger value covers nothing and is removable in a minimum. Even reading the remark as a restriction only narrows the paper's class. |

Two checks against possible misreadings of the source are useful. In the proof of Theorem 5.7 on p. 15, the sentence excluding $P_4$ contradicts the explicit $[3,1,0,2]$ in Proposition 5.5 and the paragraph following Corollary 5.8. The witness works. On p. 16 the printed lists for orders 23, 24, 25 have lengths 22, 23, 24. The corresponding optima check out independently.

## Issues in the submission

Locations refer to the original files. Severity reflects the impact on the stated result or its reproducibility.

| Severity | Location | Reason and correction |
|---|---|---|
| Moderate | README.md:3, 24, comp/table.sh:7, data/gamma_a_4_23.out and data/gamma_e_4_34.out, lines 3 and 7 | The displayed single formula omits the exceptions and the domain. The raw ceiling gives 5 and 7 at 6 and 10. The paper predicts 4 and 6 and is correct there. Use the piecewise statement above, as comp/moment_bound.py:9 already does. The equality list on README line 24 is correct for this repaired statement. |
| Moderate | README.md:3, 24, REPORT.md:21–24, 52–54, data/gamma_a_4_23.out:1 | State the mandatory zero up front. The optional-zero comparison omits order 4. The labelling $[3,1,\_,2]$ has no zero and gives 3 rather than 4. Within the reported range through 52 the two minima differ exactly at 4, 40 and 44. Thus switching conventions also **loses** an equality at 4. |
| Moderate | README.md:20–21, REPORT.md:5–7, 23–26, 63–68, data/gamma_e_35_60.out:19 | The report labels the range through 54 as two programs, while its own details give one plus the lower bound at 53–54. The C output stops after 52 with an explicit non-verdict at 53. Only data/ilp_47_52.out is present for SCIP. Neither optional-mode log named on line 68 is present. The package alone lacks a second recorded run at the five exceptional failures and has no original 53–54 witnesses. Limit the range to n ≥ 4, distinguish the evidence types and supply the missing records. My independent runs confirm the numbers. |
| Moderate | REPORT.md:70–74, data/pairs_55_100.out:1–11, data/pairs_plus1.out:11–12, 14, 18, 21–22 | Of the eleven claimed equalities beyond 54, only 56, 58, 59, 61 and 63 have stored witnesses attaining LB. For 65, 67, 69, 74, 76, 78 the saved witnesses cost LB + 1. My new witnesses attain LB at all six. The weaker README.md:22 claim is fully supported. The original separate bulk verifier is absent. |
| Low | README.md:13 | Distinct sources and radii alone do not guarantee distinct targets. In the valid $P_5$ list $[3,0,2,1,\_]$ the two double hits share the last vertex. Mention assigning each target once before summing. REPORT.md:36–38 already does this. |
| Low | README.md:11, REPORT.md:18–20, comp/moment_bound.py:23–24 | The finite thresholds require the quadratic bound. The linear constant alone does not force failure at 46. The script checks finite ranges ending at 399 and 1999, and Lean proves the two failure ranges. The additional gap thresholds need an all-n justification, supplied below. |
| Low | lean/MomentBound.lean:16–19, 250–252 | The generic graph gloss needs care. Mathlib's SimpleGraph/Metric.lean:202–207, 261 sets distance to 0 for unreachable pairs. On disconnected graphs zero could then cover an unreachable vertex. The path proof excludes this. Also write floor division explicitly in the comment at 250. Lean's natural-number division is correct. |
| Low | REPORT.md:11–16, README.md:20 | Specify positive orders and existence when speaking of minima. At 2 and 3 there is no minimum, although the implication for labellings remains valid. |

The comparison script in comp/moment_bound.py:11–18 reads the working directory. Use `python3 ../comp/moment_bound.py` from data/ to load the submitted results.

## Proof audit

I ran the unmodified file offline with Lean 4.33.1 and the installed Mathlib. All four `#print axioms` commands at lines 272–275 reported just `propext`, `Classical.choice`, `Quot.sound` ([log](replay.log)). The theorems concern arbitrary feasible S and L. Passing to a minimum uses existence separately. No exact finite optimum or general upper construction is in these Lean statements.

1. **REPORT.md:36–38, Lean:146–179.** Choose one coverer $\varphi(w)$ for every target. Its fibres partition the path. Each has at most two vertices. If $a_i$ counts sources with fibre size i then $n=a_1+2a_2$, $k=a_0+a_1+a_2$, so $t=a_2=g+a_0\ge g$. This allows even completely unused sources.
2. **Lines 38–42, Lean:180–206.** A two-element fibre forces $\ell>0$ and both endpoints $c-\ell,c+\ell$ in the path. Different fibres are disjoint. With $x_i=i-(n-1)/2$ for zero-based i, the pair contributes $2x_c^2+2\ell^2$. The formal coordinate is $X=2x$, giving $2X_c^2+8\ell^2$. Sources may themselves be targets.
3. **Lines 40–44, Lean:64–142, 207–219.** Write $A(m)=(m^3-m)/12$. For m ≥ 2 positions of spacing at least one, the two extremes a and b contribute at least $(b-a)^2/2\ge(m-1)^2/2=A(m)-A(m-2)$. Induct from 0 and 1. This proves the estimate implicit in the report even on the half-integer lattice. Summing the full centred progression gives exactly $A(n)$. The sorted t positive labels are at least $1,\ldots,t$ term by term.
4. **Lines 41–46, Lean:198–230.** The union U of double fibres has size $2t$. Applying the estimate to the sources and separately to the complement of U gives

$$
 2A(t)+\frac{t(t+1)(2t+1)}{3}
 \ \le\ \sum_{w\in U}x_w^2
 \ \le\ A(n)-A(n-2t).
$$

   Twelve times the upper bound minus twelve times the lower bound is
   $2t[3n^2-t^2-6(n+1)t-2]$. Since $t\ge g\ge1$, cancellation is valid. The polynomial $t^2+6(n+1)t+2$ is increasing for nonnegative t, so the result follows at g. At $g=0$ the inequality holds directly for positive n. The empty path would violate the unqualified inequality at $n=g=0$, outside the paper and the Lean hypotheses.

5. **Line 48, Lean:232–248.** Completing the square gives $(g+3n)^2\le12n^2-6g-2<12n^2$. Thus $k>(4-2\sqrt3)n$. Since the excess over the ceiling is greater than $(7/2-2\sqrt3)n-2$, it tends to infinity.

### Checking ceilings and the infinite tails

Lean:250–268 uses $\lfloor(n+4)/2\rfloor=\lceil(n+3)/2\rceil$. For a claimed gap of at least h, suppose $k\le\lceil(n+3)/2\rceil+h-1$. Then $g\ge(n-d)/2$ with $d=2h+2$, improved to $2h+1$ for odd n. For the ranges below the right side is positive. Substitution into four times the increasing expression $g^2+6(n+1)g+2-3n^2$ forces

$$
 P_d(n)=n^2+(12-14d)n+d^2-12d+8\le0.
$$

| h | Domain | d | First n tested | $P_d(n)$ there |
|---|---|---|---|---|
| 1 | odd | 3 | 31 | 12 |
| 1 | all | 4 | 45 | 21 |
| 2 | all | 6 | 73 | 45 |
| 3 | all | 8 | 101 | 77 |
| 4 | all | 10 | 129 | 117 |

Each row contradicts the necessary sign throughout its tail because $P_d(n+1)-P_d(n)=2n+13-14d$ is already positive and increases. At 29 and 44 the respective polynomial values are −48 and −24. The quadratic alone permits both predictions.

### Additional referee check using the mandatory zero

This refinement is separate from the submitted Lean proof. Choose $\varphi(z)=z$ at the zero source. Select exactly g of the double fibres, let B be their centres, and let T be the targets outside these pairs. Put $q=|T|=n-2g$. Then $z\in T$ and $z\notin B$. With $M(D)=\sum_{i\in D}x_i^2$,

$$
 2M(B)+M(T)=M(B)+M(B\cup\{z\})+M(T\setminus\{z\})
 \ge A(g)+A(g+1)+A(q-1).
$$

This identity does not require B and T to be disjoint. Relative to $2A(g)+A(q)$ the change is $[g(g+1)-q(q-1)]/4$. Keeping the same label estimate gives the extra necessary test

$$
 2g[3n^2-g^2-6(n+1)g-2]\ge 3[g(g+1)-q(q-1)].
$$

At the conjectured k for 29, 42, 44, the left side minus the right side is respectively −216, −78, −984. The original LB already excludes smaller k. This recovers three finite failures without relying on a solver. At 27 and 40 this check leaves the conjectured size possible.

## Independent search and evidence

[values.csv](values.csv) compares every order from 1 through 120 with the raw ceiling, Conjecture 6.2 and the quadratic lower bound $\mathrm{LB}(n)=4n+3-\lfloor\sqrt{12n^2+18n+7}\rfloor$. A range in a result column is unresolved. The last column records the best zero-required witness in the submitted data, leaving missing entries blank.

| n | Raw ceiling | Paper | LB | Zero required | Zero optional |
|---|---|---|---|---|---|
| 4 | 4 | 4 | 3 | 4 | 3 |
| 6, 10 | 5, 7 | 4, 6 | 4, 6 | 4, 6 | 4, 6 |
| 27 | 15 | 15 | 15 | **16** | **16** |
| 28, 30 | 16, 17 | 16, 17 | 16, 17 | 16, 17 | 16, 17 |
| 29 | 16 | 16 | 16 | 17 | 17 |
| 31 | 17 | 17 | 18 | 18 | 18 |
| 40 | 22 | 22 | 22 | 23 | 22 |
| 42 | 23 | 23 | 23 | 24 | 24 |
| 44 | 24 | 24 | 24 | 25 | 24 |
| 45, 46 | 24, 25 | 24, 25 | 25, 26 | 25, 26 | 25, 26 |
| 53, 54 | 28, 29 | 28, 29 | 29, 30 | 29, 30 | 29, 30 |
| 55, 57 | 29, 30 | 29, 30 | 30, 31 | 31, 32 | 30, 32 |

**Completeness through 58.** I wrote [exhaust.cpp](exhaust.cpp) independently. Its two-argument run reads no tables and uses no moment pruning. In a minimum, every nonzero source must have a private target, since otherwise it could be deleted. Assign the mandatory zero to itself and every other target to one of its coverers. Every source then serves at least one target. The same conclusion holds with zero optional since every source then needs a private target. Thus exactly $g=n-k$ sources serve pairs. Pair radii range from 1 to $\lfloor(n-1)/2\rfloor$, giving the starting k.

At each branch the program chooses a remaining radius, tries skipping it if possible, and tries every free centre with both targets still available. A radius with no legal pair cannot regain one deeper down. Unselected radii remain available for singleton assignments. Separate masks allow a covered vertex to act as a source. A required zero needs an unused source which is also an unassigned target. The singleton recursion tries every free source with a fresh distance to the chosen target and permits any extra coverage. Therefore the first success is optimal. A NO row rejects the indicated assignment pattern, which suffices for minimization even if a padded nonminimal labelling has unused sources.

[search.tsv](search.tsv) records n, zero rule, k, pair and singleton recursion counts, status, then labels in vertex order with −1 for blanks. [check.py](check.py) checks the full sequence of k values and recomputes coverage from absolute differences. It also enumerates raw injections without the pair reduction through 9. There is one label at 1 and no solution at 2 or 3.

**Order 27.** Rows 96–101 reject 14 and 15 and give 16 under both conventions. The separate Python test `check27` ignores singleton constraints entirely. At most 15 sources would require at least 12 disjoint double assignments. Trying every 12-subset of radii 1 through 13 and every legal centre in decreasing radius order produces none. A 16-label certificate from row 98 is

```text
24 _ _ _ _ _ 0 2 _ 7 9 11 8 10 1 3 5 _ _ 12 6 4 14 13 _ _ _
```

This independently confirms the stated prior numerical result. The submitted quadratic alone gives 15 here.

**Stored results.** All 98 gamma witnesses, 6 SCIP witnesses and 71 successful pair-search rows passed direct verification. The gamma values match the independent search under their respective zero conventions at every order 4–52. The pair rows cover 62 different orders. I ignored six UNKNOWN rows and one killed run when drawing bounds. The nine printed LP values in data/lp.out have the reported floors for g. At 100 the printed 46.0084 differs from the real root 46.008596 by less than 0.002. This checks the reported numerical comparisons only. I did not rerun the LP or SCIP.

**Beyond 58.** [large.tsv](large.tsv) contains independent mandatory-zero witnesses for every order 59–120. These include 60 labels at 109, 62 at 113, 65 at 118 and 66 at 120. [large.py](large.py) records successful search settings. Four runs restrict pair radii and centres to speed up witness discovery. Only positive certificates are used. With the two inequalities above, the required-zero value is determined for 4–82 and at every subsequent order through 120 except **83, 94, 96, 107, 109, 111, 118, 120**. Each of these lies in $\{\mathrm{LB},\mathrm{LB}+1\}$. This finite evidence does not yield an all-order construction.

## Reproduction

Run from this directory. The compiled searches are single-threaded. The last command alone checks the stored witnesses and comparisons. Reproducing negative verdicts requires running the exhaustive search, which took about 157 seconds here. A second run produced an identical search log. Use ordinary Python 3 without optimization.

```bash
export TMPDIR="$PWD" PYTHONDONTWRITEBYTECODE=1
g++ -O3 -std=c++17 exhaust.cpp -o exhaust
./exhaust 1 58 > search.tsv
g++ -O3 -std=c++17 -DWIDE exhaust.cpp -o wide
python3 large.py > large.tsv
python3 check.py
```

The [check log](checks.log) includes the optional PDF check. To repeat it, pass the v1 PDF to `python3 check.py /path/to/2410.04782.pdf` with `pdftotext` installed. The script checks the file hash first. For the offline Lean run, use `bash replay.sh` separately. It reads existing compiled dependencies directly. On another machine set `LEAN_BIN` to the Lean executable and `LEAN_PKGS` to the directory containing the prebuilt Mathlib and dependency packages.
