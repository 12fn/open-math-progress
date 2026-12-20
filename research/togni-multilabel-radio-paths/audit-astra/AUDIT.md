# Adversarial audit of the path lower bounds

**Verdict — SOUND** for the claimed eventual equalities at $k=4,6$, for each positive integer $m$, under Togni's intended set definition. Both lower bounds survive. The short-path span sentence is false as written, and Lemma 1 needs a positive-denominator convention. Neither changes the claimed inequalities or thresholds.

| $k$ | Eventual value | Sufficient $n$ in README, $m=1$ | Sufficient $n$ in README, $m\ge2$ |
|---|---|---|---|
| 4 | $13m-1$ | 13 | $104m+223$ |
| 6 | $25m-1$ | 25 | $600m+2268$ |

I checked [PROOFS.md](../PROOFS.md) §§0–2, the corresponding [README.md](../README.md) claims and the single-label bridge. Line numbers below refer to those files in the supplied snapshot. I used local files, fresh code and an installed Lean toolchain. No git or network. The $k=3$ result is confirmation only. I checked its status and the numerical §1 table entry, without refereeing the geometry in §3.

## Issues and fixes

| Location | Severity | Finding and effect |
|---|---|---|
| PROOFS 86–91, especially 87 | Low, false auxiliary assertion | Replace “with span sm - 1” by “with span **at most** sm - 1”. On $P_1$ the displayed construction has span $s(m-1)$, even zero if $m=1$. It hits $sm-1$ first at $n=6,8$ respectively. The upper inequality is sufficient for eventual equality. |
| PROOFS 25–37, 56–60 | Low for these results, necessary hypothesis in general | Specify $p\in\mathbb Z, q\in\mathbb Z_{>0}$. A rational value alone does not determine the sign or scaling of the coefficients in (1). With unrestricted negative denominators even Theorem B can fail. See the counterexamples below. Both files use positive integer denominators. |
| PROOFS 11–18, 59–62 | Low, implicit normalization | State that subtracting the least used label puts *every* labelling of span **at most** $H-1$ inside the $H$ rows. Replace “of span” by “of span at most” in the exclusion. The proof already excludes the entire box. |
| README 28 | Low, potential misreading | Say “on average over the $n+2r$ horizontal positions of each boundary strip”. Literal pointwise waste is false. The $m=2$ witnesses in the last lines of [v42.txt](v42.txt) and [v62.txt](v62.txt) completely cover Bot at $x=7$ and $x=10,23$, respectively. Lemma 1 alone gives a finite endpoint correction. The padding argument below proves even the stated average without that correction. |
| PROOFS 84, README 34, REPORT 121–156 | Low, reproducibility | This snapshot lacks the referenced `comp/`, `mkradio.py`, `paper/` and `lean/gen_k3.py`. The report's later `D=$PWD/lean` would also start under `check/` if the commands were run continuously. Regeneration by those instructions is unavailable here. Verification needs none of these missing programs. |
| PROOFS 23–50 and cert/ | Informational | The inequality is explained, but I found no stand-alone on-disk format specification in the project Markdown. I give the exact interpretation checked below. Even a different serialization convention would leave a verified proof if the interpreted table satisfies every required transition. |

The README’s stated values and sufficient lengths stand.

## Paper and quantifiers

I read the 14-page local PDF of Olivier Togni, *On Multi-label radio Labelings of Graphs*, **arXiv:2610.25863v2**, marked 6 November 2026 on the arXiv stamp. It was available at review time under `an external cache` outside the supplied folder. Its SHA-256 was `f7975cbbb5c9fdb7a7bb16dd87daf8747798b1df75197d9d2469144808aef165`. I used `pdftotext -layout` locally. The external cache path later disappeared. The following are the source details needed to check the interpretation.

* **Abstract, p. 1 and Definition 1.1, p. 2.** The abstract explicitly says “a set of m integer labels”. Definition 1.1 allows equal vertices, excludes only $(x,c_x)=(y,c_y)$, and requires $|c_x-c_y|\ge k+1-d_G(x,y)$. On the same vertex any two distinct labels must therefore differ by at least $k+1$. Between different vertices the condition is on **every** cross pair, including equal label values. Values can repeat at distance $k+1$ or greater. The span is the maximum used value minus the minimum used value.
* **Source ambiguity, informational, Definition 1.1.** The printed codomain $\mathbb N^m$ in isolation could suggest a tuple allowing repetitions. The pair exception alone would then let one repeat a single value $m$ times, defeating the conjecture for $m>1$. The abstract, sentence immediately after Definition 1.1, use of $mn$ ordered labels in Proposition 2.3, and size-$m$ sets in Proposition 4.1 settle the intended reading. PROOFS 15–17 correctly makes it explicit. The zero-based convention is consistent with Figure 1 and Proposition 4.1.
* **Path and conjecture.** Proposition 4.1, p. 9 uses $v_0,\ldots,v_{n-1}$ with consecutive adjacency. Proposition 4.2, p. 10 is the eventual $5m-1$ lower bound. Proposition 4.4, pp. 12–13 gives the $8m-1$ upper bound. Section 5, p. 13 suggests $d=5$ for $k=4$. Conjecture 1 on that page has quantifiers $\forall k,m\ge1\ \exists n_0\ \forall n\ge n_0$ and value $m\lceil(k+1)^2/2\rceil-1$. No uniformity of $n_0$ in $m$ is required.

## Line audit

### PROOFS 3–21, model

Lines 3–7 identify the correct reference and distinguish written arguments from finite checks. At 11–17 use the normalization above. Distances in $P_n$ are $|i-j|$, so the radio constraint is exactly pairwise Manhattan distance at least $k+1$ on the plotted points. In reverse, read the $m$ distinct heights in each column as its label set. This proves both directions, including within-column spacing. At 18, $sm-1$ rows correspond to span at most $sm-2$, with no need to use the end rows. At 20–21 a restricted column may be empty or have fewer than $m$ entries. Retaining that freedom is essential for the certificate domain and for padding.

### PROOFS 25–50, Lemma 1

For 25–29 take the integer convention in the issue table. Write $A_i=(c_i,\ldots,c_{i+k-1})$ and $u_i=\mathrm{wt}(c_i)$. At 31–37 the nonnegative integer slack is
$$
 t_i=\phi(A_{i-k+1})-\phi(A_{i-k})-q u_i+p.
$$
Summation gives the **identity**
$$
 q\sum_{i=k}^{n-1}u_i=p(n-k)+\phi(A_{n-k})-\phi(A_0)-\sum_{i=k}^{n-1}t_i .
$$
The potential difference is at most $\Phi$. Divide by $q>0$ and add at most $k w_{\max}$. This gives exactly $C_b=k(w_{\max}-p/q)+\Phi/q$ with a **minus** sign on the slack sum. At $n=k$ both sums are empty and the two states coincide.

At 39–41 deleting points preserves all inequalities, and reflection $y\mapsto H-1-y$ preserves distances. The maximum horizontal range is $k$. At 43–50 the independent finite check below agrees with the entire numerical table. The proof only uses the two even cases in question.

**Why the sign matters.** Without a convention on $q$, set $p=0,q=-1$. For Lemma 1 use $k=2,R=3$, unit weights and $\phi=-\mathrm{wt}(\text{last column})$. Inequality (1) holds since the source potential is nonpositive. Now $w_{\max}=\Phi=1$. At $n=k$ the valid columns $\{0\},\{2\}$ have weight 2 while the claimed bound gives 1. For Theorem B use the actual $k=6,c=16$ weights and $\phi=0$. Every transition passes the signed inequality. Then $\omega=19,C_b=426$, and $m=2$ gives $E=954$ and denominator 33. The theorem would exclude $n=30$, yet [v62.txt](v62.txt) supplies a span-48 example. Neither attack applies to $q=4,8$.

### PROOFS 54–72, Theorem B

* **54–60.** For $k=2r$, shells have sizes $4j$ for $1\le j\le r$, so $s=1+2r(r+1)$. $H=sm-1\ge s-1\ge2r$, and $H\ge2c$ implies $H\ge c+r=R$. The boundary projections are well-defined. The hypothesis on $\omega$ makes $\delta=2\omega-2r+1>0$.
* **62–64.** A shared lattice cell would put two distinct centres within $2r=k$, including if the centres have the same first coordinate. Thus there are exactly $smn$ covered cells. The inclusive coordinate ranges of $X$ have lengths $n+2r$ and $H+2r$. End balls are never clipped horizontally.
* **64–65.** The last bottom row is $c-1$, the first top row $H-c$. Their difference in increasing order is $H-2c+1\ge1$. At equality $H=2c$ the strips are adjacent and share no row. At $H=2c-1$ exactly one row is counted twice. Each strip has $c+r=R$ rows and $(n+2r)R$ cells. The two sets of **centres** can overlap in general. A single ball may contribute to both strips because the two sets of **counted cells** are disjoint.
* **66–67.** A ball meets Bot iff $y-r\le c-1$, equivalently $y\le R-1$. Its lowest cell is at least $-r$. Each vertical offset $d\in[-r,r]$ with $y+d<c$ contributes $2(r-|d|)+1$ cells. This yields precisely the claimed weights. Reflection gives the same count for Top. The disjoint balls justify summing contributions.
* **68–72.** Remove a lower bound on the holes in **each** strip from the whole box. Even a negative lower bound is safe. The remaining upper bound on covered cells is
$$
 (n+2r)(H+2r-2R)+2n p/q+2C_b
 =n(H+2r-2\omega)+2r(H+2r-2R)+2C_b.
$$
Thus $E=2r(H+2r)-4rR+2C_b$, also $2r(H-2c)+2C_b$. Subtract $smn$ using $H=sm-1$. Feasibility requires $n\delta\le E$, so the exclusion is **strictly** $n>E/\delta$. There is no extra factor of $n+2r$ on the $p/q$ term of Lemma 1.

### PROOFS 74–80, arithmetic

| Quantity | B4 | B6 |
|---|---:|---:|
| $r,s,c,R$ | 2, 13, 8, 10 | 3, 25, 16, 19 |
| $p/q, w_{\max},\Phi$ | 33/4, 26, 74 | 131/8, 71, 437 |
| $\omega,\delta$ | 7/4, 1/2 | 21/8, 1/4 |
| $C_b$ | 179/2 | 3059/8 |
| $E$ | $52m+111$ | $150m+2267/4$ |
| $E/\delta$ | $104m+222$ | $600m+2267$ |
| First integer excluded by this estimate | $104m+223$ | $600m+2268$ |
| $H$ at $m=1$ versus $2c$ | $12<16$ | $24<32$ |
| $H$ at $m=2$ versus $2c$ | $25\ge16$ | $49\ge32$ |
| Bot and Top rows at $m=2$ | $[-2,7]$, $[17,26]$ | $[-3,15]$, $[33,51]$ |
| $E$ and first excluded $n$ at $m=2$ | 215, 431 | 3467/4, 3468 |

For B4 the box contribution is $4(13m-17)$, then add 179. For B6 it is $6(25m-33)$, then add $3059/4$. In each case the $m=2$ test passes with room to spare and $H$ increases thereafter. At one less than the printed threshold the last inequality alone permits equality. The $m=1$ cases genuinely need a separate argument with these parameters.

### PROOFS 82–99, closing the two cases

**82–84.** [RadioBase.lean](../lean/RadioBase.lean) 11–12 quantifies over all $i<j<n$. The sum of two truncated subtractions is the absolute difference. The single label per vertex means no within-vertex comparison is missing. Lines 15–26 enumerate labels below the alphabet size and keep a recent history. Lines 28–91 prove the direction needed for rejection, namely any valid labelling makes the search succeed on every required prefix. Lines 94–103 subtract a common lower endpoint. An arbitrary finite labelling extends harmlessly to a function on the naturals. At 105–119 the first-label split uses $k\ge1$. [Radio6Parts.lean](../lean/Radio6Parts.lean) covers first labels 0 through 23. [RadioPath.lean](../lean/RadioPath.lean) 10–41 and 47–54 exclude 12 rows at length 13 for $k=4$, and 24 rows at length 25 for $k=6$. The independent direct search below gives the same exclusions and witnesses at one vertex less.

**86–92.** For $a=0$ the integer multiplying $s$ must be nonzero, so the difference is at least $s\ge k+1$. For $1\le a\le k$ order the vertices by index and take the distance of $da$ to $s\mathbb Z$. The minima are $(5,3,2,6)$ against $(4,3,2,1)$ and $(7,11,4,3,10,8)$ against $(6,5,4,3,2,1)$. Larger $a$ is automatic. The construction always uses zero, and the largest possible value requires $di\equiv-1\bmod s$. First such indices are 5 and 7, explaining the short-path correction.

**94–99.** These upper and lower inequalities match with exactly the advertised quantifiers. For the $k=2$ consistency check, $R=4,c=3,r=1$, $\omega=2/3$, $C_b=8$, $E=10m+2$ and $\delta=1/3$. Thus $m\ge2$ and $n\ge30m+7$ suffice for this reproof of the corresponding part of Proposition 4.2.

### Independent check without endpoint constants

The conclusion of Theorem B can also be checked without $w_{\max}$, $\Phi$ or $C_b$. Start at the state consisting of $k$ empty columns, append the $n$ projected columns and then append $k$ empty columns. Every step is legal since adding empty columns creates no pairs. The final state equals the initial one. Summing (1) on this closed walk gives
$$
 q\sum_i u_i\le (n+k)p.
$$
The enlarged box has width $n+k$, so **each** strip has at least $(n+k)\omega$ holes in total. The disjointness argument now gives
$$
 smn\le(n+k)(H+k-2\omega)=(n+k)(sm-\delta),
 \qquad n\le ksm/\delta-k.
$$
For $m\ge2$ this gives the even stronger sufficient lengths **$104m-3$ and $600m-5$**. This is a cross-check derived here. It uses the same finite inequalities, and the original constants also work. [stress.py](stress.py) checks both sums and counts cells explicitly on 102 valid prefixes, including $n=k$. It separately probes end-centred balls at $H=s-1,2c-1,2c,2c+1,2s-1$. See [stress.log](stress.log).

## Independent certificate audit

[boundary.py](boundary.py) is a fresh verifier. I used §1, the mathematical weights in §2 and the supplied data files. I did not use any project checker, prior referee implementation or stored acceptance result to verify the certificates.

* **Format.** First line `k K rows R p P q Q weights w0 ... w(R-1)`, second line `states N`, followed by exactly $N$ records of $k$ decimal masks in left-to-right order and one integer potential. Bit $y$ means row $y$. Keys must be unique and masks in $[0,2^R)$. No special order or potential origin is required.
* **Exhaustion.** I make one conflict graph on **individual cells** of the $(k+1)\times R$ rectangle. Bit $xR+y$ represents $(x,y)$. Distinct cells conflict precisely at Manhattan distance at most $k$. Recursively emit the current subset and branch on its next least remaining bit, erasing that bit, earlier bits and all conflicts. Every valid subset is emitted once by its increasing list of bits. This includes the empty window, within-column restrictions and pairs at horizontal distance exactly $k$.
* **Domain and inequality.** Low $kR$ bits encode the source, right shift by $R$ gives the destination. Check both lookups and every signed slack with Python integers. Every valid state must occur with empty final column. Equality with that independently generated domain excludes both extra and missing keys. Every valid last column occurs with an empty prefix. Its largest weight therefore gives the true $w_{\max}$. The program enumerates ball cells to recompute weights, checks the advertised parameters and ranges, and derives thresholds with exact fractions. It never uses claimed state or transition counts to stop the search.

| $k$ | Weights in increasing row order | Columns | States | Transitions | Zero slack | Slack range | Violations |
|---|---|---:|---:|---:|---:|---:|---:|
| 4 | six 13s, 12, 9, 4, 1 | 26 | 1,189 | 4,680 | 2,758 | 0–33 | 0 |
| 6 | thirteen 25s, 24, 21, 16, 9, 4, 1 | 133 | 224,509 | 1,118,097 | 785,651 | 0–148 | 0 |

[boundary.log](boundary.log) contains input hashes and all recomputed constants. A second enumeration, [oracle.py](oracle.py), constructs columns from ordinary combinations of rows and intersects sets of pairwise compatible columns. It independently gives populations by width of $26,105,346,1189,4680$ and $133,841,3299,12141,49261,224509,1118097$. See [oracle.log](oracle.log).

**Adversarial inputs.** [corrupt.py](corrupt.py) sends mutated bytes through the same parser and verifier. For **each** certificate all 18 intended failures were rejected for the expected reasons. These include wrong dimensions, zero and negative denominators, both directions of changing $p$, a changed weight, malformed fields, an out-of-range mask, insertion or deletion with adjusted count, invalid same-column and adjacent-column pairs at distance exactly $k$, two one-unit potential attacks and a late-record change. Decreasing $p$ and both unit potential edits each produce explicit slack $-1$. Increasing $p$ is rejected for changing the target bound, even if all inequalities still hold. Reversing record order and translating all potentials by the same large negative integer passed for both. See [corruption.log](corruption.log). A changed potential need not be invalid.

## Independent search for counterexamples

I used two exhaustive searches without certificate data. The first runs in path order. The second solves a shorter prefix in a different order and enumerates all its possible completions.

1. [paths.cpp](paths.cpp) starts with all heights allowed. For each next vertex it tries every increasing $m$-tuple from the allowed heights with successive gaps at least $k+1$. Each choice forbids vertical displacements at most $k-d$ at the next distances $1\le d\le k$. The remaining masks forbid exactly the union of these conflicts with the entire prefix. No restrictions are imposed beyond distance $k$. This enumerates every labelled path once. For every height from $(m-1)(k+1)+1$ through $sm-1$ it records the longest path, total nonempty prefixes and a witness. Smaller heights cannot fit even one vertex.
2. [ordered.cpp](ordered.cpp) sorts the $Wm$ pairs of a prefix by (label, vertex). For every vertex $j$ store the remaining multiplicity and the earliest allowed delay $d_j$ from the last assigned label. On selecting vertex $x$ at delay $t\ge d_x$, replace each delay by
$$
 d'_j=\max\{d_j-t,\ k+1-|x-j|,\ \mathbf{1}_{j<x}\}.
$$
The last term orders ties. Delays start at zero. Every order can be tested for minimum height by placing its next pair at the earliest permitted time. Moving that pair earlier preserves the past and only increases its time separation from all later pairs. The dynamic program minimizes over the next vertex, decreasing a remaining count each step. It charges one final row after the last time. For enumeration it also tries **later** times, stopping when the exact earliest possible finish exceeds the available height. Delaying a fixed next pair cannot reduce that absolute finishing time. At delays above $k+1$ the new delay profile is constant. Each valid prefix obtained this way is extended to the right by direct comparisons to the last $k$ vertices. The width $W$ is 7 for $k=4$, 10 for $k=6,m\le3$ and 9 for $k=6,m=4,5$.
3. For $n\le W$ the sorted solver computes the minimum directly. For longer paths, invert the longest-path function over heights starting at the first feasible height for $W$. Existence is monotone in height and passes to every shorter prefix. Once $sm-1$ rows fail, the residue construction gives the matching upper bound for that and every larger $n$. Both programs mark early cutoffs `at_least`. The summary rejects such records. No reported optimum depends on a timeout or a cutoff.

### Results

[optima.tsv](optima.tsv) lists the exact spans at every positive length through the first length attaining $sm-1$ for each tested pair. The last value in each group continues forever. [search.log](search.log) gives the same data by intervals. This is the summary at the critical height.

| $k$ | Tested $m$ | Longest $n$ at span $\le sm-2$ | First $n$ requiring span $sm-1$ |
|---|---|---:|---:|
| 4 | 1 through 9 | 12 | 13 |
| 6 | 1 | 24 | 25 |
| 6 | 2 through 5 | 30 | 31 |

[summarize.py](summarize.py) independently checks every saved witness, including every within-vertex pair, by direct use of Definition 1.1. It also checks the matching modular construction at the first excluded length. The path-order and label-order solvers agree on **all** values for $k=4,m=1,2,3,4$ and $k=6,m=1,2$. The larger multiplicities use the label-order solver alone. At $k=4,m=4,H=51$ the path-order solver visited 3,274,843,397 nonempty prefixes. For a further implementation check, the simple set oracle exactly reproduced all prefix counts at eight small instances, including all 78,022 at $k=4,m=2,H=25$ and all 89,594 at $k=6,m=1,H=24$. These are tests for specific multiplicities. They supply no inference about sharp thresholds for untested $m$.

At $k=6,m=5,H=124$, the sorted solver enumerated **673,077,088** nine-vertex prefixes. [recount.cpp](recount.cpp) tests the early-stop rule in that enumeration. It shares the minimum-height table and counts suffixes by memoization while trying all possible delays, even those after a failed choice. Its counts agree at all 33 tested combinations of width, multiplicity and height. See [recount.log](recount.log).

Raw files `pKM.txt` give $k,m,H$, the word `max`, maximum length, number of nonempty prefixes and a witness, one comma-separated label set per vertex. In `vKM.txt`, `min_span` lines give $k,m,n$, the marker, optimum, number of delay profiles and a witness. Their `max` lines use the same format as the path-order solver except the count is the number of complete width-$W$ prefixes.

## README and verification scope

* Lines 1–3 and 13–15 match the source conjecture, quantifiers, proved cases and sufficient lengths. Lines 7, 13 and 26 give $k=3$ only as a later independent confirmation. The note at the start of REPORT supersedes its historical wording at 25–27.
* Lines 19–26 distinguish correctly between kernel-checked statements and written proofs with finite checks. I rebuilt all four supplied files from source with Lean 4.33.1. All four exited successfully. The peak RSS in the replay was 4,816,752 KiB. [replay.log](replay.log) shows `radio4_lower` and `radio6_lower` each depend on `propext` and `Quot.sound`. The $m\ge2$ even cases still use written mathematics plus the finite tables. Nothing in the $k=3$ finite calculation establishes its geometric argument on its own.
* Line 28 needs the averaging interpretation above. Lines 5–11, 13, 17 and 30–32 contain historical, priority, process or open-status statements that are outside the mathematical proof. I have not independently established priority, authorship, past review history or the absence of other results offline. I checked the mathematical content with my own programs, without rerunning the project's checkers. The README claims no all-multiplicity result for $k=5$ or $k\ge7$.

## Reproduction

Run from `togni-multilabel-radio-paths/audit-astra/`. [inputs.sha256](inputs.sha256) identifies the reviewed files. The following checks use Python 3.12 and its standard library. The last three use the saved search records.

```sh
sha256sum -c inputs.sha256
python3 -B boundary.py
python3 -B boundary.py 2
python3 -B corrupt.py
python3 -B oracle.py
python3 -B stress.py
python3 -B summarize.py
```

For a full fresh search and Lean replay run the following **sequentially**. The search uses GCC 13.3 with C++17 and its 128-bit integer extension. The shell scripts keep generated files here. The search regenerates the raw records and summary. The Lean script uses the installed executable directly and accepts `LEAN_BIN` as an alternative path to a local executable.

```sh
bash search.sh > search.log
bash recount.sh > recount.log
bash replay.sh > replay.log 2>&1
```

A quick individual example after `bash search.sh compile` is `./paths 6 1 24 24`. Another is `./ordered 6 2 10 47 49`. The full direct run and kernel replay take appreciably longer. I pinned the review to CPUs 0–3. The largest search process used about 1.1 GiB. The shell wrappers set their temporary directory inside this folder.
