# Referee audit (Opus) of the claimed answer to Gaiser's Open Question 6.4

**Verdict: SOUND.** I found no mathematical error and no gap that affects the result. Every issue below is exposition-level. I did not read `audit-astra/`.

## 1. Definitions and the indexing claim (checked against arXiv:2608.08789v1)

* **p. 2 (introduction).** $S_r(k;\ell)$ requires $c(S)=\ell+1$, i.e. exactly $\ell$ distinct summand values. The relaxation in Section 6 is announced as $c(S)\ge\ell+1$.
* **p. 12 (as printed).** $S_r(k;\tilde\ell)$ is defined with $c(S)\ge\ell$. The question is OQ 6.4 as quoted in README.md.
* **The discrepancy is real.** The printed p. 12 definition contradicts the paper's own statements on that same page:
  * The literal reading gives $S_r(k;\tilde k)\ne S_r^*(k)$, since $c(S)\ge k$ allows $k-1$ distinct summands.
  * The literal reading gives $S_2(k;\tilde 2)=S_2(k)=k^2+k-1$, not the stated $k^2+2k$. The same applies to $S_2(2;\tilde2)=9$.
  * So $c(S)\ge\ell+1$ is the intended definition. This is stronger evidence than README.md cites (see E5).
* **Literal reading.** Under $c(S)\ge\ell$ the number is the intended relaxed number at index $\ell-1$. For large $k$ it is at most $P(\ell-1,k)$, and $P(\ell,k)-P(\ell-1,k)=(\ell-1)k+2\ell-3>0$. So no threshold exists, as claimed. My solver confirms $S^{\text{lit}}_2(k;\tilde\ell)=P(\ell-1,k)$ exactly for $\ell=3..6$ and $k=\ell..\ell+3$ (`out_literal.txt`).

## 2. Independent computation (`schur_search.py`, nothing imported from the audited files)

* **Method.** DPLL over 2-colourings with exact propagation. For each colour, bitset DP gives the reachable $k$-term sums with exactly $\ell$ distinct values (or at least $\ell$, or the literal $\ge\ell-1$). Those sums are forced into the other colour.
* **Validation of the solver.**
  * Matches plain brute-force backtracking on 17 small instances (`brute.py`).
  * Reproduces $S_2(k)=k^2+k-1$ for $k=2..6$ and $S_2(k;2)=k^2+2k$ for $k=3..8$.
  * Reproduces the known 2-colour weak-Schur values $S_2^*(k)=(k^3+4k^2-5k+2)/2$ at $k=5,6,7,8$ (101, 166, 253, 365).
* **Results.** Every colouring found is re-verified by a separate DP.

| $\ell$ | $k$ tested (both exact and "at least") | $[N-1]$ colourable | $[N]$ forced | matches $K(\ell)$ |
|---|---|---|---|---|
| 3 | 3–8 | all | all | $K=3$ ✓ |
| 4 | 4–9 | all | all | $K=4$ ✓ |
| 5–8 | $\ell..\ell+5$ | all | all except $k=\ell$, which is colourable | $K=\ell+1$ ✓ |
| 9–11 | $\ell..\ell+2$ (exact only) | all | all except $k=\ell$ | $K=\ell+1$ ✓ |
| 12 | 12–14 (exact only) | all | $k=13,14$ forced, $k=12$ colourable | $K=13$ ✓ |

* **Failure at $K-1$, beyond the search range.** `mythreshold.py` recomputes $K(\ell)$ directly from $Y_s$ vs $N$. It agrees with the boxed formula for $\ell=3..40$.
  * For every $\ell\le26$ and every $\ell\le k<K(\ell)$, the explicit obstruction colouring was checked by DP to avoid both exact and relaxed solutions on $[N]$.
  * This covers the first jumps: $\ell=19$ ($k=19,20$), $\ell=24$ ($k=24,25,26$) and so on (`out_lowerbound.txt`).
* **Bonus.** At the diagonal exceptions, $S_2(\ell;\ell)=P(\ell,\ell)+\binom{\ell-1}2$ for $\ell=5..8$. README.md doesn't claim these values.
* **Not reachable by search.** Forcing at $k=K(\ell)$ for $\ell\ge13$ (node counts grow about 4× per $\ell$). For that range I rely on the proof and on Lean (sections 3 and 4).

## 3. Line-by-line review of proof.md

Each part below was checked by hand, and the arithmetic was redone in code where noted.

* **Lower bounds.**
  * Baseline colouring: correct.
  * $Y_s$ colouring: red sums are $\ge X_s$ and blue sums are $\ge Y_s$. This also holds in the relaxed case, because any $\ell$ distinct blue values sum to at least $\binom{s+1}2+jX_s+\binom j2$.
  * Diagonal $k=\ell\ge5$ recolouring: correct. Note that $N-Y_1=2\ell-2$, and the low red sums are $\le \ell(X_1-1)-C<Y_1$.
  * $Y_s-N=F_s(m)=b_s-a_sm-m^2$ with $a_s>0$. So the criterion is monotone in $k$, which settles "all $k\ge K$".
* **Period lemma, (1) and (2).**
  * Correct. Every intermediate point stays in range because $x+P\le N$.
  * In (1), the blue-constant case is correct after translating by $e$, using $u+d+e\le N$.
  * In (2), $x+e\le N-P$ because of $\max(d,e)\ge e$.
* **Dense interval lemma.**
  * I re-derived the sliding scheme. A jump between entries two indices apart is $\le h+2$ because the hole count is global.
  * The $r+1$ disjoint pairs, the chaining condition $2M-4r-3\ge h+2$, and both endpoint formulas all check out. The left endpoint is exactly $k(h+1)+C$, using $\binom\ell2-\binom{\ell-2}2=2\ell-3$.
* **Pure start ($s=0$).**
  * Both branches are verified, including the slack $(m+1)(A-2\ell)-\binom{\ell-1}2-m$, the offset identity $1+2+3+\sum_{i=3}^{\ell-1}2i=2C$, and the final $kA+2C+m=N$.
  * The $b_1\le2\ell$ branch uses a different blue step, $e'=(m+1)b_1+A+\dots+(A+\ell-3)$ with $u=T=A+\ell-2$. (1) still applies, since all of its values are below $u$.
* **Mixed start, $j=1$.**
  * $e\le B$ because the $i$-th blue is $\le\ell-1+i$. I checked $H-B=2\ell-2$.
  * In the alternating case the reds are the odd numbers. Omitting 3 or 5 gives two steps at distance two, and $e$ is even.
* **Mixed start, $j\ge2$.**
  * An adjacent red pair exists, and the $j$ forced blues $\{r_\ell+i\text{ or }X+i\}$ are distinct.
  * (4) holds: $X_s-X=a+m(s+1-r_1)$, and the inequality reduces to $m(b_1-1)\le(j-1)a+jm(s+1-r_1)$, which is true.
  * $L\le Y\le B+jT-\binom j2$ holds, and the red holes in $[\ell+s+1,T-1]$ are exactly $h=j-1$.
  * The translated dense-lemma endpoints equal $2k\ell+C$ and $k(T-j)-C$. Q1, Q2 and Q3 are exactly the sufficient conditions.
  * $\ell=3$: the identity $N-2H-Y_1=(k-6)(k+1)$ was verified.
* **Arithmetic (`myarith.py`, my own polynomial expansion, no JSON).**
  * At all 9 origins, every coefficient of Q, Q1, Q2 and Q3 is nonnegative.
  * The (constant, x, y) triples match the proof.md table exactly.
  * The origins cover the domain ($\ell\ge7,m\ge1$ or $m\ge4$).
  * A direct numeric scan over $\ell<80$, $m<60$ finds no violation.
* **Case split coverage.** The general argument needs $\ell\ge7$ or $m\ge4$. The remainder is exactly $\{(3,3..6),(4,4..7),(5,6..8),(6,7..9)\}$. All 14 cases are forced by my independent solver.

## 4. What check.py and lean/ verify

* **check.py.**
  * It replays the 14 trees under sound rules.
  * It checks the polynomial JSON against the defining expressions on $\{0..4\}^3$, which is valid because each variable has degree $\le4$.
  * It checks the starts table through $\ell=100$.
  * It does **not** check the general forcing argument, and it couldn't. That argument is covered by Lean.
* **Lean.** I rebuilt it from a copy in `audit-opus/` with a 6 GB ulimit: about 3 min wall time, 2.9 GB RSS, exit 0 (`lean_rerun_summary.log`).
  * The regenerated Case files are byte-identical to the shipped ones.
  * No `sorry`, `admit`, `native_decide`, custom axioms, `unsafe` or `opaque` appear.
  * `Schur.gaiser` depends only on propext, Classical.choice and Quot.sound.
* **The statement is faithful.** `Hit` uses lists of length $k$ of positive naturals, with sum $\le n$, every entry the same colour as the sum, and `toFinset.card` $=\ell$ (or $\ge\ell$ in the relaxed case). `At` means forced at $n$ and not forced below $n$, i.e. $S=n$ exactly.
  * `gaiser` states that `IsLeast {u | l ≤ u ∧ ∀ k ≥ u, At b k l (printed polynomial)} (closed l)`.
  * `literal` covers the p. 12 reading as relaxed index $\ell-1$.
  * So the formal proof covers **all** $k\ge K$, not just a computed range. My only caveat: I audited the definitions and the top-level statements, not every intermediate Lean lemma, and I trust the kernel for those.

## 5. Issues (none fatal, none fixable-math)

| # | Location | Severity | Issue |
|---|---|---|---|
| E1 | proof.md, dense interval lemma, sliding paragraph | exposition | The $\le h+2$ jump bound relies on the hole count being global, so two-index gaps are $\le h+2$. This is stated only implicitly. The order of moves (rightmost first, extras parked on the updated second entry) deserves a displayed invariant. |
| E2 | proof.md (4) | exposition | "$b_{s+t}\le X+t-1$" needs the one-line argument that the $t$-th smallest of the $j$ chosen blues is at most $\max_{i<t}(X+i)$. It is not written. |
| E3 | proof.md, pure start, $b_1\le2\ell$ | exposition | This branch silently uses a different blue step $e'$ and $T=A+\ell-2$, not the $e,T,Y$ defined earlier. Say so explicitly. |
| E4 | proof.md, j=1 | exposition | Name which of $d\le H$, $e\le B$ and $\max(d,e)\le H$ feeds (1) vs (2). |
| E5 | README.md / proof.md, indexing | exposition | Cite the stronger internal evidence: p. 12's own $S_r(k;\tilde k)=S_r^*(k)$ and Corollary 6.3's $S_2(k;\tilde2)=k^2+2k$ are both false under the printed $c(S)\ge\ell$. |
| E6 | README.md, "smallest $K\in\mathbb N$" | exposition | $K\ge\ell$ is a convention, since $S_2(k;\ell)$ is undefined for $k<\ell$. Lean builds it in (`l ≤ u`). State it in README.md. |
| E7 | proof.md, van der Waerden paragraph | exposition | Correct, but redundant given the paper's Theorem 2.4. It could be removed. |

## Reproduction (all scripts in this folder)

```
python3 sanity.py; python3 brute.py
python3 run_small.py <l> <k,k,...> exact,atleast
python3 mythreshold.py 26 26
python3 myarith.py
python3 literal_check.py; python3 exceptional.py
```
