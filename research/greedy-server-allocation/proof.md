# Proofs

> **Checking status (24 December 2026): AI-generated, read by one AI referee, no human review.** Sections 1 to 6 were written by an AI agent (Claude) and read by one fresh AI referee (Claude), who found no wrong step and asked for corrections of wording and scope. These are in. Sections 7 to 9 were written by that referee. One other AI session checked 7 and 8 by hand and 9 by an exact program and by reading. The AI session that built this page read 7 to 9 once more and wrote its own programs for them; it closed one small gap in section 8, marked there. That paragraph has been read by no referee. Sections 10 and 11 were added later: written by another AI session, read by a second fresh AI referee, who found no wrong step and asked for corrections of wording and scope and one missing sentence. These are in. Section 10.10 and one paragraph of section 11, both marked, have been read by no referee. Sections 12 to 16 were added later still: written by another AI session, read by a third fresh AI referee, who found no wrong step and asked for corrections of wording and two extra asserts. These are in. Three additions in sections 14 and 16 come from that referee and were read by one other AI session only; they are marked. A closing remark in section 16 has been read by no referee. Nothing here is proved in Lean.

"Centre" and "server" are the words of the literature for the "station" and "machine" of [README.md](README.md). Programs named below are in [checks/](checks/).

**Contents.** [0 Model](#0-model-rule-credits) · [1 Comparison lemma](#1-comparison-lemma) · [2 Theorem A, when greedy can fail](#2-theorem-a-exactly-when-greedy-can-fail) · [3 Theorem B, many jobs](#3-theorem-b-greedy-is-right-for-large-n-when-workloads-and-c-are-fixed) · [4 Theorem C, prices](#4-theorem-c-a-price-per-server-and-stopping-when-the-profit-no-longer-rises) · [5 Theorem D, the loss](#5-theorem-d-the-loss-comes-arbitrarily-close-to-119-or-exceeds-it) · [6 Theorem E, averaged model](#6-theorem-e-at-least-half-in-the-averaged-model-only) · [7 Two centres](#7-two-centres-throughput-is-concave-in-each-server-number-and-supermodular) · [8 Theorem F, equal workloads](#8-theorem-f-equal-workloads) · [9 Proposition G](#9-proposition-g-three-centres-and-seven-servers-greedy-fails-for-every-large-n) · [10 Theorem H, at least half in the closed network](#10-theorem-h-at-least-half-in-the-closed-network) · [11 Theorem I, closed against open](#11-theorem-i-closed-against-open-and-a-changed-rule) · [12 Theorem J, a larger loss](#12-theorem-j-two-heavy-classes-are-worse-than-one) · [13 Theorem K, single moves in the averaged model](#13-theorem-k-in-the-averaged-model-single-moves-are-enough) · [14 Theorem L, at least 0.7 in the averaged model](#14-theorem-l-greedy-reaches-at-least-07-in-the-averaged-model) · [15 Theorem P, at most four jobs](#15-theorem-p-closed-networks-with-at-most-four-jobs) · [16 Theorem Q, five jobs or more](#16-theorem-q-from-five-jobs-on-single-moves-can-stop-too-early)

**Weakest steps.** Nine places deserve a sceptical reader first.

1. The local-limit estimate in Theorem D, step 3. It is a hand argument, and the two sides compared there are close (2.46874 and 2.46822).
2. The comparison of poles and Lemma 2 in Theorem B, also by hand.
3. In Theorem A, the reduction of the family $`N\ge 60`$ to nine inequalities. The inequalities themselves rest on a computer certificate.
4. In Theorem H, the hand estimate for 40 or more servers at one centre ([10.8](#108-pair-lemma-for-40-or-more-servers)). It has many constants.
5. In Theorem H, the interval argument that turns 2 to 39 servers and all loads into finitely many exact comparisons ([10.7](#107-pair-lemma-for-2-to-39-servers-a-finite-exact-computation)). The comparisons themselves are done by a computer in exact fractions.
6. The coupling table in the proof of Lemma 4 ([10.3](#103-lemma-4-throughput-is-concave-in-the-number-of-jobs)). The lemma itself is known.
7. Lemma 5 in Theorem J ([section 12](#12-theorem-j-two-heavy-classes-are-worse-than-one)), a local limit expansion written by hand. It is used with small margins: 0.0009 in (N3) and 0.0005 in (N4).
8. The list of cases behind the 0.7 of Theorem L in the averaged model ([section 14](#14-theorem-l-greedy-reaches-at-least-07-in-the-averaged-model)). The finite cases are done by a computer in exact fractions, and only a part of them by a second program.
9. The expansion (16.1) in Theorem Q (b) ([section 16](#16-theorem-q-from-five-jobs-on-single-moves-can-stop-too-early)), by hand, to the third order in $`1/N`$.

## 0. Model, rule, credits

**Model.** There are $`M`$ service centres and $`N`$ circulating jobs. The network has product form. Centre $`i`$ has workload $`\rho_i\gt 0`$ (visit ratio times mean service time) and $`c_i\ge 1`$ identical exponential servers. Put

```math
f_{i,c}(k)=\prod_{j=1}^{k}\frac{\rho_i}{\min(j,c)},\qquad G(n)=\sum_{n_1+\cdots+n_M=n}\ \prod_{i=1}^{M} f_{i,c_i}(n_i),\qquad \mathrm{TH}=\frac{G(N-1)}{G(N)} .
```

TH is the throughput. Also $`\mathrm{TH}\,\rho_i=E\min(n_i,c_i)`$, so $`\mathrm{TH}\le c_i/\rho_i`$ for every $`i`$.

**Greedy rule.** Start with one server at every centre. Add the remaining $`C-M`$ servers ($`C\ge M`$ throughout) one at a time, each at a centre where TH rises most. A choice between equal best options is a *tie*.

**Credits.** The rule, its optimality for two centres, and the conjecture that it is optimal in general are from J. G. Shanthikumar and D. D. Yao, *Operations Research* 36 (1988), 333–342 (abstract read, text not read). They left the general case as a conjecture. The form of the rule used here is the one restated by Deng, Gupta and Shroff, arXiv 2007.06687. Lemma 1 is a version of the likelihood-ratio and log-concavity arguments of Shanthikumar and Yao (1986, 1988). They also showed (1987, abstract) that TH is increasing and concave in the servers of one centre; this is not used below.

These are statements about a model. They are not advice on running a factory.

"lr" is the likelihood-ratio order: $`p\ge_{lr} q`$ if $`p(s)/q(s)`$ is nondecreasing.

## 1. Comparison lemma

**Lemma 1.** Let two allocations differ only at some centres. Let $`A_s,B_s\gt 0`$ be the convolutions of the $`f`$ of those centres under the two allocations, and $`H\ge 0`$ the convolution for the other centres. ($`H`$ is log-concave and positive, as each $`f`$ is. If there are no other centres, $`H_0=1`$ and $`H_s=0`$ for $`s\ge 1`$, and the claim reads directly $`B_N/A_N\gt B_{N-1}/A_{N-1}`$.) If $`B_s/A_s`$ is nondecreasing on $`0..N`$ and not constant there, then, with at least one other centre, $`\mathrm{TH}_A\gt \mathrm{TH}_B`$.

*Proof.* Let $`r=B/A`$ and $`p_n(s)=A_sH_{n-s}/\sum_t A_tH_{n-t}`$. Then $`G_B(n)/G_A(n)=E_{p_n}r`$, and $`\mathrm{TH}_A\gt \mathrm{TH}_B`$ iff $`E_{p_N}r\gt E_{p_{N-1}}r`$. On $`0..N-1`$ the ratio $`p_N(s)/p_{N-1}(s)`$ is a constant times $`H_{N-s}/H_{N-1-s}`$, which is nondecreasing in $`s`$ by log-concavity, and $`p_N`$ has an extra atom at $`N`$. So $`P_N(S\ge t)\gt P_{N-1}(S\ge t)`$ for $`1\le t\le N`$. Summing by parts against the increments of $`r`$, one of which is positive, gives the claim. ∎

*Consequence.* Raising $`c_i=c`$ to $`c+1`$ multiplies $`f_i(n)`$ by $`(c/(c+1))^{(n-c)^+}`$. So it strictly raises TH iff $`c_i\lt N`$, and otherwise leaves it unchanged.

## 2. Theorem A: exactly when greedy can fail

**Theorem A.** Fix $`M`$ and $`N`$. Greedy is optimal for all workloads and all $`C`$ if and only if $`M\le 2`$ or $`N\le 2`$. For every $`M\ge 3`$ and $`N\ge 3`$ there are workloads and a $`C`$ for which every step of greedy is strictly best (no ties) and the final allocation is strictly worse than another one.

**N = 1.** $`\mathrm{TH}=1/\sum\rho_i`$ for every allocation.

**N = 2.** $`1/\mathrm{TH}=G(2)/G(1)`$ with $`G(1)=\sum\rho_i`$ and $`G(2)=e_2(\rho)+\sum\rho_i^2/\min(2,c_i)`$, where $`e_2`$ is the sum of the products $`\rho_i\rho_j`$ over all pairs of centres $`i\lt j`$. Only the set of centres with at least two servers matters, and giving centre $`i`$ a second server lowers $`G(2)`$ by $`\rho_i^2/2`$. Greedy upgrades centres in decreasing order of $`\rho`$, $`\min(C-M,M)`$ of them. That is optimal. Ties are between equal workloads, or occur when every centre has two servers, and do not matter.

**M = 1** is trivial. **M = 2** is the theorem of Shanthikumar and Yao (abstract read). A proof, for any choice at ties, is given in [section 7](#7-two-centres-throughput-is-concave-in-each-server-number-and-supermodular).

**M = 3, 3 ≤ N ≤ 59.** There is one example per $`N`$ in [checks/table_N3_59.txt](checks/table_N3_59.txt), with integer workloads. Two exact programs that share no code (convolution; full state sums) confirm for each row that every greedy step is strictly best and that the listed other allocation is strictly better. A third program solves the global balance equations for $`N=3,4,5`$. For instance $`N=3`$, workloads $`(55,56,152)`$, $`C=6`$: greedy ends at $`(1,2,3)`$ with $`108291/10499365`$, and $`(2,2,2)`$ gives $`138338/13412231`$.

**M = 3, N ≥ 60.** Workloads $`(4,9,8(N-5))`$, $`C=N+3`$. *Claim: greedy ends at $`(1,3,N-1)`$, and $`(2,2,N-1)`$ is strictly better.*

Scale so that $`\rho_3=1`$, and put $`\varepsilon=1/N`$,

```math
x=N\rho_1=\frac{1}{2(1-5\varepsilon)},\qquad y=N\rho_2=\frac{9}{8(1-5\varepsilon)} .
```

Let $`S`$ be the number of jobs at centres 1 and 2. If centre 3 has $`h`$ servers, then $`S`$ has weights $`l_sv_s`$, where $`l`$ is the convolution of $`f_1`$ (load $`x`$) and $`f_2`$ (load $`y`$) and $`v_s=\prod_{j\lt s}\min(N-j,h)/N`$; and $`\mathrm{TH}=E\min(N-S,h)`$. The factor $`v_s`$ has decreasing ratios, so $`S\le_{lr}S_o`$, the open law with weights $`l_s`$. $`S_o`$ increases (lr) with $`\varepsilon`$. The certificate `family_certificate.py` (outward-rounded integer arithmetic) gives $`E(S_o-4)^+\lt 0.71`$ for $`0\le\varepsilon\le 1/60`$.

(a) *From $`(1,1,h)`$ the step at centre 1 is strictly worse than the step at centre 2.* In units 4 and 9: let $`A`$ come from servers $`(1,2)`$ and $`B`$ from $`(2,1)`$ at centres 1 and 2. $`A_0=B_0`$ and $`A_1=B_1=13`$. $`A`$ is log-concave, so $`A_{s+1}/A_s\le A_2/A_1=(16+36+81/2)/13\lt 7.2`$ for $`s\ge 1`$. $`B`$ is a convolution with the geometric sequence $`9^n`$, so $`B_{s+1}/B_s\ge 9`$. Lemma 1 applies.

(b) *Greedy takes the step at centre 2 at some $`(1,1,h)`$ with $`h\le N-5`$.* Otherwise it reaches $`(1,1,N-5)`$ and then prefers centre 3. But $`\mathrm{TH}(1,1,N-4)\le 1/\rho_2=8(N-5)/9`$, while $`\mathrm{TH}(1,2,N-5)\ge N-5-E(S_o-5)^+\gt N-5-0.71`$, and $`(N-5)/9\gt 0.71`$.

(c) *From $`(1,2,h)`$ with $`h+1\le N-4`$ greedy takes centre 3.* $`\mathrm{TH}(1,2,h+1)=h+1-E(S-(N-h-1))^+\ge h+1-E(S_o-4)^+\gt h`$, and any allocation with $`h`$ servers at centre 3 has $`\mathrm{TH}\le h`$.

So greedy reaches $`(1,2,N-4)`$.

(d) *The last steps.* With $`k=N-c_3`$, $`\mathrm{TH}=N-J`$ where $`J(c_1,c_2,k)=E\max(S,k)`$. The certificate covers $`[0,1/60]`$ by 279 cells and proves, with positive certified gaps,

* $`J(1,2,3)\lt J(1,3,4)`$ and $`J(1,2,3)\lt J(2,2,4)`$, so the next allocation is $`(1,2,N-3)`$;
* $`J(1,2,2)\lt J(1,3,3)`$ and $`J(1,2,2)\lt J(2,2,3)`$, so then $`(1,2,N-2)`$;
* $`J(1,3,2)\lt J(1,2,1)`$ and $`J(1,3,2)\lt J(2,2,2)`$, so then $`(1,3,N-2)`$;
* $`J(1,3,1)\lt J(2,3,2)`$ and $`J(1,3,1)\lt J(1,4,2)`$, so then $`(1,3,N-1)`$, which uses $`N+3`$ servers;
* $`J(2,2,1)\lt J(1,3,1)`$, so $`(2,2,N-1)`$ is strictly better.

The certificate uses that $`l_s`$ increases with $`\varepsilon`$, that $`v_s`$ decreases with $`\varepsilon`$, and that terms with $`s\gt 45`$ are at most $`2(s+1)m^s\max(s,k)`$ with $`m=0.62`$ (as $`f_1\le x^n`$, $`f_2\le 2(y/2)^n`$, and $`x,\,y/2\lt m`$). The gap it proves for $`J(1,3,2)\lt J(2,2,2)`$ is only about $`5\cdot10^{-7}`$, because the program stops splitting as soon as a cell is positive. A second certificate by a separate program (`family_certificate_2.py`: exact for $`N=60`$ to 400, interval arithmetic for $`N\ge 400`$) confirms all nine inequalities; there every gap for $`N\ge 400`$ is above 0.004. A third program, by the referee (`family_certificate_3.py`: exact polynomials in $`1/N`$, no cells), gives gaps above 0.004 for all $`N\ge 60`$.

*Ties.* The only possible ties are between centres 2 and 3 at some $`(1,1,h)`$, $`h\le N-6`$; either choice leads to $`(1,2,N-4)`$. To remove them, change $`\rho_3`$ slightly. All other strict comparisons, finitely many, survive. For fixed $`h`$ the difference $`\mathrm{TH}(1,1,h+1)-\mathrm{TH}(1,2,h)`$ is a rational function of $`\rho_3`$. It is not identically zero, since as $`\rho_3\to 0`$ it tends to $`\mathrm{TH}(1,1)-\mathrm{TH}(1,2)\lt 0`$ for the two-centre network (Lemma 1 with centre 1 as the other centre). So it has finitely many zeros. ∎

**M > 3.** Take a three-centre example with $`C`$ servers. Add $`M-3`$ centres of workload $`\delta`$ and use $`C+M-3`$ servers. As $`\delta\to 0`$ each TH tends to its three-centre value. A second server at a tiny centre changes $`G(n)`$ by $`O(\delta^2)`$, so the gain is $`O(\delta^2)`$. Along the greedy path the best gain is positive (it strictly beats another gain, and gains are $`\ge 0`$). For small $`\delta`$ greedy makes the same choices strictly, and the better allocation, with one server at each tiny centre, stays strictly better. ∎

## 3. Theorem B: greedy is right for large N when workloads and C are fixed

**Theorem B.** For every $`\rho`$ and $`C`$ there is $`N_0(\rho,C)`$ such that for all $`N\ge N_0`$ greedy, with any choice at ties, is optimal. By Theorem A no $`N_0`$ works for all pairs $`(\rho,C)`$, even with $`M=3`$. By [section 9](#9-proposition-g-three-centres-and-seven-servers-greedy-fails-for-every-large-n) no $`N_0`$ works for all $`\rho`$ even with $`M=3`$ and $`C=7`$ fixed.

*Expansions.* The generating function of $`f`$ with workload $`\rho`$ and $`c`$ servers is $`F_c(\rho z)`$ with

```math
F_c(y)=\frac{p_c(y)}{1-y/c},\qquad p_c(y)=\sum_{j\lt c}\Bigl(1-\frac jc\Bigr)\frac{y^j}{j!},
```

and $`p_c`$ is positive for $`y\ge 0`$. So $`G(z)`$ is rational with positive poles $`c_i/\rho_i`$ only. Let $`v=\min c_i/\rho_i`$, attained $`m`$ times. Call these centres *bottlenecks*. Scale so that $`v=1`$. Put $`H=(1-z)^mG`$ and $`\beta=H'(1)/H(1)`$. Then

```math
G(N)=H(1)\binom{N+m-1}{m-1}-H'(1)\binom{N+m-2}{m-2}+\cdots,
```

so

* for $`m\ge 2`$: $`\ \mathrm{TH}=1-\dfrac{m-1}{N+m-1}-\dfrac{\beta(m-1)}{N^2}+O(N^{-3})`$;
* for $`m=1`$, $`M\ge 2`$: let $`w\gt 1`$ be the next pole, $`\mu`$ its multiplicity, $`g=\lim_{z\to w}(1-z/w)^{\mu}G(z)\lt 0`$ (the factor $`1/(1-z)`$ is negative at $`w`$, all others are positive). Then $`1-\mathrm{TH}\sim\dfrac{(w-1)\,(-g)}{H(1)\,(\mu-1)!}\,N^{\mu-1}w^{-N}`$.

For large $`N`$, larger $`v`$ is better; at equal $`v`$ smaller $`m`$ is better; at equal $`m\ge 2`$ smaller $`\beta`$ is better; at $`m=1`$ larger $`w`$, then smaller $`\mu`$, then smaller $`-g/H(1)`$.

*Which allocations matter.* Let $`b_i(v)=\max(1,\lceil v\rho_i\rceil)`$. For the given $`C`$ let $`v`$ be the largest value for which allocations with $`\min c_i/\rho_i=v`$ exist with at most $`C`$ servers. They all have $`c\ge b(v)`$. Let $`B`$ be the set of centres with $`b_i(v)=v\rho_i`$, let $`r`$ be its size, and $`k=C-\sum b_i(v)`$. Then $`k\lt r`$, otherwise one more server on each centre of $`B`$ would raise $`v`$. The smallest possible $`m`$ is $`r-k`$, reached exactly by placing the $`k`$ extra servers on $`k`$ different centres of $`B`$. It remains to choose which $`k`$.

Greedy starts from the all-ones allocation, for which $`c=b(v)`$ with $`v=\min 1/\rho_i`$. It puts each server on a bottleneck, as this lowers $`m`$, or raises $`v`$ when $`m=1`$. So it passes through all levels $`v`$ in order: when all of $`B`$ has been upgraded, $`c_i-1\lt v'\rho_i`$ for every $`c_i\ge 2`$, where $`v'\gt v`$ is the new minimum, so $`c=b(v')`$. By the next step it always takes a bottleneck with the smallest number of servers.

*Claim: upgrading the $`k`$ bottlenecks with the smallest $`c`$ is best, and at each step the smallest $`c`$ is best.* Bottlenecks with equal $`c`$ have equal workload, so choosing between them is a symmetry. Let $`E_c(z)=F_{c+1}(cz)/((1-z)F_c(cz))`$. Upgrading a bottleneck with $`c`$ servers multiplies $`H`$ by $`E_c`$.

**Lemma 2.** For $`c\lt d`$ and $`1\le z\lt 1+1/d`$, $`(\log E_d)'(z)\gt (\log E_c)'(z)`$.

*Proof.* Put $`a=cz\ge c`$, let $`B`$ be the Erlang loss probability with $`c`$ servers and load $`a`$, and $`D=c-a(1-B)\gt 0`$ the mean number of idle servers in that loss system. Then $`E_c=c(1+1/D)/(c+1-a)`$. From $`aB'=BD`$ (derivative in $`a`$) and $`D'=-(1-B-BD)`$,

```math
(\log E_c)'(z)=\frac{c}{1-c(z-1)}+\varphi_c,\qquad \varphi_c=\frac{c(1-B-BD)}{D(1+D)} .
```

*$`\varphi_c\ge 0`$:* the number $`n`$ of busy servers has mean $`c-D`$, and $`a\,\dfrac{d(En)}{da}=\mathrm{Var}\,n\ge 0`$.

*$`\varphi_c\lt 1`$:* put $`\delta=a-c\in[0,1)`$. As $`aB=D+\delta`$, the claim $`(1+D)(D+cB)\gt c`$ becomes, after multiplying by $`c+\delta`$,

```math
2cD(1+D)+(1+D)\,\delta\,(c+D)\gt c^2+c\delta .\qquad\text{(L)}
```

Let $`I=c-n`$ be the number of idle servers. A direct computation gives $`EI^2=c-D(1+\delta)`$. The law of $`I`$ on $`0..c`$ is log-concave, so the mean excess $`E(I-k\mid I\ge k)`$ is nonincreasing in $`k`$ and at most $`EI=D`$ for $`k\ge 1`$, and it is $`0\lt D`$ at $`k=c`$. Hence $`EI(I-1)/2=\sum_{k\ge 1}P(I\ge k)\,E(I-k\mid I\ge k)\lt D^2`$. So $`c\lt 2D^2+2D+\delta D`$. Multiply by $`c`$ and add $`c\delta`$: $`c^2+c\delta\lt 2cD^2+2cD+c\delta D+c\delta`$, which is at most the left side of (L).

*First terms:* with $`t=z-1\in[0,1/d)`$,

```math
\frac{d}{1-dt}-\frac{c}{1-ct}=\frac{d-c}{(1-ct)(1-dt)}\ge 1 .
```

Since $`\varphi_c-\varphi_d\lt 1`$, the claim follows. ∎

*Remaining $`m\ge 2`$.* $`\beta=(\log H)'(1)`$ is the base value plus the sum of $`(\log E_c)'(1)`$ over the upgraded bottlenecks. By Lemma 2 at $`z=1`$ it is smallest for the smallest $`c`$.

*Remaining $`m=1`$.* One bottleneck stays. Compare leaving $`d`$ (case X) with leaving $`c\lt d`$ (case Y). The generating functions share a common factor $`K(z)`$; X has $`F_dF_{c+1}`$ and Y has $`F_cF_{d+1}`$ in addition. Let $`\kappa`$ be the smallest pole of $`K`$ (infinite if none). Apart from 1, X has the pole $`1+1/c`$ and Y the pole $`1+1/d`$.

* $`\kappa\gt 1+1/d`$: $`w_Y=1+1/d\lt w_X`$, so X is better.
* $`\kappa=1+1/d`$: the same $`w`$, but $`\mu`$ is one larger for Y, so X is better.
* $`\kappa\lt 1+1/d`$: the same $`w=\kappa`$ and the same $`\mu`$, and

```math
\frac{(-g/H(1))_X}{(-g/H(1))_Y}=\frac{E_c(\kappa)/E_c(1)}{E_d(\kappa)/E_d(1)}\lt 1
```

by Lemma 2 integrated from 1 to $`\kappa`$. X is better.

So leaving the bottleneck with the most servers is best. For fixed $`\rho`$ and $`C`$ there are finitely many comparisons, so one $`N_0`$ works. ∎

*Remark.* The final allocation is optimal exactly, not only to leading order, for each $`N\ge N_0`$. The proof gives no explicit $`N_0`$.

## 4. Theorem C: a price per server, and stopping when the profit no longer rises

Profit is TH $`-\,p\cdot`$ (number of servers). *Stopping greedy:* start at one server per centre, add the best server, stop when no single server raises the profit.

**Theorem C.** Two centres, workloads $`(1,1)`$, $`N\ge 4`$ jobs, $`p=1/(N+1)`$. Stopping greedy stops at once with profit $`(N-2)/(N+1)`$. The allocation $`(N,N)`$ has profit $`N(N-3)/(2(N+1))`$. The ratio is at least

```math
\frac{N(N-3)}{2(N-2)},
```

which is unbounded, already for two centres.

*Proof.* $`\mathrm{TH}(1,1)=N/(N+1)`$. For $`(2,1)`$, $`G(n)=3-2^{1-n}`$, so $`\mathrm{TH}(2,1)=(3-2^{2-N})/(3-2^{1-N})\lt 1`$, and the first gain is below $`1/(N+1)=p`$. For $`(N,N)`$, $`G(n)=2^n/n!`$ for $`n\le N`$, so $`\mathrm{TH}=N/2`$. ∎

If only the extra servers are charged, the ratio of the best profit to that of stopping greedy is at most $`N`$ in every network, since best $`\mathrm{TH}\le N/\sum\rho_i\le N\,\mathrm{TH}(1,\ldots,1)`$ (TH increases with $`N`$ and is $`1/\sum\rho_i`$ at $`N=1`$), and greedy never falls below $`\mathrm{TH}(1,\ldots,1)`$. In the example it is at least $`\bigl(N/2-(2N-2)/(N+1)\bigr)(N+1)/N`$, about $`N/2`$. So the order $`N`$ is right there.

This is about the model of section 0 with a price. Deng, Gupta and Shroff also have travel queues with infinitely many servers. That model is treated in the next paragraph.

**Charging stations with a price per charger.** Model of arXiv 2007.06687: two stations and a fleet of $`m`$ vehicles; customers arrive at each station at rate 10; a trip takes $`1/3`$ on average (no queue); charging takes $`1/2`$ on average; there are $`V_i`$ chargers at station $`i`$, at price $`p`$ per charger. TH is the number of trips per unit of time that start at station 1, and profit is $`\mathrm{TH}-p(V_1+V_2)`$.

* For $`m=5`$, $`p=1/3`$, adding any one charger to $`(1,1)`$ lowers the profit, so greedy with the stopping rule ends at $`(1,1)`$ with profit $`72770401/84519786=0.8609\ldots`$, while $`(2,2)`$ has profit $`429954332/417018351=1.0310\ldots`$, the unique best.
* For $`m=10`$, $`p=1/2`$, it ends at $`(1,1)`$ with $`6944881738917631/8882939479756769=0.7818\ldots`$, while $`(3,3)`$ has $`66186606923043/48200533729244=1.3731\ldots`$.

(With visit ratios that sum to 1, as in that paper, throughput, price and profit are all six times as large, so the prices are 2 and 3.)

Theorem 9 of the arXiv version reads "If |F| = 2, then Algorithm 2 generates the optimal solution." These examples do not agree with it. The induction there for each fixed number of chargers is not affected: in both examples greedy without the stopping rule is best for every number of chargers. The gap is the last step. The best profit is not concave in the number of chargers, so the first number at which it stops rising need not be the best one. We read the arXiv version only, not the journal version ([doi:10.1016/j.ifacsc.2022.100210](https://doi.org/10.1016/j.ifacsc.2022.100210)).

Programs: `check_charging_price.py` (normalising constants) and `check_charging_price_2.py` (balance equations of all states), exact fractions, no shared code.

## 5. Theorem D: the loss comes arbitrarily close to 1/19 (or exceeds it)

**Theorem D.** Let the loss be $`1-\mathrm{TH}(\text{greedy})/\mathrm{TH}(\text{best})`$. Its supremum over all networks, with any choice at ties, is at least $`1/19=0.0526\ldots`$ So no guarantee above $`18/19`$ holds. [Theorem J](#12-theorem-j-two-heavy-classes-are-worse-than-one) improves this: at least $`169/3169=0.0533\ldots`$, with two classes of heavy centres.

Only a limit is proved. No network with a loss of exactly $`1/19`$ is shown.

Take one *light* centre with workload 1 and $`K`$ *heavy* centres with workload $`R=19/6`$; $`\nu=L_3(171/70)=5.38312\ldots`$, $`N=\lfloor\nu K\rfloor`$, $`C=4K+1`$. Here $`L_c(a)`$ is the mean number in an open M/M/c queue with offered load $`a\lt c`$. It is shown that for $`K`$ large greedy ends with $`\mathrm{TH}\le 3/R=18/19`$, while $`(1;4,\ldots,4)`$ has $`\mathrm{TH}\to 1`$. (The first entry is the light centre.)

*Step 1: among heavy centres, a 1 or a 2 is upgraded before a 3.* For equal workloads compare $`A=f_{a+1}*f_3`$ and $`B=f_a*f_4`$, $`a=1,2`$. $`B_s/A_s`$ is nondecreasing for all $`s`$ and not constant. This is a case of Theorem F below. It is also checked without it: exactly for $`s\le 60`$, and from $`s=8`$ on the closed forms with poles $`a,4`$ and $`a+1,3`$ make both $`B_{s+1}/B_s`$ and $`A_{s+1}/A_s`$ monotone, with infimum of the first at least the supremum of the second (`check_limit_constants.py`). Lemma 1 applies.

*Step 2.* So, as long as the light centre has one server, no heavy centre gets a fourth server before all have three. Hence either the light centre is upgraded before the allocation $`(1;3,\ldots,3)`$, or greedy reaches $`(1;3,\ldots,3)`$.

*Step 3: at $`(1;3,\ldots,3)`$, for $`K`$ large, the light centre is strictly preferred.* Upgrading centre $`i`$ with $`c`$ servers changes TH by the factor $`E_{N-1}q/E_Nq`$, $`q(n)=(c/(c+1))^{(n-c)^+}`$, where $`E_n`$ is the mean over $`n_i`$ in the closed network with $`n`$ jobs before the upgrade.

Let $`z_K`$ solve $`K\,L_3(Rz)+z/(1-z)=N`$. Then $`z_K\to t=27/35`$, since $`Rt=171/70`$. The closed law is that of independent open queues (M/M/3 with load $`Rz_K`$, and M/M/1 with load $`z_K`$), given that the total is $`N`$. Let $`Y`$ be the total without centre $`i`$. It is a sum of $`K`$ or $`K-1`$ independent copies of a lattice variable of span 1 with exponential tails and variance $`\sigma^2`$, plus at most one further variable, all uniform in $`K`$. Its mean is $`N+O(1)`$. Write $`u_j=P(Y=N-j)`$ and $`d_j=u_j-u_{j+1}`$. Fourier inversion gives $`u_j=(1+o(1))/(\sigma\sqrt{2\pi K})`$ for fixed $`j`$. It also gives

```math
d_j-d_{j-1}=-(u_{j-1}-2u_j+u_{j+1})=(1+o(1))\,\kappa_K,\qquad \kappa_K=\frac{1}{\sigma^3\sqrt{2\pi}\,K^{3/2}} :
```

the factor for the second difference is of size $`\theta^2`$, and the integral of $`\theta^2\exp(-K\sigma^2\theta^2/2)`$ is the main term. Uniformly in $`j`$, $`u_j=O(K^{-1/2})`$ and $`d_j-d_{j-1}=O(K^{-3/2})`$, and $`d_0=O(K^{-3/2})`$ (first difference: the leading term is odd in $`\theta`$). So $`d_j=O((1+j)K^{-3/2})`$. With $`\pi`$ the open law of $`n_i`$, which has an exponential tail, dominated convergence gives

```math
\frac{E_{N-1}q}{E_Nq}=\frac{\sum\pi q\,u_{j+1}\big/\sum\pi u_{j+1}}{\sum\pi q\,u_j\big/\sum\pi u_j}=1+\frac{\kappa_K}{u_0}\Bigl(E n_i-\frac{E[n_iq]}{E[q]}\Bigr)+o(1/K) .
```

The constant $`d_0`$ cancels. (For the first sum note $`P(Y=N-1-j)=u_{j+1}`$.) The law $`\pi q/Eq`$ is the open M/M/(c+1) law with the same load, so the bracket tends to $`L_c-L_{c+1}`$ at the limiting load, and $`\kappa_K/u_0\sim 1/(K\sigma^2)`$, the same for both kinds of upgrade. Therefore the light centre wins for large $`K`$ if

```math
L_1(t)-L_2(t)\gt L_3(Rt)-L_4(Rt),\qquad t=27/35 .
```

In exact fractions the two sides are $`2.46874\ldots`$ and $`2.46822\ldots`$ The inequality is strict.

*Step 4: the end of greedy.* So, for large $`K`$, after $`4K+1`$ servers the light centre has at least two. The heavies share at most $`4K-1`$, so one has at most 3, and $`\mathrm{TH}\le 3/R=18/19`$.

*Step 5: $`(1;4,\ldots,4)`$ has $`\mathrm{TH}\to 1`$.* $`\mathrm{TH}\le 1`$ because of the light centre. Suppose $`\mathrm{TH}\le\tau\lt 1`$ for infinitely many $`K`$. $`\mathrm{TH}_n=G(n-1)/G(n)`$ is nondecreasing in $`n`$ ($`G`$ is log-concave), so the weights $`G(n)\tau^n`$ are nondecreasing for $`n\le N`$. The total $`Q`$ of independent open queues with loads $`R\tau`$ (four servers) and $`\tau`$ has these weights. Its mean is $`K\,L_4(R\tau)+O(1)\le(\nu-3\eta)K`$ for some $`\eta\gt 0`$, because $`L_4(R)=5.37642\ldots\lt \nu`$ (exact fractions). By Chebyshev $`P(Q\le(\nu-2\eta)K)\to 1`$. But the weights are nondecreasing up to $`N`$, so $`P((\nu-2\eta)K\lt Q\le N)\ge\mathrm{const}\cdot P(Q\le(\nu-2\eta)K)`$, with a positive constant depending on $`\eta`$ and $`\nu`$ only. That is a contradiction. ∎

**A finite example.** $`K=100`$, workloads 50 (light) and 157 (100 heavies), $`N=580`$, $`C=401`$. Greedy, with every choice between different kinds of centre strict, ends with 2 servers at the light centre, 4 at 99 heavies and 3 at one. The allocation $`(1;4,\ldots,4)`$ has the higher throughput, and greedy loses 4.0936 %. Two programs: exact integers (`check_large_loss_exact.py`), and direct convolution of the definition in extended precision with positive terms only, where every comparison has relative margin above $`10^{-5}`$ against an error bound of $`10^{-14}`$ (`check_large_loss_direct.cpp`).

**Upper bound.** The trivial one is $`\mathrm{TH}(\text{best})\le N/\sum\rho_i\le N\,\mathrm{TH}(1,\ldots,1)\le N\,\mathrm{TH}(\text{greedy})`$. A bound that does not grow with $`N`$ is [Theorem H](#10-theorem-h-at-least-half-in-the-closed-network): greedy never loses more than one half. The exact supremum of the loss is open; by [Theorem J](#12-theorem-j-two-heavy-classes-are-worse-than-one) it is at least $`169/3169`$.

## 6. Theorem E: at least half, in the averaged model only

The *averaged model* replaces the closed network by independent open M/M/c queues whose common rate $`T`$ is tuned so that the mean total number of jobs is $`N`$: $`\sum_iL_{c_i}(\rho_iT)=N`$. $`N`$ may be any positive real. $`T`$ is increasing in the servers. It is a known kind of approximation; **Theorem E by itself says nothing exact about the closed network.** For the closed network the same factor is Theorem H, with another proof, and [Theorem I](#11-theorem-i-closed-against-open-and-a-changed-rule) compares the two models.

**Theorem E.** In the averaged model greedy always reaches at least half of the best $`T`$. (Added later: [Theorem L](#14-theorem-l-greedy-reaches-at-least-07-in-the-averaged-model) raises this to 0.7 in the averaged model. Its proof uses the one below.)

*Proof.* Let $`g`$ be greedy's allocation, $`o`$ a best one, $`T_o\gt T_g`$. Then $`g_j\gt o_j`$ for some $`j`$. Let $`c`$ be greedy's allocation just before $`j`$ got its last server, and $`T'`$ the rate just after. So $`T'\le T_g`$ and $`c_j\ge o_j`$. Suppose $`T_o\ge 2T'`$. Put $`a_i=\rho_iT'`$ and $`\gamma_i=L_{c_i}(a_i)-L_{c_i+1}(a_i)`$, the gain at $`i`$.

* $`a_j\le\rho_jT_o/2\lt o_j/2\le c_j/2`$, and $`a_i\lt c_i`$ for $`i\ne j`$ since $`T'`$ is feasible after the step.
* $`N=\sum_iL_{c_i}(a_i)-\gamma_j`$, and $`N\gt T_o\sum\rho_i\ge 2\sum a_i`$. So $`L_{c_i}(a_i)\gt 2a_i`$ for some $`i`$ ($`i=j`$ is not excluded here; it is covered by the last line).
* Greedy preferred $`j`$. If $`\gamma_i\gt \gamma_j`$, then upgrading $`i`$ instead would leave a mean total below $`N`$ at rate $`T'`$, that is, a rate above $`T'`$. So $`\gamma_i\le\gamma_j`$ for all $`i`$.

*$`\gamma_j\le 7/15`$.* If $`c_j=1`$, the gain

```math
\frac{a}{1-a}-\frac{a}{1-a^2/4}=\frac{a^2(4-a)}{(1-a)(2+a)(2-a)}
```

increases with $`a`$ on $`(0,1)`$ and is $`7/15`$ at $`a=1/2`$. If $`c=c_j\ge 2`$, the gain is at most the mean number $`Q_c`$ of waiting jobs, $`Q_c(a)\le Q_c(c/2)=P(\text{wait})`$ at load $`c/2`$. $`P(\text{wait})=2w_c/(\sum_{j\lt c}w_j+2w_c)`$ with $`w_j=(c/2)^j/j!`$. Here $`w_{c-1}=2w_c`$ and $`w_{c-2}=\frac{4(c-1)}{c}w_c\ge 2w_c`$, so $`P(\text{wait})\le 1/3`$.

*$`\gamma_i\gt 7/15`$.* If $`c_i=1`$, $`a/(1-a)\gt 2a`$ means $`a\gt 1/2`$, so the gain exceeds $`7/15`$. If $`c=c_i\ge 2`$, then $`Q_c(a)\gt a`$. With $`\delta=c-a`$, $`Q_c=P_c(\text{wait})\,a/\delta`$, so $`\delta\lt 1`$ and $`a\gt c-1\ge 1`$. As $`P_{c+1}(\text{wait})\le P_c(\text{wait})`$, $`Q_{c+1}/Q_c\le\delta/(1+\delta)\lt 1/2`$, so the gain exceeds $`a/2\gt 1/2\gt 7/15`$.

So $`\gamma_i\gt \gamma_j`$, a contradiction (for $`i=j`$ it would say $`\gamma_j\gt \gamma_j`$). Hence $`T_o\lt 2T'\le 2T_g`$. ∎

---

Sections 7 to 9 were written by the referee of sections 1 to 6. Section 7 reproves the 1988 theorem for two centres and may follow the original proof. Section 8 may be known: Dallery and Stecke (1990) and work of Yao and Shanthikumar were not read in full.

## 7. Two centres: throughput is concave in each server number and supermodular

Two centres, $`N\ge 1`$ jobs, $`a`$ and $`b`$ servers, $`\alpha=1/\rho_1`$, $`\beta=1/\rho_2`$. State $`n`$ = jobs at centre 1, $`0\le n\le N`$. Rates down $`D_n=\alpha\min(n,a)`$, up $`U_n=\beta\min(N-n,b)`$. Stationary law $`\pi`$, $`T=T(a,b)=ED=EU`$. Put $`\phi_n=\pi(n)D_n=\pi(n-1)U_{n-1}`$ for $`1\le n\le N`$, $`\phi_0=\phi_{N+1}=0`$, and

```math
\Delta_n=\frac1{\phi_n}\sum_{j\lt n}\pi(j)(T-D_j),\qquad 1\le n\le N .
```

**(1) Poisson equation.** $`D_n(1-\Delta_n)+U_n\Delta_{n+1}=T`$ for $`0\le n\le N`$ (terms with $`D_0=0`$ and $`U_N=0`$ are absent). *Proof.* Multiply by $`\pi(n)`$: $`\phi_n-\phi_n\Delta_n+\phi_{n+1}\Delta_{n+1}=\pi(n)D_n+\pi(n)(T-D_n)=\pi(n)T`$; for $`n=N`$ use $`\sum\pi(j)(T-D_j)=0`$.

**(2) $`0\le\Delta_n\le 1`$.** $`D`$ is nondecreasing in $`n`$, so $`E[D\mid X\lt n]\le ED=T`$, hence $`\Delta_n\ge 0`$. Also $`\phi_n(1-\Delta_n)=\sum_{j\ge n}\pi(j)(T-U_j)\ge 0`$, since $`U`$ is nonincreasing and $`EU=T`$.

**(3) $`\Delta_n`$ is nonincreasing in $`n`$.** Let $`\delta_k=\Delta_k-\Delta_{k+1}`$, $`1\le k\le N-1`$. Subtracting (1) at $`k-1`$ from (1) at $`k`$, for $`1\le k\le N`$,

```math
U_k\delta_k-D_{k-1}\delta_{k-1}=g_k:=d_k(1-\Delta_k)-u_k\Delta_k,\qquad d_k=\alpha\,1(k\le a),\quad u_k=\beta\,1(k\ge N-b+1).
```

Suppose $`\delta_k\lt 0`$ for some $`k`$, and take the smallest. Then $`g_k\lt 0`$, so $`u_k=\beta`$, and $`u_j=\beta`$ for all $`j\ge k`$. If $`d_k=\alpha`$, then $`\Delta_k\gt \alpha/(\alpha+\beta)`$. Now go up from $`j=k`$. If $`\delta_k,\ldots,\delta_j\lt 0`$, then $`\Delta_{j+1}\gt \Delta_k`$, and $`g_{j+1}\le 0`$: if $`d_{j+1}=\alpha`$, then $`d_k=\alpha`$ too and $`\Delta_{j+1}\gt \alpha/(\alpha+\beta)`$; if $`d_{j+1}=0`$, then $`g_{j+1}=-\beta\Delta_{j+1}\le 0`$. So $`U_{j+1}\delta_{j+1}=D_j\delta_j+g_{j+1}\lt 0`$. For $`j+1\lt N`$ this gives $`\delta_{j+1}\lt 0`$. For $`j+1=N`$ it says $`0\lt 0`$. Contradiction.

**(4) One more server at centre 2 lowers every $`\Delta_n`$.** Let $`'`$ denote $`(a,b+1)`$ and $`\epsilon_n=\Delta'_n-\Delta_n`$. Subtracting (1) for the two systems and multiplying by $`\pi(n)`$ (the law for $`(a,b)`$),

```math
\phi_n\epsilon_n-\phi_{n+1}\epsilon_{n+1}=\pi(n)s_n,\qquad s_n=(U'_n-U_n)\Delta'_{n+1}-(T'-T),\qquad U'_n-U_n=\beta\,1(n\le N-b-1).
```

By (2) and (3) for the primed system $`s_n`$ is nonincreasing in $`n`$. Summing over all $`n`$ gives $`\sum\pi(n)s_n=0`$. So $`\phi_n\epsilon_n=\sum_{j\ge n}\pi(j)s_j\le 0`$. By symmetry ($`\Delta\to 1-\Delta`$) one more server at centre 1 raises every $`\Delta_n`$.

**(5) Gain formula.**

```math
T(a+1,b)-T(a,b)=\alpha\sum_{n\ge a+1}\pi_{a+1,b}(n)\,(1-\Delta^{a,b}_n),\qquad T(a,b+1)-T(a,b)=\beta\sum_{n\le N-b-1}\pi_{a,b+1}(n)\,\Delta^{a,b}_{n+1}.
```

*Proof.* Average (1) for $`(a,b)`$ over the stationary law of the other system and use its detailed balance.

**Proposition 7.1.** (i) $`T(a,b+2)-T(a,b+1)\le T(a,b+1)-T(a,b)`$, and the same in $`a`$. (ii) $`T(a+1,b+1)-T(a,b+1)\ge T(a+1,b)-T(a,b)`$.

*Proof.* Raising $`b`$ makes $`\pi`$ larger in the likelihood-ratio order, as $`\pi_{a,b+1}(n)/\pi_{a,b}(n)`$ is a constant times $`(b/(b+1))^{(N-n-b)^+}`$. (ii) By (5) the gain is an average of $`1(n\ge a+1)(1-\Delta_n)`$, which is nondecreasing in $`n`$ by (2) and (3), and it rises pointwise by (4) and in the law. (i) The gain is an average of $`1(n\le N-b-1)\Delta_{n+1}`$, nonincreasing in $`n`$; when $`b`$ rises, the function falls (by (4), and fewer $`n`$) and the law moves up. ∎

**Corollary (two centres).** (a) $`T(k,C-k)`$ is concave in $`k`$. (b) If $`(a,b)`$ is optimal for $`a+b`$ servers, every best single addition is optimal for $`a+b+1`$ servers. So greedy is optimal for $`M=2`$, for all $`N`$, $`C`$, workloads and choices at ties.

*Proof.* (a) By (ii) then (i): $`T(a+1,b-1)-T(a,b-1)\le T(a+1,b)-T(a,b)`$ and $`T(a-1,b+1)-T(a,b+1)\le T(a-1,b)-T(a,b)`$. Adding, and using (i) in $`a`$ and in $`b`$, $`T(a+1,b-1)+T(a-1,b+1)\le T(a,b-1)+T(a,b+1)\le 2T(a,b)`$.

(b) Let $`(a',b')`$ be optimal for $`a+b+1`$, say $`a'\ge a+1`$ (otherwise $`b'\ge b+1`$, symmetric). If $`a'=a+1`$ we are done. Otherwise $`b\ge 2`$ and $`T(a+2,b-1)-T(a+1,b-1)\le T(a+1,b-1)-T(a,b-1)\le T(a+1,b)-T(a,b)`$, so $`T(a+2,b-1)-T(a+1,b)\le T(a+1,b-1)-T(a,b)\le 0`$. By (a) $`T(a+1+j,b-j)`$ is nonincreasing for $`j\ge 0`$, so $`T(a+1,b)\ge T(a',b')`$. ∎

(Checks: `check_two_centres.py`, exact fractions, 1904 cases of (1) to (5), Proposition 7.1 and the greedy statement with all ties. `check_sections_7_8.py`, a separate program, 5880 systems.)

## 8. Theorem F: equal workloads

**Theorem F.** All workloads equal, any $`M`$, $`N`$, $`C\ge M`$. The balanced allocation (server numbers differing by at most one) is optimal, and greedy, with any choice at ties, ends at an optimal allocation. If $`N`$ is larger than the smallest server number in the balanced allocation for $`C-1`$ servers, every greedy step is a strict preference for a centre with the fewest servers.

*Proof.* Let $`1\le a\lt b`$, $`A=f_{a+1}*f_b`$, $`B=f_a*f_{b+1}`$. For two centres of equal workload $`T`$ is symmetric, and by Corollary (a) of section 7 concave along $`a+b`$ constant, so moving one server towards balance does not lower it: $`T_n(a+1,b)\ge T_n(a,b+1)`$ for every number $`n\ge 1`$ of jobs. As $`T_n(A)=A_{n-1}/A_n`$, this says $`B_n/A_n\ge B_{n-1}/A_{n-1}`$: $`B/A`$ is nondecreasing on all $`n`$. It equals 1 for $`n\le a`$, and $`B_{a+1}-A_{a+1}=f_a(a+1)-f_{a+1}(a+1)\gt 0`$, because $`b\ge a+1`$. So it is constant on $`0..N`$ iff $`N\le a`$. By Lemma 1, in any network with other centres as well, $`(a+1,b)`$ is at least as good as $`(a,b+1)`$, strictly if $`N\gt a`$. For $`M=2`$ the same holds, by Corollary (a) and, for the strict form, by the next paragraph.

*Strictness for $`M=2`$ (added while building this page; read by no referee).* First, $`\Delta_n\gt 0`$ for $`1\le n\le N`$: $`D`$ is nondecreasing in $`n`$, and if $`E[D\mid X\lt n]=T`$, then $`D_j=T`$ for all $`j\lt n`$, which is impossible, as $`D_0=0\lt T`$. Next, for $`2\le b\le N`$ the inequality (i) of Proposition 7.1 is strict:

```math
T(a,b+1)-T(a,b)\lt T(a,b)-T(a,b-1).
```

Indeed, at $`n=N-b`$ the averaged function falls from $`\Delta^{a,b-1}_{N-b+1}\gt 0`$ to 0, and this $`n`$ has positive probability. The same holds in $`a`$ for $`2\le a\le N`$. So in the proof of Corollary (a) the sum is strictly below $`2T(a,b)`$ if $`a,b\ge 2`$ and $`\min(a,b)\le N`$. Now let $`1\le a\lt b`$, $`N\gt a`$, equal workloads, and suppose $`T(a+1,b)=T(a,b+1)`$. By concavity and symmetry $`T`$ is then constant along $`a+b`$ constant from $`(a,b+1)`$ to $`(b+1,a)`$. So the second difference at $`(a+1,b)`$ is 0. But $`a+1\ge 2`$, $`b\ge 2`$ and $`a+1\le N`$, a contradiction.

Any allocation becomes balanced by such moves, so balanced is optimal. Greedy: in a balanced allocation with levels $`a`$ and $`a+1`$, upgrading a level-$`a`$ centre is strictly better than upgrading a level-$`(a+1)`$ centre if $`N\gt a`$, so the allocation stays balanced. Once $`N\le a`$ every centre has at least $`N`$ servers, nothing changes TH any more, and TH is maximal. ∎

*Use.* Step 1 of Theorem D ($`a=1,2`$ with $`b=3`$) is the case above, for all $`s`$, without closed forms or a program.

## 9. Proposition G: three centres and seven servers, greedy fails for every large N

**Proposition G.** Workloads $`(1-1/N^2,2,2)`$, $`C=7`$. For all large $`N`$ greedy (any choice at ties) ends at $`(2,3,2)`$ or $`(2,2,3)`$, and $`(1,3,3)`$ is strictly better, with loss $`(1+o(1))/N^2`$. An arbitrarily small change of the third workload makes every step strict. So in Theorem B, $`N_0(\rho,C)`$ cannot be bounded in terms of $`M`$ and $`C`$ alone.

*Proof.* Let $`q=1-1/N^2`$. All estimates below are uniform for $`q`$ near 1. From $`(1,1,1)`$: a second server at centre 2 (or 3) leaves one bottleneck, with $`1/2-\mathrm{TH}`$ exponentially small; at centre 1 it leaves two, with $`1/2-\mathrm{TH}`$ of order $`1/N`$. Next, $`(1,2,2)`$ has $`\mathrm{TH}\to 1`$ while the other two options keep $`\mathrm{TH}\le 1/2`$.

From $`(1,2,2)`$ compare $`(2,2,2)`$ and $`(1,3,2)`$ (which is as good as $`(1,2,3)`$ by symmetry). By the expansion of Theorem B, $`1-\mathrm{TH}(2,2,2)=1/N+(\beta_1-1)/N^2+O(N^{-3})`$. For $`(1,3,2)`$, $`G(z)=K(z)/((1-z)(1-qz))`$ with $`K`$ analytic for $`z`$ of modulus below $`3/2`$. The coefficients of $`1/((1-z)(1-qz))`$ are $`u_n=\sum_{j\le n}q^j`$, and $`u_N=N+1/2+O(1/N)`$, $`q^N=1-1/N+O(N^{-2})`$. So

```math
1-\mathrm{TH}=\frac{G(N)-G(N-1)}{G(N)}=\frac{K(1)\,(1-1/N+O(N^{-2}))}{K(1)(N+1/2)-K'(1)+O(1/N)}=\frac1N+\frac{\beta_2-3/2}{N^2}+O(N^{-3}),
```

with $`\beta_2=K'(1)/K(1)`$ at $`q=1`$. By the formulas of Lemma 2, $`\beta_2-\beta_1=(\log E_2)'(1)-(\log E_1)'(1)=43/18-4/3=19/18`$. Hence

```math
\mathrm{TH}(2,2,2)-\mathrm{TH}(1,3,2)=\frac{19/18-1/2+o(1)}{N^2}=\frac{5/9+o(1)}{N^2}\gt 0 .
```

From $`(2,2,2)`$, a third server at centre 2 or 3 leaves one bottleneck, at centre 1 two, so greedy ends at $`(2,3,2)`$ or $`(2,2,3)`$, where $`\mathrm{TH}\le 2/2=1`$. But for $`(1,3,3)`$ the smallest pole is $`1/q`$ and the others are at least $`3/2`$, so TH is $`1/q`$ minus an exponentially small number, that is $`1+1/N^2+O(N^{-4})`$. The only ties are between centres 2 and 3; both choices lead to the same comparison, and a tiny change of $`\rho_3`$ removes them. (For fixed $`N\ge 3`$ the difference of the two throughputs is a rational function of $`\rho_3`$. It is not identically zero: as $`\rho_3\to 0`$, a server at centre 3 gains nothing in the limit, and one at centre 2 does.) ∎

(Checks: `check_fixed_servers.py`, exact: true for $`N=16`$ to 40, 60, 100, 160, 240, with $`N^2\cdot`$ loss $`=1.0000`$ from $`N=60`$ on and $`N^2(\mathrm{TH}(2,2,2)-\mathrm{TH}(1,3,2))=0.5747`$ at 240, limit $`0.5556`$. False for $`N\le 15`$. `check_section_9.py`, a separate program with 60 digits, also at $`N=1000`$ and 5000.)

---

Sections 10 and 11 were written later by another AI session (Claude) and read by a second fresh AI referee (Claude), except for section 10.10 and the paragraph "Another way" in section 11. Those two come from the audit of prior work, were written out by the AI session that built this page, and have been read by no referee.

## 10. Theorem H: at least half in the closed network

### 10.1 Statement and notation

**Theorem H.** For all $`M`$, $`N`$, $`C\ge M`$, all workloads and all ways of breaking ties, $`\mathrm{TH}(\text{greedy})\ge\frac12\,\mathrm{TH}(\text{best})`$.

**Corollary H.1.** Take any allocation of $`C`$ servers such that moving one server, from any centre with at least two to any other centre, does not raise TH. Then its throughput is at least $`\frac12\,\mathrm{TH}(\text{best})`$. In particular this holds for greedy followed by improving single moves until none is left.

The constant $`1/2`$ is not claimed to be the best one. The smallest ratio known here is $`0.959064\ldots`$ (section 5, the finite example), and by [Theorem J](#12-theorem-j-two-heavy-classes-are-worse-than-one) the infimum is at most $`3000/3169=0.9466\ldots`$ A simpler rule also reaches $`1/2`$, by textbook bounds ([10.10](#1010-a-simpler-rule-with-the-same-guarantee)). So Theorem H is a statement about greedy and local search. It is not the first guarantee for the allocation problem.

One part of the proof, 2 to 39 servers at one centre ([10.7](#107-pair-lemma-for-2-to-39-servers-a-finite-exact-computation)), is a finite computation in exact fractions (`check_half_pairs_exact.py`). A few numerical facts in 10.6 and 10.8 are checked by `check_half_constants.py`.

*Notation.* $`\mathrm{TH}_n=G(n-1)/G(n)`$ is the throughput with $`n`$ jobs, $`\mathrm{TH}_0=0`$. $`L_c(y)`$, $`0\le y\lt c`$, is the mean number of jobs in an open M/M/c queue with load $`y`$, and $`P_c(y)`$ the probability of waiting. $`L_c(y)=y+P_c(y)\,y/(c-y)`$. For $`0\lt y\lt c`$ one has $`0\lt P_c(y)\lt 1`$, and $`P_c`$ increases in $`y`$. So $`L_c(y)/y=1+P_c(y)/(c-y)`$ is increasing. Let $`y_c`$ be the root of $`L_c(y)=2y`$, that is $`P_c(y)=c-y`$. As $`P_c\lt 1`$,

```math
y_c\gt c-1,\qquad L_c(y)\le 2y\ \text{ for }\ y\le c-1,\qquad y_1=\tfrac12 . \qquad\text{(10.1)}
```

A birth-death law increases in lr when births increase or deaths decrease. $`x^+`$ is $`\max(x,0)`$.

### 10.2 Lemma 3: closed against open at a centre

**Lemma 3.** Let $`n`$ have the stationary law of a birth-death chain on $`0..N`$ with births $`g(k)`$ nonincreasing in $`k`$ and deaths $`\min(k,c)`$, and let $`y=E\min(n,c)`$. Then $`y\lt c`$ and $`E\,n\le L_c(y)`$.

The method, a ratio of two laws that is log-concave, is that of W. Whitt (1985), who applied it to open and closed networks (abstract read only; see [PRIOR_WORK.md](PRIOR_WORK.md)). We count the lemma as a tool, not as a result.

*Proof.* $`P(n=0)\gt 0`$, so $`y\lt c`$. Let $`p`$ be the law of $`n`$ and $`p'`$ the M/M/c law with load $`y`$. Then $`E'\min(n,c)=y`$ too. The ratio $`v=p/p'`$ satisfies $`v(k+1)/v(k)=g(k)/y`$, which is nonincreasing. So the set where $`v\ge 1`$ is an interval $`k_1..k_2`$. It is not empty, and $`k_2`$ is finite. Put $`\delta=p-p'`$. Then $`\sum\delta(n)=0`$ and $`\sum\delta(n)\min(n,c)=0`$.

If $`k_2\lt c`$, then $`\delta\lt 0`$ for $`n\ge c`$, and $`E\,n-E'n=\sum\delta(n)(n-c)^+\le 0`$.

Let $`k_2\ge c`$. If $`k_1\ge c`$, then $`\delta\lt 0`$ on $`0..c-1`$ and $`\sum\delta(n)(c-n)^+\lt 0`$, a contradiction. So $`k_1\le c-1`$. Take $`t_1`$ in $`(k_1-1,k_1)`$ and $`t_2`$ in $`(k_2,k_2+1)`$, so $`t_1\lt c\lt t_2`$. Put $`\beta=(t_2-t_1)/(c-t_1)\gt 1`$ and $`h(n)=n-(1-\beta)t_1-\beta\min(n,c)`$. This function is linear with slope $`1-\beta\lt 0`$ up to $`c`$ and with slope 1 after $`c`$, and it vanishes at $`t_1`$ and $`t_2`$. So $`h\le 0`$ on $`k_1..k_2`$, where $`\delta\ge 0`$, and $`h\gt 0`$ elsewhere, where $`\delta\lt 0`$. Hence $`E\,n-E'n=\sum\delta(n)h(n)\le 0`$. ∎

*Use.* In a closed network with $`M\ge 2`$ centres the law of $`n_i`$ is of this kind, with $`y=\rho_i\mathrm{TH}`$: the births at $`k`$ are $`\rho_iH(N-k-1)/H(N-k)`$, with $`H`$ the convolution of the other centres, which is log-concave.

### 10.3 Lemma 4: throughput is concave in the number of jobs

**Lemma 4.** $`\mathrm{TH}_n`$ is nondecreasing and concave in $`n\ge 0`$.

This is known: Shanthikumar and Yao, *Mathematics of Operations Research* 13 (1988), 524–534, prove it also with several servers per centre (abstract read only). A proof is included so that the text is complete.

*Proof.* Call a centre with service rates $`D(0)=0`$, $`D(k)=f(k-1)/f(k)`$ *good* if $`D`$ is concave and nondecreasing. Each centre here is good, as $`D(k)=\min(k,c)/\rho`$. A network of two centres is, seen from outside, one centre with rate $`\mathrm{TH}_n`$. So by induction it is enough to show: for two good centres with rates $`D`$ and $`E`$, $`\mathrm{TH}_n`$ is concave. It is then nondecreasing, because it is nonnegative for all $`n`$.

Run four cyclic two-centre systems W, X, Y, Z with $`N`$, $`N+1`$, $`N+1`$, $`N+2`$ jobs. Let $`x`$ be the number at centre 1 in W, and $`x+p_X`$, $`x+p_Y`$, $`x+p_Z`$ the numbers at centre 1 in the others. We keep $`p=(p_X,p_Y,p_Z)`$ in the set $`S`$ of the six triples of the table. The numbers at centre 2 are those of W plus $`(1-p_X,1-p_Y,2-p_Z)`$, and this map sends $`S`$ to itself. Let $`d_1=D(x+1)-D(x)`$ and $`d_2=D(x+2)-D(x+1)`$, so $`d_1\ge d_2\ge 0`$. Departures from centre 1: at rate $`D(x)`$ all four systems have one together. In addition

| $`p`$ | systems that have a departure together, with the rate |
|---|---|
| (1,1,2) | X and Z at rate $`d_2`$; Y and Z at rate $`d_2`$; X, Y and Z at rate $`d_1-d_2`$ |
| (1,1,1) | X, Y and Z at rate $`d_1`$ |
| (1,0,1) | X and Z at rate $`d_1`$ |
| (0,1,1) | Y and Z at rate $`d_1`$ |
| (0,0,1) | Z at rate $`d_1`$ |
| (0,0,0) | none |

Each system gets its right rate, and $`p`$ stays in $`S`$. Departures from centre 2 follow the same table for the numbers at centre 2.

Let $`k_1`$ be the number of departures from centre 1 in X and Y minus those in W and Z, and $`k_2`$ the same for centre 2, with starting values such that $`k_2-k_1=s:=p_X+p_Y-p_Z`$ at time 0. This then holds always, as a departure from centre 1 lowers a system's count by one and a departure from centre 2 raises it. In the order of the table $`s=0,1,0,0,-1,0`$. The minimum $`\min(k_1,k_2)`$ never falls: the only event at centre 1 that lowers $`k_1`$ is a departure in Z alone at $`p=(0,0,1)`$; there $`s=-1`$, $`k_2=k_1-1`$, and the minimum stays $`k_2`$. Centre 2 is the mirror image. As $`k_1`$ and $`k_2`$ differ by at most 1, the long-run rate of $`k_1`$ is nonnegative. By the ergodic theorem that rate is $`2\,\mathrm{TH}_{N+1}-\mathrm{TH}_N-\mathrm{TH}_{N+2}`$. ∎

### 10.4 Reduction to a pair of centres

Suppose $`T_o\gt 2T_g`$, with $`T_o`$ the best and $`T_g`$ the greedy throughput, and allocations $`o`$ and $`g`$ of $`C`$ servers each. For $`M=1`$ there is one allocation, and for $`M=2`$ greedy is optimal ([section 7](#7-two-centres-throughput-is-concave-in-each-server-number-and-supermodular), Corollary (b)). So $`M\ge 3`$. Some $`j`$ has $`g_j\gt o_j\ge 1`$. Consider the step at which greedy gave centre $`j`$ its last server, from $`b:=g_j-1\ge o_j`$ to $`b+1`$. Let $`B`$ be the allocation after it and $`T=\mathrm{TH}_N(B)`$. More servers never lower TH (section 1), so $`T\le T_g\lt T_o/2`$. Then

```math
x:=\rho_jT\lt \rho_jT_o/2\le o_j/2\le b/2, \qquad\text{(10.2)}
```

```math
N=\sum_kE_o\,n_k\ge T_o\sum_k\rho_k\gt 2T\sum_k\rho_k . \qquad\text{(10.3)}
```

By Lemma 3, (10.2) and (10.1), $`E_B\,n_j\le L_{b+1}(x)\le 2x`$. So by (10.3) some $`i\ne j`$ has $`E_B\,n_i\gt 2y`$ with $`y:=\rho_iT`$. Let $`i`$ have $`a`$ servers in $`B`$. By Lemma 3, $`L_a(y)\ge E_B\,n_i\gt 2y`$. Also $`E_B\,n_j\ge x`$. So

```math
y_a\lt y\lt a,\qquad E_B(n_i+n_j)\gt 2y+x . \qquad\text{(10.4)}
```

Put $`m_0=\lfloor 2y+x\rfloor`$. Let $`A`$ be $`B`$ with one server moved from $`j`$ to $`i`$: $`(i:a+1,\ j:b)`$ instead of $`(i:a,\ j:b+1)`$. Greedy could have gone to $`A`$, so $`\mathrm{TH}_N(A)\le\mathrm{TH}_N(B)`$. We show $`\mathrm{TH}_N(A)\gt\mathrm{TH}_N(B)`$, a contradiction.

Let $`A_s,B_s`$ be the convolutions of the two centres $`i,j`$ under $`A`$ and $`B`$, $`r_s=A_s/B_s`$, $`H`$ the convolution of the other centres ($`M\ge 3`$), $`g(s)=H_{N-s-1}/H_{N-s}`$ the throughput of the others with $`N-s`$ jobs, $`g(N)=0`$. Let $`P_n(s)=B_sH_{n-s}/G_B(n)`$. Then $`G_A(n)/G_B(n)=E_{P_n}r`$ and $`P_{N-1}(s)=P_N(s)g(s)/T`$. So $`\mathrm{TH}_N(A)\gt\mathrm{TH}_N(B)`$ iff $`E_{P_N}r\lt E_{P_{N-1}}r`$, and this holds iff, for any constant $`K`$,

```math
\sum_sP_N(s)\,(r_s-K)\,\bigl(1-g(s)/T\bigr)\lt 0 . \qquad\text{(10.5)}
```

Also $`E_{P_N}g=T`$. By Lemma 4, $`g`$ is concave and nonincreasing in $`s`$. Interpolate it linearly. By Jensen $`g(E_{P_N}S)\ge T`$ with $`S=n_i+n_j`$. Let $`t^*`$ be the largest $`s`$ with $`g(s)\ge T`$. By (10.4), $`m_0\le t^*\lt N`$.

**Pair Lemma.** Let $`a,b\ge 1`$, $`y_a\lt y\lt a`$, $`0\lt x\lt b/2`$, $`m_0=\lfloor 2y+x\rfloor`$, and let $`r_s`$ be computed with loads $`y`$ at $`i`$ and $`x`$ at $`j`$. Then $`r_u\le\min_{s\lt u}r_s`$ for every $`u\ge m_0+1`$, and $`r_{m_0+1}\lt 1`$.

($`r_s`$ depends only on $`\lambda=x/y`$, so the loads $`\rho_i,\rho_j`$ give the same $`r`$.)

*End of the proof of Theorem H, given the Pair Lemma.* Take $`K=\min_{s\le t^*}r_s`$. For $`s\gt t^*\ge m_0`$ we get $`r_s\le\min_{s'\lt s}r_{s'}\le K`$. So every term in (10.5) is at most 0. If the sum were 0, all terms would vanish. $`g(0)\gt T`$, as $`g`$ is nonincreasing, has mean $`T`$, and $`g(N)=0\lt T`$. So $`r_0=K`$, that is $`K=1`$, and $`r_N=K=1`$. But $`r_N\le r_{m_0+1}\lt 1`$, as $`N\ge m_0+1`$. Contradiction. ∎

(Test of the steps, not of the bound: `check_half_end_to_end.py`, `check_half_failing_networks.py`.)

### 10.5 General facts about the pair

Scale $`\rho_i=1`$, $`\rho_j=\lambda=x/y`$. By (10.2) and (10.4), $`\lambda\lt b/(2y_a)`$. Let $`m=n_j`$, $`n_i=s-m`$, $`\theta=a/(a+1)`$, $`\eta=b/(b+1)`$.

**Monotone in $`\lambda`$.** With $`E^B_s`$ the mean for the pair with $`s`$ jobs under $`(a,b+1)`$,

```math
r_s=E^B_s\bigl[\theta^{(n_i-a)^+}\eta^{-(m-b)^+}\bigr] . \qquad\text{(10.6)}
```

The bracket is nondecreasing in $`m`$, and the law of $`m`$ increases (lr) with $`\lambda`$. So $`r_s`$ is nondecreasing in $`\lambda`$.

**Few jobs.** For $`s\le a`$, $`r_s\ge 1`$. On $`0..b`$, $`r`$ is nonincreasing, since $`r_s/r_{s-1}=\mathrm{TH}_s(B)/\mathrm{TH}_s(A)`$ (pair alone) and the last server at $`j`$ does nothing with $`s\le b`$ jobs. (10.7)

**If $`r`$ is nonincreasing on all $`s`$, the Pair Lemma holds.** (10.8) Always $`m_0\ge a`$: $`2y\gt 2(a-1)\ge a`$ for $`a\ge 2`$, and $`2y\gt 1`$ for $`a=1`$. So it is enough that $`r_{a+1}\lt 1`$, where $`b\ge a`$ in every case in which (10.8) is used. If $`b\gt a`$, then $`A_{a+1}`$ and $`B_{a+1}`$ differ only in the term $`n_i=a+1`$, which is smaller in $`A`$. If $`b=a`$, $`A_{a+1}-B_{a+1}`$ is a positive multiple of $`\lambda^{a+1}-1`$, and $`\lambda\lt 1`$ as $`\lambda\lt a/(2y_a)`$, $`y_a\gt a-1\ge a/2`$ for $`a\ge 2`$, and $`y_1=1/2`$.

**Criterion P(d).** Let $`s=a+d`$, $`d\ge 1`$. $`\mathrm{TH}_s(A)=a+1-E_A(a+1-n_i)^+`$ and $`\mathrm{TH}_s(B)\le a`$. So if $`E_A(a+1-n_i)^+\le 1`$ with $`s`$ jobs, then $`r_s\le r_{s-1}`$. The number $`n_i`$ increases with $`s`$ and decreases with $`\lambda`$ (lr). So if this holds for $`(d,\lambda)`$, it holds for all larger $`d`$ and smaller $`\lambda`$. Hence P(d) at $`\lambda`$ implies that $`r`$ is nonincreasing on $`s\ge a+d-1`$. In terms of $`m`$: under $`A`$ the weights $`u_m`$ of $`m`$ have births $`\lambda(a+1)`$ from $`m\lt d`$ to $`m+1`$, $`\lambda(a+1-k)`$ from $`d+k-1`$ to $`d+k`$, and deaths $`\min(m,b)`$. P(d) reads

```math
\sum_{k\ge 1}k\,u_{d+k}\le\sum_{m\lt d}u_m . \qquad\text{(10.9)}
```

**All large $`b`$.** (10.10) Let $`b\ge a`$, $`\lambda=b/(2Y)`$ with a fixed $`Y\le y_a`$, and $`d=b+1-a`$. If P(d) holds for this $`b`$, it holds for $`b+1`$. Indeed, with $`u_d=1`$ the terms below $`d`$ are products of $`(b+1-a-i)/(\lambda(a+1))`$, and $`(b+1-a-i)/b`$ is nondecreasing in $`b`$. The terms above are products of $`\lambda(a+1-k)/\min(b+1-a+k,b)`$, $`k\le a`$, and $`b/\min(b+1-a+k,b)`$ is nonincreasing in $`b`$. When P(d) holds, $`r`$ is nonincreasing for all $`s`$: up to $`b`$ by (10.7), and from $`a+d-1=b`$ on by the criterion.

### 10.6 Pair Lemma for one server at centre $`i`$

Here $`a=1`$ and $`y\gt 1/2`$, so $`\lambda\lt b`$. We show that $`r`$ is nonincreasing for all $`s`$; (10.8) then finishes. By (10.7) take $`s\ge b+1`$. Put $`d=s-1\ge b`$, $`e=d-b`$, $`q=b/\lambda\gt 1`$. With one server ($`B`$) or two ($`A`$) at $`i`$, $`\mathrm{TH}_s(A)=2-2P_A(m=d+1)-P_A(m=d)`$ and $`\mathrm{TH}_s(B)=1-P_B(m=d+1)`$. So $`r_s\le r_{s-1}`$ iff $`P_A(m=d+1)\le P_A(m\lt d)+P_B(m=d+1)`$. With weights normalised to 1 at $`m=d`$ put

```math
a_j=\prod_{0\le i\lt j}\frac{\min(d-i,b)}{b},\qquad P=\sum_{j=1}^{d}(q/2)^ja_j,\qquad W=\sum_{j=1}^{d}q^ja_j(1+1/b)^{\min(j,e)} .
```

$`P`$ and $`W`$ are the weights of $`m\lt d`$ under $`A`$ and $`B`$. The point $`m=d+1`$ has weights $`1/q`$ and $`\eta/q`$. The condition becomes

```math
(1-qP)(1+\eta/q+W)\le\eta\,(1+1/q+P) . \qquad\text{(10.11)}
```

As $`a_1=1`$, $`P\ge q/2`$. If $`q^2\ge 2`$, then $`qP\ge 1`$ and (10.11) is trivial. Let $`1\le q\le\sqrt2`$ and $`qP\lt 1`$. The right side is at least $`\eta(1+1/q+q/2)\ge(1+\sqrt2)\eta`$.

*$`b\ge 2`$. The left side decreases in $`q`$.* It is a combination with nonnegative coefficients of $`q^j(1-qP)`$, $`j=-1,0,\ldots,d`$. The derivative of $`q^j(1-qP)`$ is at most 0 if $`d(1-qP)\le q(qP)'`$. In this inequality the left side falls and the right side rises with $`q`$, so it suffices to check $`q=1`$, where it reads $`d(1-P)\le Q:=\sum_{i=1}^{d}(i+1)2^{-i}a_i`$. (If $`P\ge 1`$ at $`q=1`$, then (10.11) is trivial throughout.)

Let $`\omega_j=\prod_{i=1}^{j}(1-i/b)`$, $`P'=\sum_{j=1}^{b-1}2^{-j}\omega_j`$, $`W'=\sum_{j=1}^{b-1}\omega_j`$. Since $`a_j=1`$ for $`j\le e+1`$ and $`a_{e+1+j}=\omega_j`$, at $`q=1`$ we have $`1-P=2^{-e-1}(1-P')`$. As $`\omega_j\ge 1-j(j+1)/(2b)`$ for all $`j\ge 0`$ (for $`j\ge b`$ the right side is at most 0 and $`\omega_j=0`$) and $`\sum_jj(j+1)2^{-j}=8`$,

```math
1-P'\le 4/b . \qquad\text{(10.12)}
```

* $`e\ge 1`$: $`d(1-P)=2^{-e-1}(b+e)(1-P')\le 2^{-e-1}(4+e)\le 5/4`$, by (10.12) for $`b(1-P')`$ and $`1-P'\le 1`$ for $`e(1-P')`$. And $`Q\ge 1+3/4`$.
* $`e=0`$, $`b\ge 12`$: $`Q\ge\sum_{i\ge 1}(i+1)2^{-i}(1-i(i-1)/(2b))=3-12/b\ge 2\ge b(1-P')/2=d(1-P)`$.
* $`e=0`$, $`2\le b\le 11`$: checked exactly (`check_half_constants.py`).

So it is enough to bound the left side at $`q=1`$, $`X_e=(1-P)(1+\eta+W_e)`$, where $`W_e`$ is $`W`$ at $`q=1`$. When $`e`$ grows by one, $`1-P`$ halves, and $`W_{e+1}=(1+1/b)(1+W_e)`$. So $`2(1+\eta+W_e)-(1+\eta+W_{e+1})=\eta-1/b+(1-1/b)W_e\gt 0`$. Hence $`X_e\le X_0`$. As $`W_0=1+W'`$, $`X_0=\frac12(1-P')(2+\eta+W')`$. For $`b\ge 12`$, $`W'\le\sum_j\exp(-j^2/(2b))\le\sqrt{\pi b/2}`$ and $`X_0\le(2/b)(3+\sqrt{\pi b/2})\lt 1.23\lt 2.2\lt(1+\sqrt2)\eta`$. For $`2\le b\le 11`$, $`X_0\lt(1+\sqrt2)\eta`$ is checked exactly (same program; the ratio is at most 0.74).

*$`b=1`$.* Then $`d=e+1`$, $`\eta=1/2`$, $`a_j=1`$, $`P=\sum_{j\le d}(q/2)^j`$, $`W=\sum_{j\lt d}(2q)^j+(2q)^d/2`$, both sums from $`j=1`$. At $`q=1`$ both sides of (10.11) equal $`3/2-2^{-d-1}`$. For $`1\le q\le\sqrt2`$ with $`qP\lt 1`$: $`(qP)'\ge q\ge 1`$, $`1-qP\le 2^{-d}`$, the derivative of $`W`$ is at most $`dW/q`$, and $`d2^{-d}\le 1/2`$. So the derivative of the left side is at most $`-(1+W)+W/2\le-1`$, that of the right side is at least $`-1/(2q^2)\ge-1/2`$, and left minus right falls. So (10.11) holds. ∎

(At $`a=b=1`$, $`\lambda=1`$ there is equality for all $`s`$. With a constant below 2 in place of 2, $`\lambda\gt b`$ would be allowed for $`a=1`$ and every $`b`$, and then $`r_s`$ grows without bound. So 2 is the limit of this method. It is not claimed that $`1/2`$ is the best constant.)

### 10.7 Pair Lemma for 2 to 39 servers: a finite exact computation

Let $`2\le a\le 39`$, and let $`Y\lt y_a`$ be rational, close to $`y_a`$ ($`L_a(Y)\lt 2Y`$ checked exactly). Then $`\lambda\lt b/(2Y)`$ and $`m_0+1\ge\lfloor(2+\lambda)Y\rfloor+1`$.

For each $`a`$ the programs go through $`b=1,2,\ldots`$ until $`b\ge a`$ and P(b+1−a) holds at $`\lambda=b/(2Y)`$. From then on (10.10) and (10.8) settle all larger $`b`$. For each earlier $`b`$ they split $`(0,b/(2Y)]`$ into finitely many intervals $`[l_1,l_2]`$. On each they find $`d`$ with P(d) at $`l_2`$, put $`u=\lfloor(2+l_1)Y\rfloor+1`$ and verify

```math
u\ge a+d-1,\qquad r_u(l_2)\lt 1,\qquad r_u(l_2)\lt r_s(l_1)\ \text{ for all } s\le a+d-2 .
```

*Why this suffices.* Let $`\lambda`$ be in $`[l_1,l_2]`$ and $`u'\ge m_0+1`$. Then $`u'\ge u\ge a+d-1`$. By P(d), $`r(\lambda)`$ is nonincreasing on $`s\ge a+d-1`$. So $`r_{u'}(\lambda)\le r_s(\lambda)`$ for $`a+d-1\le s\le u'`$. By (10.6), for $`s\le a+d-2`$,

```math
r_{u'}(\lambda)\le r_u(\lambda)\le r_u(l_2)\lt r_s(l_1)\le r_s(\lambda) .
```

Also $`r_{m_0+1}(\lambda)\le r_u(l_2)\lt 1`$.

`check_half_pairs_exact.py` does this in exact fractions, with 13,744 intervals, and evaluates P(d) as $`E_A(a+1-n_i)^+\le 1`$ from the state weights. No $`b`$ above 86 is needed. `check_half_pairs_float.py` is a second program without shared code. It uses (10.9), other intervals (3,443), and double precision with relative margin $`10^{-9}`$ on sums of positive terms. The smallest relative margin it finds is 0.00098, at $`a=18`$, $`b=30`$. The proof rests on the exact program.

### 10.8 Pair Lemma for 40 or more servers

Let $`a\ge 40`$ and $`\xi=\lambda(a+1)`$. By (10.1), $`\lambda\lt b/(2(a-1))`$, so $`\xi\lt\frac{41}{78}b\lt 0.5257\,b`$. Let

```math
d=\lceil 1.25\,\xi+1.5\rceil\ge 2,\qquad \xi\le\xi_d:=(d-1.5)/1.25,\qquad d\lt 1.25\,\xi+2.5 .
```

**(a) P(d) holds.** Normalise $`u_d=1`$. Terms above $`d`$ have ratios at most $`\xi/\min(d+k,b)`$. Terms below have ratios $`\min(d-i,b)/\xi`$, $`i=0,1,\ldots`$

* $`d\gt b`$: above, $`\sum_kk\,u_{d+k}\le r/(1-r)^2\lt 2.34`$ with $`r=0.5257`$. Below, the first two terms are at least $`1.9`$ and $`1.9^2`$.
* $`d\le b`$, $`2\le d\le 60`$: the ratios above are at most $`\max(\xi_d/(d+k),\min(\xi_d/d,41/78))`$, those below at least $`(d-i)/\xi_d`$. With these bounds the inequality is checked exactly for each $`d`$ (`check_half_constants.py`; below divided by above is at least 4.1).
* $`d\le b`$, $`d\ge 60`$: the ratios above are below $`0.8`$, so $`\sum_kk\,u_{d+k}\lt 0.8/0.2^2=20`$. Below, the ratios are at least $`1.25(d-i)/(d-1.5)`$, which is above $`1.25`$ for $`i=0,1`$ and increasing in $`d`$ for $`i\ge 2`$. With $`1.25`$ for $`i=0,1`$ and the values at $`d=60`$ for $`2\le i\le 13`$ the first 14 terms already add up to more than 20 (same program).

So $`r`$ is nonincreasing on $`s\ge a+d-1`$.

**(b) Size of $`\xi`$.** If $`a+d\le b+1`$, then $`r`$ is nonincreasing everywhere by (10.7), and (10.8) finishes. Otherwise $`b\lt a+d-1\lt a+1.5+1.25\cdot\frac{41}{78}b`$, so $`b\lt 2.917(a+1.5)`$ and $`\xi\lt 1.5333(a+1.5)\lt 1.591\,a`$.

**(c) Distance.** Let $`u=m_0+1\gt(2+\lambda)y\gt(2+\lambda)(a-1)`$. Then

```math
h:=u-(a+d-1)\gt(2+\lambda)(a-1)-a-1.5-1.25\,\xi=a-3.5-\Bigl(\frac14+\frac{2}{a+1}\Bigr)\xi\ge a\,(0.9125-0.2988\,\xi/a)\gt 0 .
```

**(d) An upper bound.** Let $`O'`$ be the M/M/(b+1) law with load $`\lambda a`$ and $`O`$ the M/M/b law with load $`\xi`$ (which is below $`b`$). The law of $`m`$ in (10.6) with $`u`$ jobs is lr-below $`O'`$ (births $`\lambda\min(u-m,a)\le\lambda a`$). As $`\theta^{(u-m-a)^+}\le\theta^{u-m-a}`$,

```math
r_u\le\theta^{u-a}J,\qquad J:=E_{O'}\bigl[\theta^{-m}\eta^{-(m-b)^+}\bigr]\lt\infty .
```

The weights of $`O'`$ times $`\theta^{-m}\eta^{-(m-b)^+}`$ are those of $`O`$. So $`J`$ is a ratio of normalising constants, and the part of this mean on $`m\le e`$ is $`J\,P_O(m\le e)`$.

**(e) A lower bound.** Let $`0\le e\le d-1`$. With $`a+e`$ jobs the births in (10.6) are $`\lambda a`$ as long as $`m\le e`$. The bracket in (10.6) is nondecreasing in $`m`$, so conditioning on $`m\le e`$ lowers the mean:

```math
r_{a+e}\ge R_e:=E_{O'}\bigl[\theta^{e-m}\eta^{-(m-b)^+}\mid m\le e\bigr]=\theta^eJ\,\frac{P_O(m\le e)}{P_{O'}(m\le e)} .
```

For $`e\le b`$, $`k=e-m`$ under this conditioning has weights $`\prod_{i\lt k}(e-i)/(\lambda a)`$, lr-increasing in $`e`$, so $`R_e`$ is nonincreasing on $`0\le e\le b`$. $`R_0=1`$.

**(f) Comparison.** Let $`e^*=\min(b,d-1)`$. For $`e^*\le e\le d-1`$

```math
\frac{r_u}{R_e}\le\frac{\theta^{u-a-e}}{P_O(m\le e)}\le\frac{\theta^{h}}{P_O(m\le e^*)} .
```

If this is below 1, then $`r_u\lt R_e`$ for these $`e`$, hence for all $`0\le e\le d-1`$ by monotonicity up to $`b`$. So $`r_u\lt r_s`$ for $`a\le s\le a+d-1`$, $`r_u\lt R_0=1`$, and $`r_u\lt 1\le r_s`$ for $`s\le a`$. Together with (a) this is the Pair Lemma. It remains to show $`P_O(m\le e^*)\gt\theta^h`$. As $`\log(1+1/a)\ge 1/(a+1/2)`$ and $`a/(a+1/2)\ge 0.9876`$, (b) and (c) give

```math
\theta^h\le\exp\bigl(-0.9876\,(0.9125-0.2988\,\xi/a)\bigr)\le\exp\bigl(-0.9876\,(0.9125-0.4754)\bigr)\lt 0.65 .
```

* $`d-1\ge b`$: with $`p_b=P_O(m=b)`$ and $`r=\xi/b\lt 0.5257`$, $`P_O(m\gt b)=p_br/(1-r)\lt 1.11\,p_b`$ and $`P_O(m\le b)\ge p_b(1+b/\xi)\gt 2.9\,p_b`$. So $`P_O(m\le b)\gt 2.9/(2.9+1.11)\gt 0.72`$.
* $`d-1\lt b`$, $`d\ge 60`$: relative to weight 1 at $`m=d`$, the weights at $`m\le d-1`$ add up to more than 20 by (a), those at $`m\ge d`$ to less than $`1/(1-0.8)=5`$. So the probability is above $`0.8`$.
* $`d-1\lt b`$, $`2\le d\le 60`$: $`P_O(m\le d-1)`$ falls with $`\xi`$, and $`\theta^h`$ is bounded by a function that rises with $`\xi/a\le\min(\xi_d/40,\,1.591)`$. The inequality at $`\xi_d`$ is checked for each $`d`$ (`check_half_constants.py`; margin at least 0.39).

This proves the Pair Lemma and Theorem H. ∎

### 10.9 Proof of Corollary H.1

Section 10.4 used greedy only to get $`\mathrm{TH}_N(A)\le\mathrm{TH}_N(B)`$. For $`M\ge 3`$ suppose $`\mathrm{TH}(c)\lt\frac12\mathrm{TH}(o)`$ and take $`B=c`$ and $`j`$ with $`c_j\gt o_j`$. Then $`b=c_j-1\ge o_j\ge 1`$, so the move from $`j`$ is allowed, and the rest is unchanged. For $`M=2`$, $`\mathrm{TH}(k,C-k)`$ is concave in $`k`$ (section 7, Corollary (a)), so $`c`$ is optimal. ∎

### 10.10 A simpler rule with the same guarantee

Take an allocation that makes the largest workload per server, $`\max_i\rho_i/c_i`$, as small as possible. Such an allocation is found by giving each further server to a centre where $`\rho_i/c_i`$ is largest. No throughput has to be computed. This rule reaches at least $`1/2`$ as well. The argument is of the kind found in textbooks; the bound $`\min(N/D,1/\beta)`$ and bounds of the form $`N/(D+(N-1)\beta)`$ are classical (balanced job bounds, Zahorjan, Sevcik, Eager and Galler 1982). We claim no novelty for it.

*Proof.* Let $`D=\sum_i\rho_i`$, and let $`\beta`$ be the smallest possible value of $`\max_i\rho_i/c_i`$. In every allocation $`E\,n_i\ge E\min(n_i,c_i)=\rho_i\mathrm{TH}_N`$, so $`\mathrm{TH}_N\le N/D`$. And $`\mathrm{TH}_N\le c_i/\rho_i`$ for every $`i`$, so $`\mathrm{TH}_N\le 1/\beta`$. Now take the chosen allocation. By the product form, for $`k\ge 1`$,

```math
P_N(n_i=k)=\mathrm{TH}_N\,\frac{\rho_i}{\min(k,c_i)}\,P_{N-1}(n_i=k-1) .
```

Multiply by $`k`$ and sum. As $`k/\min(k,c_i)=\max(1,k/c_i)\le 1+(k-1)/c_i`$ and $`\rho_i/c_i\le\beta`$,

```math
E_N\,n_i\le\mathrm{TH}_N\,\bigl(\rho_i+\beta\,E_{N-1}\,n_i\bigr) .
```

Sum over $`i`$: $`N\le\mathrm{TH}_N\,(D+(N-1)\beta)`$. Hence

```math
\mathrm{TH}_N\ge\frac{N}{D+(N-1)\beta}\ge\frac12\min\Bigl(\frac ND,\frac1\beta\Bigr)\ge\frac12\,\mathrm{TH}_N(\text{best}) .
```

The middle step holds because $`D`$ and $`(N-1)\beta`$ are each at most $`N\max(D/N,\beta)`$. ∎

(`check_three_rules.py` checks both bounds for every allocation of 700 small random networks, with $`\beta`$ replaced by $`\max_i\rho_i/c_i`$ of that allocation. In these networks greedy always found the best allocation, and this simpler rule lost up to 22.57 %.)

## 11. Theorem I: closed against open, and a changed rule

For an allocation $`c`$ let $`\lambda_N(c)`$ be the rate of the averaged model of section 6: the root $`t\lt\min_ic_i/\rho_i`$ of $`\sum_iL_{c_i}(\rho_it)=N`$. Let $`y^*_N`$ be the root of $`L_N(y)=N`$ (one M/M/N queue with mean $`N`$). There $`P_N(y)\,y=(N-y)^2`$ and $`P_N\lt 1`$, so $`(N-y)^2\lt y\lt N`$ and

```math
y^*_N\gt N-\sqrt N . \qquad\text{(11.1)}
```

**Theorem I.** For every closed network with $`N`$ jobs and every allocation $`c`$

```math
\lambda_N(c)\le\mathrm{TH}_N(c)\le\frac{N}{y^*_N}\,\lambda_N(c) . \qquad\text{(11.2)}
```

The second bound is an equality for one centre with $`N`$ servers.

*Credit.* Replacing a closed network by an open one with the same mean population is the fixed-population-mean method, formalised by W. Whitt (1984). The lower half of (11.2) follows from the known concavity in the number of jobs. We could not read Whitt (1984), so we make no claim that this comparison is new. See [PRIOR_WORK.md](PRIOR_WORK.md).

*Proof. Lower bound.* For $`M=1`$, $`\mathrm{TH}_N=\min(N,c)/\rho`$: if $`N\ge c`$, then $`\lambda_N\lt c/\rho=\mathrm{TH}_N`$; if $`N\lt c`$, then $`L_c(N)\ge N`$ gives $`\lambda_N\le N/\rho=\mathrm{TH}_N`$. Let $`M\ge 2`$ and $`T=\mathrm{TH}_N`$. By Lemma 3, $`\rho_iT\lt c_i`$ and $`N=\sum E\,n_i\le\sum L_{c_i}(\rho_iT)`$. The right side increases with $`T`$, so $`T\ge\lambda_N`$.

(Another way: let $`S`$ be the total number of jobs in the independent open queues at rate $`\lambda_N`$. Given $`S=n`$ they behave like the closed network with $`n`$ jobs, so $`\lambda_N=E\,\mathrm{TH}_S`$ with $`ES=N`$, and Lemma 4 with Jensen's inequality gives $`\lambda_N\le\mathrm{TH}_N`$.)

*Upper bound.* Let $`t=\lambda_N\le T`$. If $`t=T`$ there is nothing to prove. The total $`S`$ of the independent open queues has weights $`G(n)t^n`$. This is the law of a birth-death chain with births $`t`$ and deaths $`\mathrm{TH}_n`$. By Lemma 4 (concave, nondecreasing, $`\mathrm{TH}_0=0`$), $`\mathrm{TH}_n\ge(T/N)\min(n,N)`$ for all $`n`$. As $`tN/T\lt N`$, $`S`$ is stochastically below the M/M/N law with load $`y=tN/T`$. So $`N=E\,S\le L_N(y)`$ and $`y\ge y^*_N`$. ∎

**The changed rule.** Choose an allocation of $`C`$ servers with the largest $`\lambda_N`$. This is easy to compute. At a fixed rate $`t`$ the smallest value of $`\sum L_{c_i}(\rho_it)`$ is reached by starting from $`c_i=\lfloor\rho_it\rfloor+1`$ and adding each server where the sum falls most ($`L_c(y)`$ is convex in $`c`$ for integers $`c\gt y`$, a known fact: Dyer and Proll 1977, abstract read; proof in [section 13](#13-theorem-k-in-the-averaged-model-single-moves-are-enough)). That adding servers one at a time is optimal at a fixed rate is due to Boxma, Rinnooy Kan and van Vliet (1990). If the starting numbers add up to more than $`C`$, no allocation is stable at rate $`t`$, and $`t`$ is too large. The largest $`t`$ for which the smallest sum is at most $`N`$ is found by bisection. The corollary does not use the convexity, only that $`\lambda_N`$ is largest.

**Corollary I.1.** The throughput of the changed rule is at least $`(y^*_N/N)\,\mathrm{TH}(\text{best})`$, which exceeds $`(1-1/\sqrt N)\,\mathrm{TH}(\text{best})`$, in every network.

*Proof.* $`\mathrm{TH}(\text{chosen})\ge\lambda_N(\text{chosen})\ge\lambda_N(\text{best})\ge(y^*_N/N)\,\mathrm{TH}(\text{best})`$. ∎

So the loss of this rule tends to 0 uniformly as $`N`$ grows. The loss of greedy does not (Theorem J: at least $`169/3169`$ in the limit, for networks with $`N\to\infty`$).

**Limits.** The rule has a better guarantee for many jobs, not better typical results. For $`N\le 4`$ the bound $`1-1/\sqrt N`$ says no more than $`1/2`$. The sharper factor $`y^*_N/N`$ is $`0.5`$, $`0.618`$, $`0.678`$, $`0.715`$, $`0.742`$, $`0.812`$, $`0.864`$, $`0.902`$ for $`N=1,2,3,4,5,10,20,40`$ (rounded). In 700 small random networks (`check_three_rules.py`, fixed seed) greedy always found the best allocation. The changed rule missed it in 101 of them and lost up to 7.05 %.

(Tests: `check_open_comparison.py`, both bounds for every allocation of 150 networks; `check_three_rules.py`, a separate program.)

---

Sections 12 to 16 were written later still, by another AI session (Claude), and read by a third fresh AI referee (Claude), who found no wrong step and asked for corrections of wording and two extra asserts. These are in. Passages marked "found by the referee" come from that referee and were read by one other AI session only. Theorem letters skip $`M`$, $`N`$ and O, since $`M`$ and $`N`$ stand for numbers of centres and jobs. From here on "a single move" takes one server from a centre with at least two and gives it to another centre. $`L_c(y)`$ is the mean number of jobs in an open M/M/c queue with load $`y\lt c`$, and

```math
D_c(y)=L_c(y)-L_{c+1}(y) .
```

## 12. Theorem J: two heavy classes are worse than one

**Theorem J.** The supremum of the loss $`1-\mathrm{TH}(\text{greedy})/\mathrm{TH}(\text{best})`$ over all networks, for any way of breaking ties, is at least $`169/3169=0.05332\ldots`$

So no guarantee above $`3000/3169=0.94667`$ holds for greedy. ([Theorem D](#5-theorem-d-the-loss-comes-arbitrarily-close-to-119-or-exceeds-it) gives $`1/19=0.05263`$ with one class of heavy centres.) Only a limit is proved. Networks with a loss as near to $`169/3169`$ as wanted, or larger, exist, so networks with a loss above 0.0533 exist, but none is written down here. Nothing shows that $`169/3169`$ is the largest possible loss.

**The family.** For $`k=1,2,\ldots`$: one *light* centre with workload 1; $`5k`$ *A-centres* with workload $`a=3169/1000`$; $`6k`$ *B-centres* with workload $`b=1301/625=2.0816`$. Put $`t_0=0.7422`$, $`T_1=0.8056`$,

```math
\nu=L_3(at_0)+\tfrac65L_2(bt_0)=9.20479\ldots,\qquad N=\lfloor 5k\nu\rfloor,\qquad C=1+4\cdot 5k+3\cdot 6k .
```

**Certified numbers.** Exact fractions, by two programs that share no code: `two_classes_certificate_1.py` (cells and monotonicity) and `two_classes_certificate_2.py` (root counting; full mode only).

* (N1) $`L_4(a)+\frac65L_3(b)\lt\nu`$ (gap 0.00158).
* (N2) $`L_3(aT_1)+\frac65L_3(bT_1)\gt\nu`$ (gap 0.0030), with $`aT_1\lt 3`$ and $`bT_1\lt 2`$.
* (N3) $`D_1(t_0)\gt D_2(bt_0)`$ (gap 0.00093) and $`D_1(t_0)\gt D_3(at_0)`$ (gap 0.15).
* (N4) $`D_2(bz)\gt D_3(az)`$ for all $`z\in[t_0,T_1]`$ (least value about 0.0005, at $`T_1`$).

**Step 1: the order that holds in every network.** In any network that contains A- and B-centres, with $`N\ge 10`$ say:

* (i) among the A-centres, and among the B-centres, a centre with fewer servers is strictly preferred. This is what the proof of [Theorem F](#8-theorem-f-equal-workloads) shows for two centres of equal workload in any network, if $`N`$ is larger than the smaller server number. Below, only smaller numbers up to 3 are used.
* (ii) if some A-centre has 1 or 2 servers, an upgrade $`2\to3`$ of a B-centre is not chosen;
* (iii) if some B-centre has 1 server, an upgrade $`3\to4`$ of an A-centre is not chosen.

*Proof of (ii) and (iii).* Compare the wrong upgrade with a right one at the two centres involved. The pairs of server numbers (A,B) after the upgrade are

| wrong $`W`$ | right $`R`$ |
|---|---|
| (1,3) | (2,2) |
| (2,3) | (3,2) |
| (4,1) | (3,2) |

Let $`W_s`$, $`R_s`$ be the convolutions for the two centres. By [Lemma 1](#1-comparison-lemma) it is enough that $`W_s/R_s`$ is nondecreasing for all $`s`$ and not constant on $`0..N`$; then $`R`$ has the strictly larger throughput. Both sequences are log-concave, as convolutions of log-concave sequences, so $`W_{s+1}/W_s`$ and $`R_{s+1}/R_s`$ are nonincreasing. The generating function of $`f`$ with workload $`\rho`$ and $`c`$ servers is a polynomial divided by $`1-\rho z/c`$, so the limit of $`W_{s+1}/W_s`$ is $`w=\max(a/c_A,b/c_B)`$, and $`W_{s+1}/W_s\ge w`$ for all $`s`$. As soon as $`R_{s_0+1}/R_{s_0}\le w`$, the ratio $`W/R`$ is nondecreasing from $`s_0`$ on. Up to $`s_0`$, which is at most 3, this is checked exactly by both programs, and one strict step is found at some $`s\le3`$. ∎

**Step 2: what greedy does first.** Call an upgrade $`3\to4`$ of an A-centre or $`2\to3`$ of a B-centre *big*. By (i) to (iii), just before the first big upgrade every A-centre has exactly 3 and every B-centre exactly 2 servers. Just before the first upgrade $`3\to4`$ of an A-centre, every A-centre has 3 servers and every B-centre at least 2; by (i) every B-centre then has 2 or 3 servers, or more only if all have at least 3.

**Step 3: gains in a large network.**

**Lemma 5.** Let $`Z`$ be a compact subset of $`(0,1)`$ and let $`\eta\gt0`$. Consider networks with a light centre (any number $`l\ge1`$ of servers), $`5k`$ A-centres with 3 servers, and $`6k`$ B-centres, $`m`$ of them with 3 servers and $`6k-m`$ with 2, $`0\le m\le6k`$. Suppose the solution $`z`$ of

```math
5k\,L_3(az)+m\,L_3(bz)+(6k-m)\,L_2(bz)+L_l(z)=N
```

lies in $`Z`$, and $`az\le3-\eta`$, $`bz\le2-\eta`$ on $`Z`$. Then there are numbers $`\varepsilon=\varepsilon(k,m,l)\gt0`$, between two positive multiples of $`1/k`$, such that one more server at a centre with workload $`\rho`$ and $`c`$ servers (any of the four kinds) multiplies $`\mathrm{TH}_N`$ by $`1+\varepsilon\,(D_c(\rho z)+o(1))`$ as $`k\to\infty`$, where $`o(1)`$ is uniform in $`m`$, $`l`$ and $`z\in Z`$.

*Proof.* Let $`i`$ be the centre and $`q(n)=(c/(c+1))^{(n-c)^+}`$. The upgrade multiplies $`f_i(n)`$ by $`q(n)`$. So it multiplies $`\mathrm{TH}_N=G(N-1)/G(N)`$ by $`E_{N-1}q(n_i)/E_Nq(n_i)`$, where $`E_n`$ is the mean in the closed network with $`n`$ jobs before the upgrade. The closed law is the law of independent open queues at rate $`z`$, given that their total is $`n`$. Let $`\pi`$ be the open law of $`n_i`$, $`Y`$ the total of the other centres, $`u_j=P(Y=N-j)`$ and $`d_j=u_j-u_{j+1}`$. As $`u_{j+1}=P(Y=N-1-j)`$,

```math
\frac{E_{N-1}q}{E_Nq}=\frac{1-S_q}{1-S_1},\qquad S_h=\frac{\sum_j\pi(j)h(j)\,d_j}{\sum_j\pi(j)h(j)\,u_j} . \qquad\text{(12.1)}
```

Three facts are uniform in the parameters.

* (U1) All open laws involved have tails $`O(x^n)`$ with one $`x\lt1`$: for the heavy centres because $`az/3`$ and $`bz/2`$ stay away from 1, for the light centre because its law is below that of M/M/1 with load $`z`$ in the likelihood-ratio order. So cumulants of order at most 3 are bounded.
* (U2) For each heavy centre $`P(0)`$ and $`P(1)`$ are bounded below, and its characteristic function $`\varphi`$ satisfies $`\lvert\varphi(\theta)\rvert^2\le1-2P(0)P(1)(1-\cos\theta)`$. So $`\lvert\varphi_Y(\theta)\rvert\le\exp(-c_1k\theta^2)`$ for $`\lvert\theta\rvert\le\pi`$ (here $`\pi`$ is the number), with a constant $`c_1\gt0`$.
* (U3) $`Y`$ has mean $`N-E_\pi n=N+O(1)`$ and variance $`\sigma^2k`$, with $`\sigma^2`$ between two positive constants. For $`\lvert\theta\rvert\le\theta_0`$: $`\varphi_Y(\theta)=\exp(iEY\,\theta-\sigma^2k\theta^2/2+O(k\lvert\theta\rvert^3))`$.

Inversion, $`u_j=\frac1{2\pi}\int_{-\pi}^{\pi}\varphi_Y(\theta)\,e^{-i(N-j)\theta}\,d\theta`$, gives with $`\theta=x/\sqrt k`$ and dominated convergence:

* $`u_j=(1+o(1))/(\sigma\sqrt{2\pi k})`$ for fixed $`j`$, and $`u_j=O(k^{-1/2})`$ uniformly in $`j`$;
* $`d_j-d_{j-1}=-(u_{j-1}-2u_j+u_{j+1})=\frac1{2\pi}\int2(1-\cos\theta)\,\varphi_Y\,e^{-i(N-j)\theta}\,d\theta=(1+o(1))\,\kappa`$ for fixed $`j`$, with $`\kappa=1/(\sigma^3\sqrt{2\pi}\,k^{3/2})`$, and $`O(k^{-3/2})`$ uniformly in $`j`$;
* $`d_0=\frac1{2\pi}\int(1-e^{i\theta})\,\varphi_Y\,e^{-iN\theta}\,d\theta=O(k^{-3/2})`$. For $`\lvert\theta\rvert\le\theta_0`$ the integrand is $`(-i\theta+O(\theta^2))\,e^{-\sigma^2k\theta^2/2}\,(1+O(\lvert\theta\rvert)+O(k\lvert\theta\rvert^3))`$. The leading term $`-i\theta\,e^{-\sigma^2k\theta^2/2}`$ is odd and integrates to 0, and the rest is $`O(k^{-3/2})`$. The part $`\lvert\theta\rvert\gt\theta_0`$ contributes $`O(e^{-c_2k})`$ with a constant $`c_2\gt0`$.

(The Taylor remainder is used in the form $`\lvert e^w-1\rvert\le\lvert w\rvert e^{\lvert w\rvert}`$, with $`\theta_0`$ so small that the term $`O(k\lvert\theta\rvert^3)`$ stays below $`\sigma^2k\theta^2/4`$.) So $`d_j=d_0+j\kappa(1+o(1))`$ for fixed $`j`$, $`\lvert d_j\rvert=O((1+j)k^{-3/2})`$ and $`\lvert u_j-u_0\rvert=O((1+j)^2k^{-3/2})`$. By (U1) and dominated convergence, for $`h=q`$ and $`h=1`$,

```math
S_h=\frac{d_0+\kappa E_hn+o(k^{-3/2})}{u_0}+O(k^{-2}),\qquad E_hn=\frac{E_\pi[hn]}{E_\pi[h]}
```

($`E_\pi q`$ is bounded below). $`S_h=O(1/k)`$, so (12.1) equals $`1+(\kappa/u_0)(E_1n-E_qn)+o(1/k)`$. The term $`d_0`$ has cancelled. $`\pi q/E_\pi q`$ is the open M/M/(c+1) law with the same load, so $`E_1n-E_qn=D_c(\rho z)`$. Finally $`\kappa/u_0=(1+o(1))/(\sigma^2k)`$, and $`\sigma^2k`$ differs from the variance $`V`$ of the total of all centres by $`O(1)`$. Take $`\varepsilon=1/V`$; it is the same for all four kinds. For the light centre with $`l`$ servers $`D_l(z)\le L_1(z)`$ is bounded. ∎

**Step 4: at (light 1; all A 3; all B 2) the light centre is strictly preferred, for $`k`$ large.** Here $`m=0`$, $`l=1`$. The solution $`z_k`$ of the equation tends to $`t_0`$, because $`N/(5k)\to\nu`$ and $`L_1(z)`$ is bounded near $`t_0`$. By (N3), continuity and Lemma 5 the light centre gains strictly more than a B-centre and strictly more than an A-centre.

**Step 5: while an upgrade $`3\to4`$ of an A-centre competes with a B-centre at 2, the B-centre is strictly preferred, for $`k`$ large.** State: all A at 3, $`m\lt6k`$ B-centres at 3 and the others at 2, light centre at any $`l\ge1`$. Let $`\delta\gt0`$ be so small that (N4) holds with a gap on $`[t_0-\delta,T_1+\delta]`$, with $`a(T_1+\delta)\lt3`$ and $`b(T_1+\delta)\lt2`$. At $`z=t_0-\delta`$ the left side of the equation of Lemma 5 is at most $`5k(\nu-\text{const})+O(1)\lt N`$. At $`z=T_1+\delta`$ it is at least $`5k(L_3(az)+\frac65L_3(bz))\gt N`$ by (N2), as $`L_3\lt L_2`$. Both hold for $`k`$ large. So $`z`$ lies in $`[t_0-\delta,T_1+\delta]`$, uniformly in $`m`$ and $`l`$, and Lemma 5 with (N4) gives the claim for all $`k\ge k_0`$ and all $`m`$, $`l`$ at once.

**Step 6: the end of greedy.** Let $`k`$ be large, and suppose that greedy ends with at least 4 servers at every A-centre. Look at the first upgrade $`3\to4`$ of an A-centre. By step 2 all A-centres have 3 then and all B-centres at least 2. By step 5 no B-centre has 2. So all B-centres have at least 3 servers. Next look at the state just before the first big upgrade: all A at 3, all B at 2. If the light centre had one server there, step 4 would contradict the choice of a big upgrade. So the light centre has at least 2. Altogether greedy uses at least $`2+4\cdot5k+3\cdot6k=C+1`$ servers, a contradiction. So some A-centre has at most 3 servers, and $`\mathrm{TH}(\text{greedy})\le3/a`$, as $`a\,\mathrm{TH}=E\min(n_i,c_i)`$. (If greedy never makes a big upgrade, the A-centres have at most 3 servers too.)

**Step 7: (light 1; A 4; B 3) has $`\mathrm{TH}\to1`$.** It uses $`C`$ servers, and $`\mathrm{TH}\le1`$ because of the light centre. Suppose $`\mathrm{TH}_N\le\tau\lt1`$ for infinitely many $`k`$. As $`\mathrm{TH}_n=G(n-1)/G(n)`$ is nondecreasing in $`n`$, the weights $`G(n)\tau^n`$ are nondecreasing for $`n\le N`$. They are the weights of the total $`Q`$ of independent open queues at rate $`\tau`$. Its mean is $`5k(L_4(a\tau)+\frac65L_3(b\tau))+O(1)\le5k(\nu-3h)`$ with some $`h\gt0`$ for $`k`$ large, by (N1) and because $`L_4`$ and $`L_3`$ increase. By Chebyshev $`P(Q\le5k(\nu-2h))\to1`$. But the block of integers in $`(5k(\nu-2h),N]`$ has at least about $`2h/\nu`$ times as many elements as $`[0,5k(\nu-2h)]`$, with weights at least as large. So its probability stays above a positive multiple of $`P(Q\le5k(\nu-2h))`$, a contradiction.

So the loss is at least $`1-(3/a)/(1-o(1))\to1-3000/3169=169/3169`$. Every choice that matters was strict, so ties do not matter. ∎

## 13. Theorem K: in the averaged model single moves are enough

This section contains no claim of novelty. At a fixed rate the exchange argument below is in the proof of Theorem 3 of Boxma, Rinnooy Kan and van Vliet (1990); the convexity (C2) is due to Dyer and Proll (1977). Both proofs are written out so that the page is complete, and because section 14 uses (C1) to (C3).

*Averaged model* as in [section 6](#6-theorem-e-at-least-half-in-the-averaged-model-only): $`N\gt0`$ is any real number, and $`T(c)`$ is the root $`T\lt\min_ic_i/\rho_i`$ of $`\sum_iL_{c_i}(\rho_iT)=N`$. (In [section 11](#11-theorem-i-closed-against-open-and-a-changed-rule) this rate is called $`\lambda_N(c)`$.) Write $`\Phi_c(t)=\sum_iL_{c_i}(\rho_it)`$, infinite if some $`\rho_it\ge c_i`$. So for $`t\gt0`$: $`T(c)\ge t`$ exactly when $`\Phi_c(t)\le N`$.

**Facts about one queue.** For $`0\lt y\lt c`$ let $`B_c`$ be the Erlang loss probability with $`c`$ servers and load $`y`$, $`A_c=y(1-B_c)`$ the mean number of busy servers in the loss system, $`P_c`$ the probability of waiting in M/M/c, and $`Q_c=L_c-y=P_c\,y/(c-y)`$. Then $`P_c=cB_c/(c-A_c)`$ and, from $`B_{c+1}=yB_c/(c+1+yB_c)`$, $`P_{c+1}=yB_c/(c+1-A_c)`$. Dividing,

```math
D_c(y)=P_{c+1}(y)\,X_c(y),\qquad X_c=1+\frac{y}{(c-y)(c+1-y)}+\frac{c}{(c-y)(c-A_c)} . \qquad\text{(13.1)}
```

(C1) *$`D_c(y)`$ increases with $`y`$.* $`P_{c+1}`$ does, and $`A_c`$ does, as $`y\,dA_c/dy`$ is the variance of the number of busy servers.

(C2) *$`D_{c+1}(y)\lt D_c(y)`$ for $`y\lt c`$*, so $`L_c(y)`$ is strictly convex in the integer $`c\gt y`$ (known; Dyer and Proll 1977). First, $`P_{c+1}/P_c=(y/c)(c-A_c)/(c+1-A_c)\lt1`$, so $`P_c`$ decreases in $`c`$. In $`X_c`$ the first fraction decreases in $`c`$. In the second, $`c/(c-y)`$ decreases, and the mean idle number $`I_c=c-A_c`$ does not decrease: $`I_{c+1}=(c+1)(I_c+1)/(I_c+1+y)`$, and $`I_{c+1}\ge I_c`$ is equivalent to $`c+1\ge I_c\,yB_c`$. This holds, as the variance of the number of busy servers is $`A_c-yB_cI_c\ge0`$ and $`A_c\lt c`$.

(C3) *The elasticity $`y\,D_c'(y)/D_c(y)`$ is at least 2.* For $`c=1`$, $`D_1(y)=y^2(4-y)/((1-y)(4-y^2))`$ has elasticity

```math
2+\frac{y}{1-y}-\frac{y}{4-y}+\frac{2y^2}{4-y^2}\ge2 ,
```

and this elasticity increases with $`y`$, since the derivative of the two middle terms is $`1/(1-y)^2-4/(4-y)^2\gt0`$. Let $`c\ge2`$. From $`1/P_n=(1-y/n)/B_n+y/n`$ and $`-y(1/B_n)'=(n-y+yB_n)/B_n`$ one gets

```math
-y\Bigl(\frac1{P_n}\Bigr)'-\frac{n-y}{P_n}=\frac yn\Bigl(\frac1{B_n}-1\Bigr)\ge0 ,
```

so $`P_n`$ has elasticity at least $`n-y`$. With $`n=c+1`$ this is at least 2 for $`y\le c-1`$, and $`X_c`$ increases. Now let $`d=c-y\in(0,1)`$. $`X_c-1`$ has a factor $`1/(c-y)`$, so its elasticity is at least $`y/d`$, and $`(X_c-1)/X_c\ge y/(y+d(1+d))\ge y/(y+2d)`$. So the elasticity of $`D_c`$ is at least

```math
1+d+\frac{y^2}{d(y+2d)}\ge1+d+\frac{(2-d)^2}{d(2+d)} ,
```

as $`y\ge2-d`$. This is at least 2, since $`(2-d)^2\ge1\gt(1-d)\,d\,(2+d)`$.

**Theorem K.** In the averaged model let $`c`$ be an allocation such that no single move raises $`T`$. Then $`T(c)`$ is the largest value over all allocations with the same number of servers. So greedy followed by improving single moves until none is left ends at a best allocation.

*Proof.* Let $`t=T(c)`$, so $`\Phi_c(t)=N`$. A move from $`j`$ to $`i`$ gives a higher rate exactly when $`\Phi`$ falls below $`N`$ at $`t`$. So for all $`i\ne j`$ with $`c_j\ge2`$: $`D_{c_i}(\rho_it)\le D_{c_j-1}(\rho_jt)`$, where the right side counts as infinite if $`\rho_jt\ge c_j-1`$. Let $`o`$ have as many servers as $`c`$. If $`\Phi_o(t)`$ is infinite, $`T(o)\lt t`$. Otherwise, by (C2),

```math
\Phi_o(t)-\Phi_c(t)\ \ge\ -\sum_{i:\,o_i\gt c_i}(o_i-c_i)\,D_{c_i}(\rho_it)+\sum_{j:\,o_j\lt c_j}(c_j-o_j)\,D_{c_j-1}(\rho_jt) .
```

Counted with multiplicity both sums have the same number of terms, and every term of the second is at least every term of the first. So $`\Phi_o(t)\ge N`$ and $`T(o)\le t`$. As there are finitely many allocations, improving moves end. ∎

*So the averaged model can be solved exactly.* Theorem K is one way. The other is in [section 11](#11-theorem-i-closed-against-open-and-a-changed-rule): greedy at a fixed rate, and a search over the rate. Greedy on $`T`$ itself, without moves, can fail (Proposition 14.1).

**Corollary K.1 (closed networks).** In a closed network with $`N`$ jobs let an allocation be such that no single move raises the averaged rate $`\lambda_N`$. Its throughput is at least $`(1-1/\sqrt N)`$ times the best.

*Proof.* $`\lambda_N`$ is then largest by Theorem K, and [Corollary I.1](#11-theorem-i-closed-against-open-and-a-changed-rule) applies; its proof uses only that $`\lambda_N`$ is largest. ∎

This concerns single moves that improve $`\lambda_N`$, not $`\mathrm{TH}_N`$. As in section 11, we could not read Whitt (1984) and make no claim that the comparison behind it is new.

## 14. Theorem L: greedy reaches at least 0.7 in the averaged model

**Theorem L.** In the averaged model $`T(\text{greedy})\ge0.7\,T(\text{best})`$, for all $`M`$, $`C`$, real $`N\gt0`$, all workloads and any way of breaking ties.

The proof has finite parts, (A) to (D), that are done by a computer in exact fractions: `averaged_model_certificate.py`. For the closed network the constant proved here stays $`1/2`$ ([Theorem H](#10-theorem-h-at-least-half-in-the-closed-network)).

*Setting.* Let $`g`$ be greedy's allocation and $`T_o`$ the best rate, scaled to $`T_o=1`$. Suppose $`T(g)\lt0.7`$. A greedy step is *overserving* for a best allocation $`o`$ if it gives a server to a centre $`j`$ that has at least $`o_j`$ already. The number of such steps is $`\sum_i(g_i-o_i)^+\gt0`$. Among the best allocations choose $`o`$ with the fewest overserving steps, and among these one whose last overserving step comes latest. Let this last overserving step take centre $`j`$ from $`b\ge o_j`$ to $`b+1`$ servers, let $`c`$ be the allocation before it (so $`c_j=b`$), and $`t`$ the rate after it. Put $`x=\rho_j`$. Then:

* $`t\le T(g)\lt0.7`$. The step gives centre $`j`$ its last server, and $`g_j\gt o_j`$. For such a step the proof of [Theorem E](#6-theorem-e-at-least-half-in-the-averaged-model-only) shows that $`T_o`$ is less than twice the rate just after it. So $`t\gt1/2`$. Also $`x\lt o_j\le b`$.
* $`N=\sum_{i\ne j}L_{c_i}(\rho_it)+L_{b+1}(xt)=\sum_iL_{o_i}(\rho_i)`$. As $`b+1\gt o_j`$ and $`t\lt1`$, the term of centre $`j`$ is smaller on the left than on the right. So some $`i\ne j`$ has

```math
L_{c_i}(\rho_it)\gt L_{o_i}(\rho_i),\qquad\text{which forces }\ o_i\gt c_i . \qquad\text{(14.1)}
```

Fix this $`i`$. From here on $`c`$, $`o`$, $`r`$ stand for the numbers $`c_i`$, $`o_i`$, $`\rho_i`$, and $`y=rt`$. So $`y\lt c`$, $`r\lt o`$, $`y\lt0.7r`$ and $`r\lt2y`$. Two more conditions hold.

```math
D_c(y)\le D_b(xt) . \qquad\text{(14.2)}
```

(Otherwise the server given to $`i`$ would make the mean total at $`t`$ smaller than $`N`$, that is, a rate above $`t`$.)

```math
r\ge o-1\quad\text{or}\quad D_{o-1}(r)\ge D_{o_j}(x)\ge D_b(x) . \qquad\text{(14.3)}
```

(Otherwise moving a server from $`i`$ to $`j`$ in $`o`$ would raise $`T_o`$. The second inequality is (C2).)

*Bounds on the right sides.* Put $`R_b(v)=D_b(bv)/D_1(v)`$.

* (14.4) For $`2\le b\le40`$, $`R_b`$ increases on $`(0,1)`$. This is part (C) of the program: after the substitution $`v=w/(1+w)`$ the numerator of the derivative has only nonnegative coefficients. As $`(1-v)D_b(bv)\to1`$ for $`v\to1`$ and every $`b`$, $`R_b\lt1`$.
* (14.5) For $`b\ge41`$, $`D_b(0.7b)\le Q_b(0.7b)\le Q_{41}(28.7)\lt0.0473\lt D_1(1/4)=0.0793\ldots`$ Here $`Q_b(bv)=P_b(bv)\,v/(1-v)`$, and $`P_b(bv)`$ decreases in $`b`$, because $`1/B_b(bv)=\sum_k\prod_{h\lt k}(b-h)/(bv)`$ increases in $`b`$ and $`P=B/(1-v(1-B))`$ increases in $`B`$.

So $`D_b(bv)\lt D_1(v)`$ for all $`b\ge2`$ and $`v\in[1/2,0.7]`$. As $`x\lt b`$, for every $`b\ge1`$

```math
D_c(y)\le D_b(xt)\lt D_1(t)\le D_1(0.7)=\tfrac{539}{351}=1.5356\ldots \qquad\text{(14.6)}
```

*Case $`c\ge15`$.* By (14.1) $`L_c(y)\gt r\gt y/0.7`$, so $`Q_c(y)\gt\frac37y`$, and with $`P_c\lt1`$, $`c-y\lt7/3`$. As $`P_{c+1}\lt P_c`$, $`Q_{c+1}\le Q_c\,(c-y)/(c+1-y)\lt0.7\,Q_c`$. So $`D_c(y)\gt0.3\cdot\frac37\,y\gt\frac9{70}(15-\frac73)=1.628\ldots`$, against (14.6).

*Case $`2\le c\le14`$, $`o=c+1`$.* By (14.1) $`L_c(y)\gt L_{c+1}(y/0.7)`$. Part (A) of the program shows by exact computation that then $`D_c(y)\gt D_1(0.7)`$, against (14.6). (For $`c\ge3`$ the premise itself is impossible.)

*Case $`2\le c\le14`$, $`o\ge c+2`$.* By (C3) $`D_b(xt)\le t^2D_b(x)`$. So (14.2) and (14.3) give: $`r\ge o-1`$, or $`D_{o-1}(r)/r^2\ge D_c(y)/y^2`$. Together with (14.1), (14.6) and $`y/0.7\lt r\lt2y`$ this is impossible, by exact computation on finitely many cells (part (A)). $`D_c`$, $`L_c`$ and $`D_c(y)/y^2`$ are increasing, so each cell needs values at its corners only. For large $`o`$ the inequality $`D_{o-1}(2y_1)/(2y_1)^2\lt D_c(y_0)/y_0^2`$ settles all further $`o`$ at once, where $`y_0`$ and $`y_1`$ are the ends of the range of $`y`$ left by (14.1) and (14.6).

*Case $`c=1`$.* $`D_1(y)\lt D_1(t)`$ gives $`y\lt t`$, so $`r\lt1\le o-1`$.

* $`o\ge3`$: $`D_{o-1}(r)\ge D_b(x)\ge D_b(xt)\ge D_1(rt)\ge D_1(r/2)\gt D_2(r)\ge D_{o-1}(r)`$, a contradiction. ($`D_1(r/2)\gt D_2(r)`$ on $`(0,1]`$ is part (B).)
* $`o=2`$, $`b=1`$: (14.2) says $`D_1(rt)\le D_1(xt)`$, so $`r\le x`$, and (14.3) says $`D_1(r)\ge D_1(x)`$, so $`r\ge x`$. So $`\rho_i=\rho_j`$, $`o_i=2`$, $`o_j=1`$. Exchange the two centres in $`o`$; the result $`o'`$ is again best. If $`g_i=1`$, $`o'`$ has one overserving step less. If $`g_i\ge2`$, the number is the same, but the step $`1\to2`$ at centre $`i`$, which comes after the present one as $`c_i=1`$, is overserving for $`o'`$. Both contradict the choice of $`o`$.
* $`o=2`$, $`2\le b\le40`$: put $`u=x/b\lt1`$. If $`u\le r`$: $`D_b(xt)=R_b(ut)D_1(ut)\lt D_1(ut)\le D_1(rt)`$, against (14.2). If $`u\gt r`$: as $`R_b`$ increases, and as $`D_1(vt)/D_1(v)`$ decreases in $`v`$ by (C3), $`D_b(xt)/D_b(x)\lt D_1(ut)/D_1(u)\lt D_1(rt)/D_1(r)`$. With $`D_b(x)\le D_1(r)`$ from (14.3), $`D_b(xt)\lt D_1(rt)`$, against (14.2).
* $`o=2`$, $`b\ge41`$: if $`r\ge1/2`$, $`D_1(rt)\ge D_1(1/4)\gt D_b(0.7b)\gt D_b(xt)`$, against (14.2). Let $`r\lt1/2`$. $`D_1(v)/v^2`$ increases from 1, so $`D_1(rt)/D_1(r)\ge t^2/\kappa`$ with $`\kappa=4D_1(1/2)=28/15`$. The elasticity of $`D_b`$ at $`xs`$ is at least that of $`P_{b+1}`$, which is at least $`b-xs`$, so

```math
\frac{D_b(xt)}{D_b(x)}\le\exp\Bigl(-\int_t^1(b-xs)\,\frac{ds}s\Bigr)\le\exp\bigl(-b(\ln\tfrac1t-1+t)\bigr) .
```

And $`b(\ln\frac1t-1+t)\gt\ln\kappa+2\ln\frac1t`$ for $`1/2\le t\le0.7`$: the difference decreases in $`t`$ there, and at $`t=0.7`$ it is checked with rational bounds for $`b=41`$, hence for all larger $`b`$ (part (D)). So $`D_b(xt)\lt D_b(x)D_1(rt)/D_1(r)\le D_1(rt)`$, against (14.2).

So $`T(g)\ge0.7`$. ∎

*Remarks.* (a) The conditions (14.1) to (14.3) for two centres alone cannot give more than about 0.704, reached near $`b=1`$, $`x\to1`$, $`c=2`$, $`o=3`$ (numerical, not proved). (b) What is added to the proof of Theorem E is (14.3), the optimality of $`o`$. (c) A second program, `check_averaged_model_0_7.py` (full mode only), treats the cases $`2\le c\le14`$ again from the definitions, but $`o\ge c+2`$ only up to $`o=2c+11`$; larger $`o`$ are covered by the first program alone.

**Proposition 14.1 (upper bound).** The constant in Theorem L cannot be raised above $`3000/3169=0.9467`$.

*Proof.* Take the family of section 12 with greedy run on the averaged rate. Let two upgrades $`W`$ and $`R`$ be possible, let $`z`$ be the rate after $`W`$, and let $`D_W`$, $`D_R`$ be the drops of the mean total at rate $`z`$. After $`W`$ the mean total at $`z`$ is $`N`$, after $`R`$ it is $`N+D_W-D_R`$. (After $`W`$ the centre of $`R`$ still has its old number of servers and is stable at $`z`$. The formula needs $`D_W`$ to be finite at $`z`$; where it is used below, $`az\lt3`$ or $`bz\lt2`$ holds. If the centre of $`W`$ is not stable at $`z`$ with its old number of servers, then $`R`$ leaves the rate below $`z`$ anyway and is worse. In steps 4 and 5 this does not occur, and in (ii) and (iii) the centre of $`R`$ is stable at $`z`$, which bounds $`z`$ as shown.) So $`R`$ gives the larger rate if $`D_R\gt D_W`$ at $`z`$. The steps of section 12 become:

* (i) Equal workloads: $`D_c(y)`$ decreases in $`c`$ by (C2).
* (ii) $`W`$ is $`2\to3`$ at a B-centre while an A-centre has $`c=1`$ or 2 servers: $`az\lt2`$, so $`bz\lt2`$, and $`D_c(az)\ge D_2(az)\gt D_2(bz)`$, as $`a\gt b`$ and $`D_2`$ increases.
* (iii) $`W`$ is $`3\to4`$ at an A-centre while a B-centre has one server: $`y=bz\lt1`$ and $`u=az=(a/b)y\lt3`$. Here $`D_3(u)\lt Q_3(u)=u^4/((3-u)(6+4u+u^2))`$. $`Q_3(u)/u^2`$ increases on $`(0,3)`$, since $`2p-up'=36+6u+u^3\gt0`$ for $`p=(3-u)(6+4u+u^2)`$. So $`D_3(u)\lt y^2Q_3(a/b)\lt0.26\,y^2`$, while $`D_1(y)\ge y^2`$, as $`D_1(y)/y^2`$ increases from 1.
* Step 4: one upgrade changes the mean total by $`O(1)`$ and $`N`$ is of order $`k`$, so $`z\to t_0`$, and (N3) applies.
* Step 5: for the same reason $`z`$ lies in $`[t_0-\delta,T_1+\delta]`$ for $`k`$ large, and (N4) applies.
* Step 6 is unchanged: some A-centre keeps at most 3 servers, so $`T(\text{greedy})\lt3/a`$.
* Step 7: at a fixed rate $`\tau\lt1`$ the mean total for (light 1; A 4; B 3) is at most $`5k(L_4(a)+\frac65L_3(b))+O(1)\lt N`$ for $`k`$ large, by (N1), so $`T\gt\tau`$. ∎

(`check_averaged_upper_bound.py` tests (iii) at sample points in exact fractions and runs greedy itself in floating point.)

**Corollary L.1 (closed networks, another greedy rule).** *Found by the referee and read by one other AI session only.* Let $`g`$ be the allocation that greedy reaches when it maximises the averaged rate $`\lambda_N`$ at each step, with any choice at ties. In the closed network with $`N`$ jobs

```math
\mathrm{TH}_N(g)\ \ge\ 0.7\,\Bigl(1-\frac1{\sqrt N}\Bigr)\,\mathrm{TH}_N(\text{best}) .
```

The factor is above $`1/2`$ exactly from $`N=13`$ on (0.4979 at $`N=12`$, 0.5059 at $`N=13`$).

*Proof.* Let $`o`$ be best for $`\mathrm{TH}_N`$. By [Theorem I](#11-theorem-i-closed-against-open-and-a-changed-rule), Theorem L and (11.1), $`\mathrm{TH}_N(g)\ge\lambda_N(g)\ge0.7\max\lambda_N\ge0.7\,\lambda_N(o)\ge0.7\,(y^*_N/N)\,\mathrm{TH}_N(o)`$, and $`y^*_N/N\gt1-1/\sqrt N`$. The factor exceeds $`1/2`$ iff $`1/\sqrt N\lt2/7`$, that is $`4N\gt49`$. ∎

This says nothing about greedy on $`\mathrm{TH}_N`$ itself, for which $`1/2`$ is still the best constant proved here. It is also weaker than Corollary K.1 and Corollary I.1, which need single moves or a search over the rate.

## 15. Theorem P: closed networks with at most four jobs

A *local optimum* is an allocation such that no single move raises $`\mathrm{TH}_N`$. From here on all networks are closed.

**Lemma 6.** Let $`\rho_i\le\rho_j`$, let centre $`i`$ have $`k\ge2`$ servers and centre $`j`$ one. Moving one server from $`i`$ to $`j`$ does not lower $`\mathrm{TH}_N`$, in any network. If $`N\ge2`$ and there is at least one more centre, it raises $`\mathrm{TH}_N`$ strictly, unless $`\rho_i=\rho_j`$ and $`k=2`$.

*Proof.* (a) *For the two centres alone with $`s`$ jobs, $`\mathrm{TH}_s(i{:}1,\,j{:}k)\ge\mathrm{TH}_s(i{:}k,\,j{:}1)`$.* Scale $`\rho_i=1`$, $`\rho_j=l\ge1`$. Let $`\beta(n)=\prod_{h\le n}\min(h,k)`$, and let $`A_s=\sum_{m\le s}l^m/\beta(m)`$ and $`B_s=\sum_{m\le s}l^{s-m}/\beta(m)`$ be the convolutions with the $`k`$ servers at $`j`$ and at $`i`$. Then $`A_{s+1}=A_s+l^{s+1}/\beta(s+1)`$ and $`B_{s+1}=l\,B_s+1/\beta(s+1)`$. The claim for $`s+1`$ jobs, $`A_{s+1}/A_s\le B_{s+1}/B_s`$, reads

```math
l^{s+1}B_s-A_s\le\beta(s+1)\,(l-1)\,A_sB_s .
```

The left side is $`(l-1)\sum_{m\le s}\frac1{\beta(m)}\sum_{h=m}^{2s-m}l^h`$. In both sides, divided by $`l-1`$ (for $`l=1`$ both are 0), compare the coefficients of $`l^e`$, $`0\le e\le2s`$, with $`d=\lvert e-s\rvert`$: on the left $`\sum_{n=0}^{s-d}1/\beta(n)`$, on the right $`\sum_{n=0}^{s-d}\beta(s+1)/(\beta(n)\beta(n+d))`$. As $`n+d\le s`$ and $`\beta`$ is nondecreasing, the right one is at least as large, term by term.

(b) For the two centres alone $`\mathrm{TH}_s`$ is concave in the split of a fixed number of servers ([section 7](#7-two-centres-throughput-is-concave-in-each-server-number-and-supermodular), Corollary (a)). Let $`h(x)`$ be $`\mathrm{TH}_s`$ with $`x`$ servers at $`j`$ and $`k+1-x`$ at $`i`$. If $`h(1)\gt h(2)`$, then $`h`$ falls from 1 on, so $`h(1)\gt h(k)`$, against (a). So $`h(1)\le h(2)`$ for every $`s`$.

(c) So $`W_s/R_s`$ is nondecreasing in $`s`$, where $`W`$ and $`R`$ are the convolutions of the pair before and after the move. By [Lemma 1](#1-comparison-lemma) the move does not lower $`\mathrm{TH}_N`$ in the network. (Lemma 1 states the strict form, for a ratio that is not constant on $`0..N`$. If the ratio is constant there, $`G`$ changes by one and the same factor for $`N-1`$ and $`N`$ jobs, and $`\mathrm{TH}_N`$ does not change.) $`W_1/R_1=1`$, and $`W_2-R_2`$ is $`\rho_j^2/2`$ for $`k\ge3`$ and $`(\rho_j^2-\rho_i^2)/2`$ for $`k=2`$. If this is positive, $`W/R`$ is not constant and the gain is strict. ∎

*Consequence.* Let $`N\ge2`$ and $`M\ge3`$. If $`c`$ is a local optimum, $`c_i=1`$ and $`c_j\ge2`$, then $`\rho_i\le\rho_j`$. So in a local optimum the centres with more than one server are the heaviest ones. The lemma compares a centre with one server and a centre with several; it says nothing about two centres that both have at least two. Shanthikumar and Yao (1988, abstract) state that an *optimal* allocation gives more servers to centres with a higher workload.

**Theorem P.** For $`N\le4`$, every $`M`$, every $`C`$ and all workloads, a local optimum has the largest throughput. So greedy followed by improving single moves is then optimal.

(Greedy alone can fail at $`N=3`$ already, by [Theorem A](#2-theorem-a-exactly-when-greedy-can-fail). $`N=1`$ and $`N=2`$ are easy. For $`M\le2`$ the statement holds for all $`N`$, by Corollary (a) of section 7.)

*Proof.* Let $`M\ge3`$. $`N=1`$ is trivial. Let $`c`$ be a local optimum, $`t=\mathrm{TH}_N(c)`$, and for an allocation $`u`$ put $`F(u)=t\,G(N)-G(N-1)`$, with $`G`$ formed for $`u`$. Then $`F(u)\lt0`$ iff $`\mathrm{TH}_N(u)\gt t`$, and $`F(c)=0`$. Suppose there is an allocation with $`F\lt0`$ and as many servers as $`c`$, and let $`o`$ be one that is as near to $`c`$ as possible, in the sum of $`\lvert o_i-c_i\rvert`$.

*Step 1.* Either no centre has $`c_i=1\lt o_i`$, or no centre has $`o_j=1\lt c_j`$. Otherwise take such $`i`$ and $`j`$. By the consequence of Lemma 6, $`\rho_i\le\rho_j`$. By Lemma 6, applied to $`o`$, moving a server from $`i`$ to $`j`$ in $`o`$ does not lower TH, and the result is nearer to $`c`$, a contradiction.

*Step 2, for $`N=4`$.* Fix a centre $`i`$ and write $`r=\rho_i`$. $`f_i(2)=r^2`$ for one server and $`r^2/2`$ for at least 2. $`f_i(3)`$ is $`r^3`$ times $`1,\frac14,\frac16`$ for 1, 2, at least 3 servers. $`f_i(4)`$ is $`r^4`$ times $`1,\frac18,\frac1{18},\frac1{24}`$ for 1, 2, 3, at least 4 servers. Let $`S=\sum\rho_i`$, $`s=S-r`$, $`e_2`$ the sum of $`\rho_k\rho_l`$ over the pairs $`k\lt l`$ without $`i`$, $`x_k=f_k(2)`$, $`X=\sum_{k\ne i}x_k`$ and $`g_2=e_2+X`$. With at most four jobs the only products of two factors that depend on servers are the $`x_ix_k`$. Giving centre $`i`$ its second, third and fourth server lowers $`F`$ by

```math
d_1=\frac{r^2}2(tg_2-s)+\frac34r^3(ts-1)+\frac78tr^4,\qquad d_2=\frac{r^3}{12}(ts-1)+\frac5{72}tr^4,\qquad d_3=\frac{tr^4}{72},
```

and later ones by 0. Only $`d_1`$ depends on the other allocations, through $`X`$. It increases with $`X`$, so it falls when other centres get a second server.

(i) *If $`c_i\ge2`$, then $`d_2\ge d_3`$.* This reads $`t(S-r/3)\ge1`$. $`t`$ is at least the throughput $`H_3/H_4`$ with 2 servers at $`i`$ and one at each other centre, so it is enough that $`(s+2r/3)H_3\ge H_4`$. With $`h_n`$ the convolution of the other centres (one server each), $`H_3=r^3/4+r^2h_1/2+rh_2+h_3`$, $`H_4=r^4/8+r^3h_1/4+r^2h_2/2+rh_3+h_4`$ and $`s=h_1`$. The difference is

```math
\frac{r^4}{24}+\frac{r^3s}3+r^2\Bigl(\frac{s^2}2+\frac{h_2}6\Bigr)+r\Bigl(sh_2-\frac{h_3}3\Bigr)+(sh_3-h_4)\ge0 ,
```

as $`sh_n\ge h_{n+1}`$.

(ii) *At $`X=X(c)`$: $`d_1\ge d_2`$ and $`d_1\ge d_3`$ for every $`i`$.* $`t`$ is at least the throughput with one server at $`i`$ and $`c_k`$ at the others. Let $`g_n`$ be the convolution of the others under $`c`$ ($`g_0=1`$, $`g_1=s`$, and $`g_2`$ is the number above). Then $`t\ge G_3/G_4`$ with $`G_3=r^3+r^2g_1+rg_2+g_3`$ and $`G_4=rG_3+g_4`$. After division by $`r^2`$ the first claim is $`t(g_2/2+2rs/3+29r^2/36)\ge s/2+2r/3`$, and it follows from

```math
G_3\Bigl(\frac{g_2}2+\frac{rs}6+\frac{5r^2}{36}\Bigr)\ge\Bigl(\frac s2+\frac{2r}3\Bigr)g_4 .
```

Without $`r`$: $`g_2g_3\ge g_1g_4`$ (log-concavity). At $`r^1`$: $`g_1g_3/6+g_2^2/2\ge2g_4/3`$, as $`g_1g_3\ge g_4`$ and $`g_2^2\ge g_1g_3\ge g_4`$ ($`g_n/g_{n-1}`$ is nonincreasing). The other terms on the left are at least 0. In the same way $`d_1\ge d_3`$ follows from

```math
G_3\Bigl(\frac{g_2}2+\frac{rs}4+\frac{r^2}9\Bigr)\ge\Bigl(\frac s2+\frac{3r}4\Bigr)g_4 ,
```

with $`g_1g_3/4+g_2^2/2\ge3g_4/4`$ at $`r^1`$.

*Step 3.* Pass from $`c`$ to $`o`$, one server up and one down at a time, as many up as down. For $`o_i\gt c_i`$ let $`u_i`$ be the drop of $`F`$ when $`i`$ gets its first further server in $`c`$. For $`o_j\lt c_j`$ let $`v_j`$ be the rise of $`F`$ when $`j`$ loses its first server in $`c`$.

* *If no centre has $`o_j=1\lt c_j`$,* the losses of servers do not touch any $`x`$, and they rise as they go on, by (i), so each costs at least $`v_j`$. The gains at $`i`$ are at most $`u_i`$ each: by (i) if $`c_i\ge2`$; if $`c_i=1`$ by (ii), and because the first drop at $`i`$ can only have become smaller when other centres got second servers.
* *If no centre has $`c_i=1\lt o_i`$,* no gain touches any $`x`$, and by (i) each is at most $`u_i`$. The losses at $`j`$ cost at least $`v_j`$ each: by (i) and (ii), and because $`X`$ only grows when other centres fall to one server, which raises $`d_1`$.

For all $`i`$, $`j`$ as above the single moves give $`v_j-u_i\ge0`$. This is exact, as in both cases one of the two changes leaves all $`x`$ fixed. So $`F(o)\ge F(c)=0`$, a contradiction.

*$`N=3`$.* The same with $`d_1=\frac{r^2}2(tS+\frac{tr}2-1)`$, $`d_2=\frac{tr^3}{12}`$, then 0, and no product terms. $`d_1\ge d_2`$ as $`tS\ge1`$ ($`t\ge h_2/h_3\ge1/h_1`$ with one server everywhere, $`h_n`$ now the convolution of all centres). *$`N=2`$:* $`d_1=\frac{tr^2}2`$, then 0. ∎

(Checks: `check_four_jobs_algebra.py`, every formula and inequality for $`N=4`$ symbolically, full mode only; `check_four_jobs.py`, 2000 random networks with their 2099 local optima, exact fractions. The second is a test on random networks.)

## 16. Theorem Q: from five jobs on, single moves can stop too early

**Theorem Q.** (a) For every $`M\ge4`$ and every $`N`$ from 5 to 200 there is a network with $`M`$ centres in which greedy itself ends at an allocation that every single move makes strictly worse and that is not best. (b) There is an $`N_1`$ such that for every $`M\ge4`$ and all $`N\ge N_1`$ there is a network with $`M`$ centres and a local optimum that is not best.

The referee read (a) for $`M=4`$ and $`N\le40`$, and (b) for $`M=4`$. The steps to $`M\gt4`$ and to $`N`$ from 41 to 200 were *found by the referee and read by one other AI session only*. In (b) it is not said whether greedy ends at that allocation, and $`N_1`$ was not computed. So for $`M\ge4`$ Theorem P is sharp, apart from the numbers of jobs between 200 and $`N_1`$. For $`M=3`$ and $`N\ge5`$ the question is open.

The losses in these examples are tiny and need workloads that are nearly tied. They have no practical weight.

*Proof of (a) for $`M=4`$.* This is an exact computation. [checks/table_local_optima_N5_40.txt](checks/table_local_optima_N5_40.txt) and [checks/table_local_optima_N41_200.txt](checks/table_local_optima_N41_200.txt) list for each $`N`$ rational workloads $`(p,1,1,q)`$, the allocation of 10 servers at which greedy ends, and a strictly better one. The programs check every step of greedy and every single move. The only ties of greedy are between the two centres of workload 1 when they have equally many servers, and both choices lead to the same end. For $`N\le40`$ there are two separate programs: `local_optimum_certificate_1.py` (convolutions) and `local_optimum_certificate_2.py` (sums over states, throughput as a mean number of busy servers). For $`N`$ from 41 to 200 there is one program here, `local_optimum_certificate_41_200.py`; in the full mode it goes through the whole table, in the default mode it takes $`N=200`$ only. The first of these programs was also run on the second table, and so was a separate program of the referee, which is not published here. Both agree.

*The example with five jobs.* Workloads $`\frac{37}{100}`$, 1, 1, $`\frac{228}{125}=1.824`$, ten servers. Greedy ends at $`(2,2,2,4)`$, and $`(1,3,3,3)`$ is better.

| Allocation | Throughput | Compared with (2,2,2,4) |
|---|---|---|
| **(2,2,2,4)**, where greedy ends | 2268028972059000/2063906701614979 = 1.098901 | |
| **(1,3,3,3)** | 11603948273569500/10559155596705131 = 1.098947 | better by 0.0000416 of it |
| (1,2,3,4), (1,3,2,4) | 1.098675 | worse |
| (2,3,2,3), (2,2,3,3) | 1.098670 | worse |
| (1,2,2,5) | 1.069924 | worse |
| (3,2,2,3) | 1.067513 | worse |
| (2,1,3,4), (2,3,1,4) | 0.869153 | worse |
| (2,1,2,5), (2,2,1,5) | 0.857480 | worse |
| (3,1,2,4), (3,2,1,4) | 0.856566 | worse |

The last twelve allocations are all the single moves from $`(2,2,2,4)`$. The best of them loses a fraction $`2.06\cdot10^{-4}`$.

*Proof of (b) for $`M=4`$.* Take base servers $`c=(1,2,2,3)`$ for centres $`p,m,m',q`$, and two more servers. The workloads are $`\rho_i=c_i(1+a_i'/N^2)`$, $`a_i'=a_i+2w_i/N`$, with constants $`a_i`$, $`w_i`$ to be chosen. A *state* is the pair of centres that get no further server. These two have ratio $`\rho_i/c_i`$ near 1, the other two $`c/(c+1)`$. For a state $`\{i,j\}`$ the generating function is

```math
\sum_nG(n)z^n=\frac{R(z)}{(1-x_iz)(1-x_jz)},\qquad x_i=\rho_i/c_i ,
```

with $`R`$ analytic for $`z`$ of modulus below $`4/3`$. Let $`\hat r=R'(1)/R(1)`$, $`e_i=a_i'/N^2`$, $`s=a_i'+a_j'`$, $`\eta=a_i'^2+a_i'a_j'+a_j'^2`$. The coefficient of $`z^n`$ in $`1/((1-x_iz)(1-x_jz))`$ is $`\sum_hh_h(e_i,e_j)\binom{n+1}{h+1}`$, with $`h_h`$ the complete homogeneous polynomial. Expand $`R`$ at 1. (Its second-order term gives second differences, of size $`O(N^{-2})`$; the poles beyond 1 give exponentially small terms.) This gives

```math
\frac{G(N)}{R(1)}=N+1-\hat r+\frac s2+\frac1N\Bigl(\frac s2+\frac\eta6-\hat rs\Bigr)+O(N^{-2}),
```

```math
\frac{G(N)-G(N-1)}{R(1)}=1+\frac sN+\frac1{N^2}\Bigl(\frac\eta2-\hat rs\Bigr)+O(N^{-3}) .
```

With $`K=\hat r+s/2`$ the quotient is

```math
1-\mathrm{TH}=\frac1N+\frac{K-1}{N^2}+\frac1{N^3}\Bigl[\frac\eta3-\frac s2+(1-K)^2+s(1-K)\Bigr]+O(N^{-4}) . \qquad\text{(16.1)}
```

$`\hat r`$ is a sum over the four centres: $`L_{c+1}(c)+O(N^{-2})`$ for a centre with $`c+1`$ servers, and $`c\,p_c'(c)/p_c(c)+O(N^{-2})`$ for one with $`c`$ servers, where $`p_c`$ is the polynomial of [section 3](#3-theorem-b-greedy-is-right-for-large-n-when-workloads-and-c-are-fixed). Let $`\Delta_i`$ be the difference of the two, that is $`(\log E_c)'(1)`$ in the notation of section 3: $`4/3`$ for $`c=1`$, $`43/18`$ for $`c=2`$, $`1630/477=3.4171\ldots`$ for $`c=3`$. Choose $`a_i=2(\Delta_i-\Delta_m)`$. Then $`K=K_0+(w_i+w_j)/N+O(N^{-2})`$ for the state $`\{i,j\}`$, with $`K_0`$ the same for all states. So in (16.1) the terms that depend on the state are $`N^{-3}`$ times

```math
y_i+y_j+\frac{a_ia_j}3,\qquad y_i=w_i+\frac{a_i^2}3-\frac{a_i}2+a_i(1-K_0),
```

and the $`y_i`$ can be given any values by the choice of the $`w_i`$. Take $`y_p=y_q=0`$ and $`y_m=y_{m'}=-y`$ with $`y\gt0`$. As $`a_m=a_{m'}=0`$, the state $`\{m,m'\}`$ costs $`-2y`$, the states $`\{p,m\},\{p,m'\},\{q,m\},\{q,m'\}`$ cost $`-y`$, and $`\{p,q\}`$ costs

```math
\frac{a_pa_q}3=\frac43\Bigl(\frac43-\frac{43}{18}\Bigr)\Bigl(\frac{1630}{477}-\frac{43}{18}\Bigr)=-\frac{2071}{1431}=-1.447\ldots
```

So for $`0\lt y\lt1.44`$, $`y\ne2071/2862=0.7236\ldots`$, and $`N`$ large, both $`\{m,m'\}`$ and $`\{p,q\}`$ have a strictly higher throughput than the four mixed states, and they differ from each other. Take the worse of the two. Its single moves are these. A server from an upgraded centre to one that is not upgraded gives a mixed state. A server from one upgraded centre to the other leaves three centres of ratio near 1, with $`1-\mathrm{TH}=2/N+O(N^{-2})`$. A server taken from a centre that is not upgraded and has $`c\ge2`$ leaves $`\mathrm{TH}\le(c-1)/c+o(1)`$. All are strictly worse for $`N`$ large. ∎

(`check_local_optimum_expansion.py`, full mode only, compares (16.1) with 50-digit values up to $`N=400`$: the differences approach the predicted limits like $`1/N`$. A test.)

*More than four centres.* Take the network with four centres and add $`M-4`$ centres with workload $`e\gt0`$ and one server each; $`C`$ grows by $`M-4`$. For fixed $`N`$ there are finitely many allocations, and for each of them $`\mathrm{TH}_N`$ tends, as $`e\to0`$, to the value for the first four centres alone, whatever number of servers the new centres have. So all strict inequalities of the network with four centres persist for small $`e`$. There are new options.

* A move from a centre $`j`$ with $`c_j\ge2`$ to a new centre. Its limit is the throughput with one server less at $`j`$. This is strictly smaller, because $`c_j\le4\lt N`$ (consequence of [Lemma 1](#1-comparison-lemma)).
* A move from a new centre does not exist, as the new centres have one server.
* In greedy, a server for a new centre gains an amount that tends to 0. Every step of greedy in the network with four centres gains a fixed positive amount, as the centre has at most 3 servers before it, and $`3\lt N`$.

The ties of greedy between the two equal centres stay exact ties by symmetry, and both choices lead to the same end. How small $`e`$ has to be may depend on $`N`$; $`N_1`$ does not depend on $`M`$. ∎ (`check_local_optimum_extensions.py` tests this with $`e=10^{-9}`$ and 1, 3 and 6 further centres, in exact fractions.)

**How bad can a local optimum be?** An exact example (`check_local_optimum_loss_1.py` with two evaluators, `check_local_optimum_loss_2.py`): $`N=26`$, workloads 0.31288, 0.999653, 0.999653, 5.811506. The allocation $`(1,4,4,15)`$ loses the fraction 0.001802 against $`(2,3,3,16)`$, and every single move from it is worse; the best one loses only $`1.1\cdot10^{-7}`$. This is the largest loss that a floating-point search found. What is proved for all local optima is that they reach at least $`1/2`$ ([Corollary H.1](#10-theorem-h-at-least-half-in-the-closed-network)).

**A remark on discrete concavity.** An M-concave function (Murota) lives on integer points with a fixed sum, and a local optimum under single exchanges is then a global one. So Theorem Q shows that $`\mathrm{TH}_N`$ is in general not M-concave on the allocations of a fixed number of servers. This can be seen directly at $`N=5`$. Let $`A=(2,2,2,4)`$ and $`B=(1,3,3,3)`$ in the example above. The exchange property would ask, for the first centre, where $`A`$ has more servers than $`B`$, that $`\mathrm{TH}(A)+\mathrm{TH}(B)`$ be at most $`\mathrm{TH}(1,3,2,4)+\mathrm{TH}(2,2,3,3)`$ or at most $`\mathrm{TH}(1,2,3,4)+\mathrm{TH}(2,3,2,3)`$. All four allocations on the right are single moves from $`A`$, so they are worse than $`A`$, which is worse than $`B`$. So both fail. M-natural concave functions are M-concave when restricted to a fixed sum (a standard fact, quoted from memory). So $`\mathrm{TH}_N`$ is in general not M-natural concave in the server numbers either. This remark was checked by the AI session that built this page and by no referee.
