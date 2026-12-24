# Proofs

> **Checking status (24 December 2026): AI-generated, read by one AI referee, no human review.** Sections 1 to 6 were written by an AI agent (Claude) and read by one fresh AI referee (Claude), who found no wrong step and asked for corrections of wording and scope. These are in. Sections 7 to 9 were written by that referee. One other AI session checked 7 and 8 by hand and 9 by an exact program and by reading. The AI session that built this page read 7 to 9 once more and wrote its own programs for them; it closed one small gap in section 8, marked there. That paragraph has been read by no referee. Nothing here is proved in Lean.

"Centre" and "server" are the words of the literature for the "station" and "machine" of [README.md](README.md). Programs named below are in [checks/](checks/).

**Contents.** [0 Model](#0-model-rule-credits) · [1 Comparison lemma](#1-comparison-lemma) · [2 Theorem A, when greedy can fail](#2-theorem-a-exactly-when-greedy-can-fail) · [3 Theorem B, many jobs](#3-theorem-b-greedy-is-right-for-large-n-when-workloads-and-c-are-fixed) · [4 Theorem C, prices](#4-theorem-c-a-price-per-server-and-stopping-when-the-profit-no-longer-rises) · [5 Theorem D, the loss](#5-theorem-d-the-loss-comes-arbitrarily-close-to-119-or-exceeds-it) · [6 Theorem E, averaged model](#6-theorem-e-at-least-half-in-the-averaged-model-only) · [7 Two centres](#7-two-centres-throughput-is-concave-in-each-server-number-and-supermodular) · [8 Theorem F, equal workloads](#8-theorem-f-equal-workloads) · [9 Proposition G](#9-proposition-g-three-centres-and-seven-servers-greedy-fails-for-every-large-n)

**Weakest steps.** Three places deserve a sceptical reader first.

1. The local-limit estimate in Theorem D, step 3. It is a hand argument, and the two sides compared there are close (2.46874 and 2.46822).
2. The comparison of poles and Lemma 2 in Theorem B, also by hand.
3. In Theorem A, the reduction of the family $`N\ge 60`$ to nine inequalities. The inequalities themselves rest on a computer certificate.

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

**Theorem D.** Let the loss be $`1-\mathrm{TH}(\text{greedy})/\mathrm{TH}(\text{best})`$. Its supremum over all networks, with any choice at ties, is at least $`1/19=0.0526\ldots`$ So no guarantee above $`18/19`$ holds.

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

**Upper bound.** Only the trivial one is proved here: $`\mathrm{TH}(\text{best})\le N/\sum\rho_i\le N\,\mathrm{TH}(1,\ldots,1)\le N\,\mathrm{TH}(\text{greedy})`$.

## 6. Theorem E: at least half, in the averaged model only

The *averaged model* replaces the closed network by independent open M/M/c queues whose common rate $`T`$ is tuned so that the mean total number of jobs is $`N`$: $`\sum_iL_{c_i}(\rho_iT)=N`$. $`N`$ may be any positive real. $`T`$ is increasing in the servers. It is a known kind of approximation; **Theorem E says nothing exact about the closed network.**

**Theorem E.** In the averaged model greedy always reaches at least half of the best $`T`$.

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
