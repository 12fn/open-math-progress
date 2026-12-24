# Greedy group calls: proofs

Status: AI-generated. Two AI referees in separate sessions read every line of an earlier wording, each with own programs. A third AI session read the text as it now stands, section 7 included. No human has read it. The Main theorem, the closed form, Theorem 3 and the Corollary in section 7 are also proved in [Lean](lean/README.md), with other arguments in some places. So is the least number of calls that completes (section 6), which is quoted here.

There are $`n`$ people, each with one item of news. In a *call* exactly $`k`$ people take part, and afterwards each of them knows everything that any of them knew. A *schedule* is a sequence of $`m`$ calls. Its *total* is the sum, over the people, of the number of items known at the end (the own item counts). Its *deficit* $`D`$ is $`n^2`$ minus the total, that is, the number of pairs (person, item) with the item unknown to the person. A schedule *completes* if $`D=0`$. A schedule is *greedy* if every call raises the total by the largest amount possible at that moment; ties may be broken in any way.

> **Main theorem.** Let $`2\le k\le n`$, and let $`m`$ be such that no schedule of $`m`$ calls completes. Then every greedy schedule of $`m`$ calls has the largest total among all schedules of $`m`$ calls.

The condition on $`m`$ cannot be dropped. For $`n=4`$, $`k=2`$, $`m=4`$ the largest total is 16 and greedy reaches 15.

## Plan

Put

```math
q=k-1,\qquad g=\Bigl\lceil\frac{n-1}{q}\Bigr\rceil,\qquad r=n-1-(g-1)q\in\{1,\ldots,q\},\qquad J=2g-2-m .
```

By Lemma 1, $`g`$ is the least number of calls after which somebody can know everything. Section 2 computes the greedy total and shows that ties do not matter. It also shows that $`2g-1`$ greedy calls complete. So only $`m\le2g-2`$ is left:

| Length | Where | Method |
|---|---|---|
| $`m<g`$ | start of section 3 | one-line count (Williams) |
| $`g\le m\le2g-4`$, so $`J\ge2`$ | Theorem 1, section 3 | remove people who hear their own item, then count |
| $`m=2g-2\ge g`$, so $`J=0`$ | Theorem 3, section 4 | count missing pairs |
| $`m=2g-3\ge g`$, so $`J=1`$ | Theorem 2, section 5 | count missing pairs; two trees; the process of section 3 once more |

Theorems 2 and 3 say more than needed: at these two lengths the deficit of *any* schedule is 0 or at least the greedy deficit.

**What is quoted.** Nothing. The least number of calls that completes is known (Lebensold 1973; Kleitman and Shearer 1980; see [PRIOR_WORK.md](PRIOR_WORK.md)). The proof does not use it. Section 6 says which parts of it are proved here on the way.

## Notation

| Symbol | Meaning |
|---|---|
| $`q=k-1`$, $`u_t=1+tq`$ | |
| $`g`$, $`r`$ | see above; $`u_{g-1}+r=n`$ |
| $`F=m-g+1`$, $`J=2g-2-m`$ | so $`F+J=g-1`$; $`F\ge1`$ when $`m\ge g`$ |
| $`D_g`$ | deficit of the greedy schedules of $`m`$ calls |
| $`b=(J-1)q+2r`$ | equals $`2(n-1)-q-qm`$ |
| $`f_t`$, $`l_t`$ | number of people whose first call is $`t`$; whose last call is $`t`$ |
| $`A_t`$ | set of items known to the people of call $`t`$ just after it, or the size of this set |
| $`B_t`$ | number of people reached by a time path that starts at $`t`$, the people of $`t`$ included |
| $`\mathrm{Anc}(t)`$, $`\mathrm{Desc}(t)`$ | calls with a path to $`t`$; calls with a path from $`t`$; both contain $`t`$ |
| $`q_t`$, $`w_t=q-q_t`$ | in section 3, size of call $`t`$ minus one, and its number of holes |
| $`\delta`$, $`\Lambda`$, $`h`$ | section 3.2 |
| $`\alpha_t=n-B_t`$, $`\beta_t=n-A_t`$ | people not reached from $`t`$; items not known at $`t`$ |

For $`m\ge g`$ we have $`n-1=(g-1)q+r`$, and hence $`n-b-k=Fq-r\ge0`$.

The numbering jumps from Lemma 3 to Lemma 5. It is kept because the reports and programs use it.

## 1. The call graph

Number the calls $`1,\ldots,m`$ in time order. For each person and each pair $`s<t`$ of consecutive calls of that person draw an arrow $`s\to t`$; parallel arrows are allowed. Then every call has at most $`k`$ arrows in and at most $`k`$ arrows out, $`f_t=k-\mathrm{in}_t`$ and $`l_t=k-\mathrm{out}_t`$. Let $`n_0`$ be the number of people who are never called. Put $`p_t=|\mathrm{Anc}(t)|`$.

**Lemma 1.** $`A_t=\sum_{s\in\mathrm{Anc}(t)}f_s=1+p_tq-\mathrm{cyc}_t\le u_{p_t}`$, where $`\mathrm{cyc}_t\ge0`$ is the number of arrows inside $`\mathrm{Anc}(t)`$ minus $`p_t-1`$.

*Proof.* An item reaches call $`t`$ exactly when the first call of its owner lies in $`\mathrm{Anc}(t)`$. Every arrow into a member of $`\mathrm{Anc}(t)`$ starts in $`\mathrm{Anc}(t)`$. So the sum is $`kp_t`$ minus the number of arrows inside $`\mathrm{Anc}(t)`$. As $`\mathrm{Anc}(t)`$ is connected, it has at least $`p_t-1`$ arrows. QED

**Lemma 2.** Let $`\mathrm{ov}_t=f_t+\sum_{s\to t}A_s-A_t\ge0`$, the sum running over the arrows into $`t`$. Then

```math
\text{total}=n_0+\sum_tl_tA_t=n+q\sum_tA_t-\sum_t\mathrm{ov}_t .
```

*Proof.* A called person ends with $`A_t`$, where $`t`$ is the last call of that person. Further $`\sum_tl_tA_t=k\sum_tA_t-\sum_{s\to t}A_s=\sum_t(kA_t+f_t-\mathrm{ov}_t-A_t)`$, and $`\sum_tf_t=n-n_0`$. QED

Conversely, every directed multigraph on $`1,\ldots,m`$ whose arrows go forward in time and in which every call has at most $`k`$ arrows in and at most $`k`$ arrows out comes from a schedule: at each call match the arriving arrows with the leaving arrows as you like. The exhaustive programs use this.

**Reversing time.** Reverse the order of the calls. Then "person $`v`$ does not know the item of $`u`$" becomes "person $`u`$ does not know the item of $`v`$". So $`D`$ stays, and first and last calls, $`\alpha`$ and $`\beta`$, $`\mathrm{Anc}`$ and $`\mathrm{Desc}`$ change places.

## 2. Greedy: closed form, and ties do not matter

**Lemma 3.** Let $`2\le k\le n`$. All greedy schedules of $`m\le2g-1`$ calls have the same total $`G(n,k,m)`$:

* If $`m<g`$, then $`G=n+q\sum_{t=1}^{m}u_t`$.
* If $`m\ge g`$, then exactly $`M=\max(0,\ n-1-(m-g+1)q)`$ people do not know everything, and

```math
G=n^2-\sum_{i=1}^{M}\Bigl(r+q\Bigl\lfloor\frac{i-1}{q}\Bigr\rfloor\Bigr).
```

*Proof.* **Claim:** after $`t<g`$ greedy calls, $`k`$ people know a set of $`u_t`$ items; for each $`s`$ with $`1\le s<t`$ some $`q`$ people know a set of $`u_s`$ items; these sets are nested; all others are uncalled.

This is true for $`t=1`$. Let it hold for $`t\ge1`$, and consider the next call. Take a call with $`j`$ uncalled people whose best informed called member knows $`u_s`$ items (*level* $`s`$). Its union has $`u_s+j`$ items, and its gain is $`k(u_s+j)`$ minus the numbers known before by its members. Suppose first that $`j\le q`$.

* Replace the best informed member by one of level $`t`$. This raises the gain by at least $`q(u_t-u_s)\ge0`$, strictly if $`s<t`$.
* Replace another called member by an uncalled person, if one is available. This raises the union by one and does not raise the number known before, so it raises the gain.

If $`j=k`$, no called person takes part and the gain is $`kq`$. One person of level $`t`$ with $`q`$ uncalled people gains $`qu_t+kq-q=qu_t+q^2>kq`$, because $`u_t\ge k>1`$.

If $`t<g-1`$, at least $`q`$ people are uncalled. So the greedy call consists of one person of level $`t`$ and $`q`$ uncalled people. Which of the $`k`$ best informed people is taken is immaterial. This proves the claim.

At call $`g`$ exactly $`n-u_{g-1}=r`$ people are uncalled, $`1\le r\le q`$. The same exchanges give one best informed person, all $`r`$ uncalled people and, by the size of the gain, the $`q-r`$ least informed others. (For $`r=q`$ this is the same call as before. For $`g=1`$ we have $`n=k`$, and one call completes.)

From then on the known sets are nested and nobody is uncalled. A call has gain $`k`$ times its best level minus the sum of its levels, both counted in items. By the same exchange it is better to take a fully informed person than not to, and the other $`q`$ members are the least informed ones. So each later call makes the $`q`$ least informed people fully informed, or all of them if fewer than $`q`$ are left. The sorted list of levels is therefore determined. After call $`g`$ there are $`k=1+q`$ fully informed people, after call $`m`$ there are $`\min(n,\ 1+(m-g+1)q)`$. The other $`M`$ people hold the highest levels, $`q`$ each at $`u_{g-1},u_{g-2},\ldots`$. So their deficits are $`r`$ ($`q`$ times), $`r+q`$ ($`q`$ times), and so on. QED

So "every greedy schedule has the largest total" and "some greedy schedule has the largest total" are the same statement for $`m\le2g-1`$. For $`m=2g-1`$ we get $`M=0`$, because $`n-1\le gq`$: greedy completes. So $`m\le2g-2`$ for every $`m`$ in the Main theorem.

**For the rest** let $`m\ge g`$. Then $`M=r+Jq`$ for $`J\ge0`$. Summing Lemma 3 gives

```math
2D_g=b^2+qb+2r(q-r).\qquad\text{(1)}
```

For $`J=0`$ this is $`D_g=r^2`$, and for $`J=1`$ it is $`D_g=r^2+2rq`$.

## 3. The lengths up to 2g-4

**The range $`m<g`$.** By Lemma 1 call $`t`$ brings at most $`qA_t\le qu_t`$ new items, and greedy attains this. This count is due to Williams: Lemma 2 of the arXiv version for $`k=2`$, and for every $`k`$ the remark after Conjecture 3.2 in the journal version.

**Theorem 1.** Let $`k\ge2`$, $`m\ge g`$ and $`J\ge2`$, that is $`g\le m\le2g-4`$. Then every schedule of $`m`$ calls of $`k`$ people has deficit at least $`D_g`$.

### 3.1 Schedules with calls of different sizes

In this section calls of at most $`k`$ people are allowed. Put $`q_t=\max(\text{number of people in }t-1,\ 0)`$. A call of one person does nothing and is replaced by the empty call. "Size" means $`q_t`$, and "the calls of $`v`$" means the calls of $`v`$ with at least two people. Let $`w_t=q-q_t`$ be the number of *holes* of $`t`$, and

```math
B=\sum_tq_t,\qquad W=\sum_tq_t(q-q_t).
```

A person $`v`$ *hears the own item* if some time path starts at a call of $`v`$, ends at a later call of $`v`$, and is carried by people other than $`v`$.

**Lemma 5 (removal).** Suppose that $`v`$ hears the own item and $`n-1\ge k`$. Let $`x`$ and $`y`$ be the first and the last call of $`v`$. There is a schedule of the other $`n-1`$ people with the same calls in the same order and the same sizes, except that $`x`$ and $`y`$ each have one person less, in which every person knows at least the items (other than the item of $`v`$) that this person knew before.

*Proof.* Let $`e_1<\cdots<e_s`$ be the calls of $`v`$. Let the path go from $`e_a`$ to $`e_b`$, $`a<b`$, with first carrier $`u`$ in $`e_a`$, last carrier $`z`$ in $`e_b`$, and *holder* $`h(t)`$ at time $`t`$ in between. Take $`v`$ out of all these calls. In $`e_i`$ put instead:

* for $`2\le i\le a`$: somebody else from $`e_{i-1}`$;
* for $`a<i<b`$: the holder $`h(e_i)`$;
* for $`b\le i\le s-1`$: somebody else from $`e_{i+1}`$.

In $`e_1`$ and $`e_s`$ put nobody. If the substitute is already in the call, put any other person in, so that the size is kept. This is possible because $`n-1\ge k`$. Extra participants never lose information.

What $`v`$ would carry from $`e_{i-1}`$ to $`e_i`$, $`i\le a`$, is carried by the substitute, who was in $`e_{i-1}`$. The first carrier $`u`$ has everything known in $`e_a`$. The holder keeps it, adds what the calls $`e_i`$, $`a<i<b`$, bring, and passes it on at each change of holder. So $`z`$ brings to $`e_b`$ all that $`v`$ would. For $`i>b`$ the substitute put into $`e_{i-1}`$ is a person of $`e_i`$ and brings along what $`v`$ would.

So all transmission through $`v`$ is replaced. The argument applies to anything that starts at a call $`t`$ which keeps at least two people: every remaining person reached from $`t`$ is still reached from $`t`$, and every item (not that of $`v`$) known at $`t`$ is still known at $`t`$. (If $`e_1`$ or $`e_s`$ keeps only one person $`p`$, then $`p`$ is the substitute in $`e_2`$, or in $`e_{s-1}`$, or is a holder, so $`p`$ carries on what passed through that call.) QED

For $`k=2`$ this is Lemma 3 of Williams (Lemma 2.3 in the journal version), credited there to Baker and Shostak (1972).

If $`\alpha`$ people miss the item of $`v`$ and $`v`$ misses $`\beta`$ items, then the deficit falls by at least $`\alpha+\beta`$: the new deficit satisfies $`D'\le D-\alpha-\beta`$. Here $`\alpha=n-B_x`$ and $`\beta=n-A_y`$.

**Lemma 6 (nobody hears the own item).** If nobody does, then $`2D\ge2n(n-1)-(n+k)B+W`$.

*Proof.* Let $`a_v`$ people know the item of $`v`$, and let $`v`$ know $`b_v`$ items. Each call brings the item of $`v`$ to at most $`q_t`$ new people. So $`a_v-1`$ is at most the sum of $`q_t`$ over the calls that bring this item to somebody new. By connectedness $`b_v-1`$ is at most the sum of $`q_t`$ over the calls with a path to the last call of $`v`$. A call without $`v`$ cannot be of both kinds, since $`v`$ would hear the own item. Hence $`a_v+b_v-2\le B+\sum_{t\ni v}q_t`$. Sum over $`v`$:

```math
2(n^2-D)-2n\le nB+\sum_t(q_t+1)q_t=nB+B+qB-W .
```

QED For $`k=2`$ this is Lemma 4 of Williams (Lemma 2.4 in the journal version), which the thesis of Williams credits to Baker and Shostak.

**Lemma 7.** If $`B=n-1`$, then $`2D\ge B(B-q)+W`$.

*Proof.* Call $`t`$ brings at most $`q_tA_t`$ new items: if $`K_i`$ are the sets of its people and $`A`$ is their union, then $`\sum_i(|A|-|K_i|)\le(q_t+1)|A|-|A|`$. Also $`A_t\le1+\sum_{s\le t}q_s`$. So the total is at most $`n+B+(B^2+\sum_tq_t^2)/2`$, and $`\sum_tq_t^2=qB-W`$. QED

### 3.2 The process

Start from a schedule of $`m`$ calls of exactly $`k`$ people. As long as the number of people exceeds $`b+k`$ and somebody hears the own item, apply Lemma 5. After $`h`$ steps there are $`n'=n-h`$ people and $`B'=qm-2h`$. So $`2(n'-1)-q-B'=b`$ still holds. Put

```math
\delta=n'-b-k=Fq-r-h\ge0 .
```

Let $`D'`$ and $`W'`$ belong to the last schedule, and let $`\Lambda`$ be the sum of all $`\alpha+\beta`$ removed. So $`D\ge D'+\Lambda`$.

If the process stops because nobody hears the own item, Lemma 6 with $`B'=n'+(n'-2-q-b)`$ gives

```math
2D'\ge b^2+qb+\delta(b-q-2)+W'.\qquad\text{(2)}
```

If it stops with $`n'=b+k`$, then $`B'=n'-1=b+q`$, and Lemma 7 gives (2) with $`\delta=0`$.

**Lemma 8.** Let $`s_t`$ and $`e_t`$ be the numbers of removed people whose first, respectively last, call was $`t`$ at the time of their removal. Let $`f(x)=x(q-x)`$ on $`[0,q]`$, extended with period $`q`$. If $`b\ge q`$, then

```math
W'+2\Lambda\ \ge\ \sum_tf(s_t)+\sum_tf(e_t)\ \ge\ 2f(h).
```

*Proof.* At the end $`w_t=s_t+e_t`$, and $`\sum_ts_t=\sum_te_t=h`$. So

```math
W'=\sum_tw_t(q-w_t)=\sum_ts_t(q-s_t)+\sum_te_t(q-e_t)-2\sum_ts_te_t .
```

Let $`s_t,e_t\ge1`$. A person removed with first call $`t`$ loses $`\alpha=n''-B_t`$, one with last call $`t`$ loses $`\beta=n''-A_t`$, with the values at the time of removal, when there are $`n''`$ people. By the last remark in the proof of Lemma 5, a remaining person once reached from $`t`$ stays reached, and an item once known at $`t`$ stays known there, as long as $`t`$ keeps two people. So $`n''-B_t`$ and $`n''-A_t`$ never grow, and all these numbers are at least the values just before the last of those removals; $`t`$ still has two people then. At that moment the calls with a path to $`t`$ and those with a path from $`t`$ share only $`t`$. Hence $`A_t+B_t\le2+B''+q_t\le2+B''+q`$, and $`\alpha+\beta\ge2(n''-1)-B''-q=b`$. So the loss at $`t`$ is at least $`s_t\alpha+e_t\beta\ge\min(s_t,e_t)\,b\ge s_te_t`$, because $`b\ge q\ge\max(s_t,e_t)`$. This gives the first inequality. The second one holds because $`f`$ is subadditive. QED

As $`h=Fq-r-\delta`$, we have $`f(h)=f(r+\delta)`$. With (1), the bound $`D\ge D_g`$ follows if

```math
\delta(b-q-2)+2f(r+\delta)\ \ge\ 2f(r).\qquad\text{(3)}
```

For $`J\ge2`$ we have $`b=(J-1)q+2r\ge q`$, so Lemma 8 applies.

**The case $`r=q`$.** Then $`f(r)=0`$ and $`b-q-2=Jq-2\ge0`$, so (3) holds. From now on $`r<q`$, hence $`q\ge2`$.

**The case $`J\ge3`$, $`r<q`$.** Then $`b-q-2\ge q+2r-2`$.

* If $`r+\delta\le q`$: $`f(r)-f(r+\delta)=\delta(2r+\delta-q)`$, and $`(q+2r-2)-2(2r+\delta-q)=3q-2r-2\delta-2\ge q-2\ge0`$.
* If $`r+\delta>q`$: $`\delta(q+2r-2)\ge(q-r)(q+2r-2)\ge2r(q-r)`$.

**The case $`J=2`$, $`r<q`$.** Then $`b-q-2=2r-2`$.

* If $`r+\delta<q`$: $`2r-2\ge2(2r+\delta-q)`$, because $`r+\delta\le q-1`$. So (3) holds.
* Let $`\delta=q-r+d`$ with $`1\le d\le q`$. The difference of the two sides of (3) is $`d(2r-2)+2d(q-d)-2(q-r)`$. It is concave in $`d`$, equal to $`4r-4\ge0`$ at $`d=1`$, and equal to $`q(2r-2)-2(q-r)`$ at $`d=q`$. The last number is at least 0 for $`r\ge2`$.
* If $`r\ge2`$ and $`\delta\ge2q-r`$: $`\delta(2r-2)\ge2r(q-r)`$, since $`(2q-r)(r-1)-r(q-r)=q(r-2)+r>0`$.
* If $`r=1`$, (3) reads $`f(1+\delta)\ge q-1`$. This is true unless $`q`$ divides $`1+\delta`$.

What is left is

```math
J=2,\quad r<q,\quad q\text{ divides }r+\delta,\quad\text{and }(\delta=q-r\text{ or }r=1).\qquad\text{(4)}
```

There (3) fails by exactly $`2(q-r)`$.

### 3.3 The case (4)

Suppose $`D<D_g`$. Then by Lemma 8

```math
\sum_tf(s_t)+\sum_tf(e_t)\le W'+2\Lambda<2(q-r)\le2(q-1).
```

Here $`h`$ is a multiple of $`q`$. If some $`s_t`$ is not in $`\{0,q\}`$, then at least two are not, and the sum is at least $`2(q-1)`$, a contradiction. The same holds for $`e_t`$. So all $`s_t,e_t`$ are 0 or $`q`$, and no call has both, as $`w_t\le q`$. So $`h/q`$ calls lost all their $`q`$ places by removals of the first kind and $`h/q`$ by removals of the second kind. What remains is a schedule of $`n'`$ people with $`m'=m-2h/q`$ calls of exactly $`k`$ people, with the same $`r`$ and $`J=2`$ ($`g`$ and $`F`$ both drop by $`h/q`$, and $`F\ge1`$ still because $`\delta=Fq-r>0`$). Nobody hears the own item, and $`D'\le D<D_g`$; note that $`D_g`$ depends on $`q,r,J`$ only.

Write $`n,m,g,F,D`$ for the new values. Now $`\delta=Fq-r`$, so $`F=1`$ or $`r=1`$. We show that this is impossible.

The quantities $`c_v`$ and $`d_v`$ below extend the proof of Lemma 4 in the preprint of Williams. Let $`I_v`$ be the set of calls with a path to the last call of $`v`$, and $`O_v`$ the set of calls with a path from the first call of $`v`$; both contain the calls of $`v`$. Let $`d_v`$ be the number of calls of $`v`$, and $`c_v`$ the number of calls in neither set. As nobody hears the own item, $`I_v`$ and $`O_v`$ share exactly the calls of $`v`$, so $`|I_v|+|O_v|=m+d_v-c_v`$. With $`i=g-1-|I_v|`$ and $`j=g-1-|O_v|`$ this says

```math
i+j=2-d_v+c_v .
```

By Lemma 1, $`\beta_v\ge n-1-q|I_v|=r+qi`$ and likewise $`\alpha_v\ge r+qj`$, where $`\beta_v`$ is the number of items $`v`$ misses and $`\alpha_v`$ the number of people who miss the item of $`v`$. Both are also at least 0. Let $`l(d)=2r+q(2-d)`$ and $`\varepsilon_v=\alpha_v+\beta_v-l(d_v)`$. Since $`\sum_vd_v=km`$,

```math
\sum_vl(d_v)=n(2r+2q)-qkm=2D_g-2(q-r)+2q(r-1)(F-1),
```

and the last term is 0 because $`F=1`$ or $`r=1`$. As $`\sum_v(\alpha_v+\beta_v)=2D<2D_g`$, we get

```math
\sum_v\varepsilon_v<2(q-r).\qquad\text{(5)}
```

If $`i,j\ge0`$, then $`\varepsilon_v\ge qc_v`$.

**The case $`F=1`$,** so $`m=g=4`$.

*Exactly one call without an outgoing arrow.* It is the last call, all others have $`l_t\le q`$, and $`A_t\le\min(n,u_t)`$. So the $`k`$ best informed people know at most $`n`$ items each, the next $`q`$ at most $`\min(n,u_{m-1})`$, the next $`q`$ at most $`\min(n,u_{m-2})`$, and so on. This is the greedy distribution of Lemma 3, so $`D\ge D_g`$.

*Exactly one call without an incoming arrow.* Reverse time.

*At least two of each.* No call has a path from all others, so $`|I_v|\le g-1`$; likewise $`|O_v|\le g-1`$. So $`i,j\ge0`$ and $`\varepsilon_v\ge qc_v`$. No call is comparable, by paths, to all the others. A call without incoming arrow is not comparable to another such call, and the same holds for outgoing arrows. If $`t`$ has both incoming and outgoing arrows, the other three calls include two without incoming and two without outgoing arrows, so one of them is isolated. So $`d_v=1`$ implies $`c_v\ge1`$, and $`d_v=0`$ gives $`c_v=4`$. Hence $`\sum_vc_v\ge\sum_v(2-d_v)=2n-4k=2q+2r-2`$, and $`\sum_v\varepsilon_v\ge q(2q+2r-2)\ge2(q-r)`$, against (5).

**The case $`F\ge2`$, $`r=1`$.** Then $`g=F+3\ge5`$, $`m=2g-4\ge6`$ and $`n=2+(g-1)q`$.

*Values of $`\varepsilon`$.* If $`i\le-1`$ and $`j\ge0`$, then $`\varepsilon_v\ge1+qj-l(d_v)=q(j+d_v-2)-1`$, and $`j\ge3-d_v+c_v`$, so $`\varepsilon_v\ge q-1+qc_v`$. The same holds with $`i`$ and $`j`$ exchanged. If $`i,j\le-1`$, then $`d_v\ge4+c_v`$ and $`\varepsilon_v\ge-l(d_v)\ge2q-2`$. Call $`v`$ *normal* if $`c_v=0`$ and $`i,j\ge0`$. In all cases $`\varepsilon_v\ge0`$, and $`\varepsilon_v\ge q-1`$ if $`v`$ is not normal. So by (5) at most one person $`w`$ is not normal; if there is none, take any person as $`w`$. A normal person has $`i+j=2-d_v\ge0`$, so $`d_v\le2`$, and $`d_v=0`$ would give $`c_v=m`$. So $`d_v`$ is 1 or 2. Every call has $`k\ge3`$ people, so at least two normal ones.

*No normal person has $`d=1`$.* Suppose $`v`$ has, and let $`t`$ be the only call of $`v`$. Then $`i+j=1`$. If $`i=1`$, then $`t`$ has $`|I_v|-1=g-3\ge2`$ calls before it on paths. Let $`z`$ be one of them, $`p`$ normal in $`z`$, and $`x`$ the first call of $`p`$. There is a path from $`x`$ to $`t`$, so $`O_p`$ contains $`O_v`$ and at least one more call. As $`|O_v|=g-1`$, this gives $`|O_p|\ge g`$, against $`j\ge0`$ for $`p`$. If $`j=1`$, reverse time.

*So normal people have $`d=2`$ and $`i=j=0`$,* that is $`|O_p|=|I_p|=g-1`$. No call $`t`$ is the first call of a normal $`p`$ and the last call of a normal $`p'`$: for the first call $`x`$ of $`p'`$ the set $`O_{p'}`$ would strictly contain $`O_p`$. So the calls split into $`X`$ (first calls of normal people) and $`Y`$ (last calls of normal people). If $`w_X`$ and $`w_Y`$ are the numbers of calls of $`w`$ in $`X`$ and in $`Y`$, then

```math
k|X|=n-1+w_X,\qquad k|Y|=n-1+w_Y,\qquad w_X+w_Y=d_w .
```

Now $`d_w\le3`$. Indeed, let $`d_w\ge4`$. If $`i,j\ge0`$, then $`c_w\ge2`$ and $`\varepsilon_w\ge2q`$. If one of $`i,j`$ is negative and the other one, say $`j`$, is not, then $`\varepsilon_w\ge-1+q(j+d_w-2)\ge2q-1`$. If both are negative, $`\varepsilon_w\ge2q-2`$. All this is against (5). Also $`k`$ divides $`w_X-w_Y`$.

* If $`w_X\ne w_Y`$, then $`k=3`$ and $`\{w_X,w_Y\}=\{3,0\}`$. So $`|X|`$ and $`|Y|`$ differ by 1. But $`|X|+|Y|=m`$ is even: impossible.
* If $`w_X=w_Y=0`$, then $`w`$ is uncalled, $`c_w=m`$ and $`i=j=g-1\ge0`$. So $`\varepsilon_w\ge qm>2(q-1)`$, against (5).
* If $`w_X=w_Y=1`$, then $`|X|=|Y|=g-2`$, and $`k(g-2)=n=2+(g-1)q`$ gives $`g=q+4=k+3`$. For $`x`$ in $`X`$ and a normal $`p`$ with first call $`x`$ we have $`|O_p|=g-1=k+2`$. But all arrows of normal people go from $`X`$ to $`Y`$, and $`w`$ has one arrow. If this arrow goes from $`X`$ to $`Y`$, only $`x`$ and at most $`k`$ further calls are reachable from $`x`$. If it goes from $`y_0`$ in $`Y`$ to $`x_0`$ in $`X`$, take $`x=x_0`$: then $`y_0`$ is not reachable from $`x_0`$, so again at most $`k+1`$ calls are reachable. Contradiction.

This proves Theorem 1. QED

## 4. Missing pairs, and the length 2g-2

**Set-up for sections 4 and 5.** Let $`m=2g-2-J`$ with $`J\in\{0,1\}`$ and $`m\ge g`$. Let $`D\ge1`$ be the deficit of a schedule of $`m`$ calls of $`k`$ people *in which everybody is called*. For a call $`t`$ let $`\alpha_t`$ be the number of people not reached by a path from $`t`$, and $`\beta_t`$ the number of items not known at $`t`$.

A person whose first call is $`s`$ is a *starter* at $`s`$; one whose last call is $`t`$ is an *ender* at $`t`$. The starter $`u`$ at $`s`$ is *missed* by the ender $`v`$ at $`t`$, that is, $`v`$ does not know the item of $`u`$, if and only if there is no path from $`s`$ to $`t`$. So $`D`$ is the number of missing pairs $`(u,v)`$. A starter at $`s`$ is in $`\alpha_s`$ of them, an ender at $`t`$ in $`\beta_t`$.

Let $`E=\{t:\alpha_t=0\}`$ and $`L=\{t:\beta_t=0\}`$. Along a path $`\alpha`$ does not decrease and $`\beta`$ does not increase. So with $`t`$ in $`E`$ all calls with a path to $`t`$ are in $`E`$, and with $`t`$ in $`L`$ all calls with a path from $`t`$ are in $`L`$. If $`z`$ were in both, everybody would be reached from $`z`$ and everything would be known at $`z`$, so $`D=0`$. Hence $`E`$ and $`L`$ are disjoint. The other calls are called *middle*. Put $`A=g-1-|E|`$ and $`B=g-1-|L|`$. The number of middle calls is $`m-|E|-|L|=A+B-J`$.

By Lemma 1, a call where everything is known has at least $`g`$ ancestors, itself included, since $`1+q(g-1)<n`$. Apply this to the first call of $`L`$ in time: at least $`g-1`$ calls are not in $`L`$. So $`|L|\le m-g+1=g-1-J`$, that is $`B\ge J`$. Reversing time, $`A\ge J`$.

If $`t`$ has an ender $`v`$ and is not in $`L`$, then $`E`$ is contained in $`\mathrm{Anc}(t)`$, because $`v`$ is reached from every call of $`E`$ and $`t`$ is the last call of $`v`$. Let $`i_t`$ be the number of middle calls in $`\mathrm{Anc}(t)`$. Then $`|\mathrm{Anc}(t)|=|E|+i_t`$, and Lemma 1 gives the first line of (6). The second line is its time reversal, with $`o_s`$ the number of middle calls reached from $`s`$, $`s`$ included if it is middle.

```math
\begin{aligned}
\beta_t&\ge r+q\,y_t, & y_t&=A-i_t & &(t\notin L\text{ with an ender}),\\
\alpha_s&\ge r+q\,z_s, & z_s&=B-o_s & &(s\notin E\text{ with a starter; and then }L\subseteq\mathrm{Desc}(s)).
\end{aligned}\qquad\text{(6)}
```

If there is no path from $`s`$ to $`t`$, no call is both reached from $`s`$ and before $`t`$. So $`i_t+o_s\le A+B-J`$, that is

```math
y_t+z_s\ge J\quad\text{for every missing pair with starter at }s\text{ and ender at }t.\qquad\text{(7)}
```

**Lemma 9.** Let $`v`$ be an ender at $`t\notin L`$, let $`x=y_t`$, and let $`C`$ be the set of middle calls not in $`\mathrm{Anc}(t)`$; so $`|C|=B-J+x`$. All starters missed by $`v`$ are at calls of $`C`$ or of $`L`$; those in $`L`$ have $`z=B\ge J`$. For an integer $`c`$ let $`T_c=\{s\in C:o_s\ge c\}`$. If $`T_c`$ is not empty, then $`|T_c|\le|C|-c+1`$.

*Proof.* A middle call reached from $`s\in C`$ is in $`C`$, since otherwise there would be a path from $`s`$ to $`t`$. Let $`s`$ be the latest call of $`T_c`$ in time. The other calls of $`T_c`$ are not reached from $`s`$, and at least $`c`$ calls of $`C`$ are. The rest is clear. QED

**Lemma 10 (uncalled people).** Let $`J\in\{0,1\}`$ and $`m\ge g`$. If somebody is never called, then $`D\ge D_g`$, and $`D>D_g`$ if $`J=0`$.

*Proof.* Induction on $`n`$, using Theorems 2 and 3 for $`n-1`$ people. Drop one uncalled person. Then $`D=D'+2(n-1)`$, where $`D'`$ is the deficit of the other $`n-1`$ people, and $`2(n-1)=2(g-1)q+2r`$.

*$`J=0`$, so $`g\ge2`$.* If $`r\le2(g-1)`$, then $`2(n-1)\ge rq+2r>r^2`$. Otherwise $`r\ge2g-1\ge3`$. For $`n-1`$ people $`r`$ is replaced by $`r-1`$, and $`g`$ stays. If $`D'=0`$, the calls where all is known are at most $`g-1`$, because at least $`g-1`$ calls are not of this kind. Everybody ends in one of them, so $`n-1\le k(g-1)`$, that is $`r\le g-1`$, which is impossible. So $`D'\ge1`$. Theorem 3 for $`n-1`$ people, whether or not all of them are called, gives $`D'\ge(r-1)^2`$. Hence $`D\ge(r-1)^2+2r>r^2`$.

*$`J=1`$, so $`g\ge3`$.* We have $`2(n-1)\ge4q+2r`$, which is at least $`r^2+2rq`$ for $`r\le2`$. Let $`r\ge3`$. If $`D'=0`$, then likewise $`n-1\le k(g-2)`$, so $`g\ge q+r+2`$ and $`2(n-1)\ge2q(q+r+1)+2r>r^2+2rq`$. If $`D'\ge1`$, Theorem 2 for $`n-1`$ people gives $`D\ge(r-1)^2+2(r-1)q+4q+2r>r^2+2rq`$. QED

(There is no circle: Theorems 2 and 3 for $`n`$ people use Lemma 10 for $`n`$ people, which uses these theorems for $`n-1`$ people. In the theorems, the case in which everybody is called does not use Lemma 10.)

**Theorem 3.** Let $`m=2g-2\ge g`$. Every schedule of $`m`$ calls has $`D=0`$ or $`D\ge r^2=D_g`$.

No condition is needed here: people may be left uncalled, and it does not matter whether $`m`$ calls can complete. If they cannot, the theorem says that greedy has the largest total.

*Proof.* If somebody is never called, use Lemma 10. Let everybody be called, and let $`D\ge1`$. By (7), with $`J=0`$, each missing pair has $`y_t\ge0`$ or $`z_s\ge0`$, that is $`\beta_t\ge r`$ or $`\alpha_s\ge r`$.

If all missed starters have $`\alpha\ge r`$ and all missing enders have $`\beta\ge r`$, then some ender misses at least $`r`$ starters, each of which is in at least $`r`$ missing pairs. So $`D\ge r\cdot r`$.

Otherwise, reversing time if necessary, some missed starter $`u`$ at $`s`$ has $`\alpha_s<r`$, so $`z_s\le-1`$. Let the ender $`v`$ at $`t`$ miss it, and put $`x=y_t`$. Then $`x\ge1`$ by (7), and $`\beta_t\ge r+qx`$. Let $`T=T_{B+1}`$. By Lemma 9 $`|T|\le x`$. So at most $`kx`$ starters missed by $`v`$ are at calls of $`T`$. The others have $`z\ge0`$, hence $`\alpha\ge r`$.

* If $`x\ge r`$, then $`D\ge\beta_t\ge r+qr>r^2`$.
* If $`x<r`$, sum $`\alpha`$ over the at least $`r+qx`$ starters missed by $`v`$: $`D\ge kx+(r-x)r=r^2+x(k-r)>r^2`$. QED

**Proposition 11 (known).** If $`g\ge r+2`$, then some schedule of $`2g-2`$ calls completes.

This is part of the theorem of Lebensold and of Kleitman and Shearer. We give a construction, because the examples use it. The Main theorem does not need it.

*Proof.* The condition says $`n\le(g-1)k`$. First let $`g-1\le k`$. Let $`(N_{ij})`$ be a $`(g-1)\times(g-1)`$ matrix of positive integers with all row and column sums $`k`$. Take $`(g-1)k`$ tokens, $`N_{ij}`$ of them in cell $`(i,j)`$. Of these, $`n`$ are people, and the others, at most $`g-3\le k-2`$, are blanks. The first $`g-1`$ calls are the rows, the last $`g-1`$ calls are the columns. Every row contains a person. Fill a blank of cell $`(i,j)`$ in column call $`j`$ with a person of row $`i`$ if the cell has no person (these are different people for different $`i`$), and with anybody not yet in the call otherwise. Fill the row calls with anybody. Then each column call has somebody from every row call, so everything is known there, and everybody is in a column call.

For $`g-1>k`$ go up from $`g-1=k`$: with $`q`$ more people add one call at the start, of these people and one old person, and the same call again at the end. Then $`r`$ stays and $`g`$ grows by 1. QED

## 5. The length 2g-3

**Theorem 2.** Let $`m=2g-3\ge g`$. Every schedule of $`m`$ calls has $`D=0`$ or $`D\ge r^2+2rq=D_g`$. So if $`m`$ calls cannot complete, greedy has the largest total.

*Proof.* Suppose $`1\le D<D_g`$. By Lemma 10 everybody is called. We have $`J=1`$, so $`A,B\ge1`$.

Call a missed starter *heavy* if $`z\ge1`$, and a missing ender *heavy* if $`y\ge1`$. A heavy person is in at least $`r+q`$ missing pairs. By (7) $`y+z\ge1`$ for every missing pair, so one of the two is heavy. A missed starter with $`z=0`$ has $`\alpha\ge r`$, and all enders missing it are heavy. Starters missed at a call of $`L`$ have $`z=B\ge1`$.

Let $`c`$ and $`d`$ be the numbers of heavy enders and of heavy starters. Count the pairs with a heavy member, using $`\beta\ge r+qx`$ for one heavy ender $`v`$ if we know one with $`y=x`$ (otherwise $`x=1`$):

```math
D\ \ge\ F(c,d)=(r+qx)+(c-1)(r+q)+d(r+q)-cd\qquad\text{if }c\ge1.\qquad\text{(8)}
```

As $`D<D_g\le(r+q)^2`$, we have $`c,d<r+q`$. So $`F`$ increases in $`c`$ and in $`d`$.

### Case I: no missed starter has z < 0 and no missing ender has y < 0

If some starter has $`z=0`$ and some ender has $`y=0`$, then $`c\ge r`$ and $`d\ge r`$, and $`D\ge F(r,r)`$ with $`x=1`$, which is $`2r(r+q)-r^2=D_g`$. So, reversing time if necessary, all missing enders are heavy.

If all missed starters were heavy too, then $`d\ge r+q`$, because a heavy ender misses $`r+q`$ starters; this is excluded. So some starter has $`z=0`$, and $`c\ge r`$. The number of all missing enders is $`c<r+q`$, so no starter is heavy: $`z=0`$ and $`o_s=B`$ for all missed starters.

$`D`$ is the sum of $`\beta`$ over the $`c\ge r`$ missing enders. So some ender $`v`$ at $`t`$ has $`\beta_t<r+2q`$, hence $`y_t=1`$. By Lemma 9 $`|C|=B`$. All starters missed by $`v`$ are at calls $`s`$ of $`C`$, since $`z=0<1`$ excludes $`L`$, and $`o_s=B`$ says that all of $`C`$ is reached from $`s`$. So $`s`$ is the earliest call of $`C`$, the same for all: $`r+q\le\beta_t\le f_s\le k`$. Hence $`r=1`$, $`\beta_t=k`$, $`f_s=k`$. As $`D<D_g=1+2q`$ and every heavy ender is in at least $`q+1`$ pairs, $`c=1`$: $`v`$ is the only missing ender, $`D=k`$, $`\alpha_s=1`$.

Now (6) is tight twice. At $`t`$: $`n-k=A_t\le1+q|\mathrm{Anc}(t)|`$ with equality and $`|\mathrm{Anc}(t)|=g-2`$. At $`s`$: $`n-1=1+q|\mathrm{Desc}(s)|`$ and $`|\mathrm{Desc}(s)|=g-1`$. These two sets are disjoint, and $`(g-2)+(g-1)=m`$. So they are all the calls. Put $`U=\mathrm{Anc}(t)`$ and $`V=\mathrm{Desc}(s)`$.

By Lemma 1 with $`\mathrm{cyc}=0`$, the arrows inside $`U`$ form a tree in which every call but $`t`$ has exactly one arrow to $`U`$: an in-tree with root $`t`$. Each call of $`U`$ has $`k`$ *children*: the calls of $`U`$ that send it an arrow, and its own starters. Each call of $`U`$ sends at most $`q`$ arrows to $`V`$: $`k`$ minus the tree arrow, and for $`t`$, $`k`$ minus the ender $`v`$. Reversed: $`V`$ is an out-tree with root $`s`$. Each call of $`V`$ has $`k`$ children, the calls of $`V`$ to which it sends arrows and its own enders. Each call of $`V`$ other than $`s`$ gets at most $`q`$ arrows from $`U`$, and $`s`$ gets none, since $`f_s=k`$.

A path from a starter in $`U`$ to an ender in $`V`$ uses exactly one arrow from $`U`$ to $`V`$. This arrow goes from a call on the line from the first call of the starter to $`t`$, to a call on the line from $`s`$ to the last call of the ender. We find a starter and an ender without such an arrow. As this ender is not $`v`$, this contradicts that $`v`$ is the only missing ender.

*Descent.* For a call $`a`$ in $`U`$ let $`U_a`$ be the set of calls of $`U`$ with a path to $`a`$, and $`l(a)`$ the line from $`a`$ to $`t`$. For $`b'`$ in $`V`$ let $`V_{b'}`$ be the set of calls of $`V`$ reached from $`b'`$, and $`l(b')`$ the line from $`s`$ to $`b'`$. Keep a pair $`(a,b)`$, $`a\in U`$ and $`b\in V`$ (here $`b`$ is a call, not the number in (1)), with

* (i) no arrow from $`U_a`$ or $`l(a)`$ to $`l(b)`$;
* (ii) no arrow from $`l(a)`$ without $`a`$ to $`V_b`$.

Start with $`a=t`$, $`b=s`$. Let $`(a,b)`$ be given. The call $`a`$ sends at most $`q`$ arrows to $`V`$, and $`b`$ has $`k>q`$ children with disjoint sets $`V_{b'}`$. So some child $`b'`$ of $`b`$ has no arrow from $`a`$ into $`V_{b'}`$.

* If $`b'`$ is an ender at $`b`$, take any starter at a call $`a''`$ of $`U_a`$. The line $`l(a'')`$ lies in the union of $`U_a`$ and $`l(a)`$, and by (i) there is no arrow from there to $`l(b)`$. Done.
* If $`b'`$ is a call, then by (ii) and the choice of $`b'`$ no arrow goes from $`l(a)`$ to $`V_{b'}`$. The call $`b'`$ gets at most $`q`$ arrows from $`U`$, so some child $`a'`$ of $`a`$ has no arrow from $`U_{a'}`$ to $`b'`$.
  * If $`a'`$ is a starter at $`a`$, take any ender at a call of $`V_{b'}`$. Its line lies in the union of $`l(b)`$ and $`V_{b'}`$, so by (i) and the last remark no arrow comes from $`l(a)`$. Done.
  * Otherwise $`(a',b')`$ satisfies (i) and (ii) again.

The trees are finite, so this ends. Case I is impossible.

### Case II: otherwise

Reversing time if necessary, some missed starter at $`s_0`$ has $`o_{s_0}=B+j`$ with $`j\ge1`$. Let $`v`$ at $`t`$ miss it, and put $`x=y_t`$. By (7) $`x\ge1+j\ge2`$, and $`|C|=B-1+x`$. So $`v`$ is heavy.

*Counting $`T_B`$.* By Lemma 9 $`|T_B|\le x`$. Let $`\eta`$ be the number of calls in $`T_B`$ other than $`s_0`$ that are reached from $`s_0`$. If $`\eta\ge1`$, one of the calls in $`T_B`$ receives an arrow, and $`T_B`$ has at most $`kx-1`$ starters. If $`\eta=0`$, then $`|T_B|\le1+|C|-o_{s_0}=x-j`$, and $`T_B`$ has at most $`k(x-1)`$ starters. In both cases there are at most $`kx-1`$. As $`v`$ misses at least $`r+qx`$ starters, and those outside $`T_B`$ are heavy, $`d\ge r-x+1`$.

**II.1: $`c\ge r`$.** If $`x\le r+1`$, then $`D\ge F(r,r-x+1)=r+qx+(r-1)(r+q)+(r-x+1)q=r^2+2rq`$. If $`x>r+1`$, then $`D\ge F(r,0)\ge r+q(r+2)+(r-1)(r+q)=r^2+2rq+q`$. Both contradict $`D<D_g`$.

**II.2: $`c<r`$.** Then no missed starter has $`z=0`$, since it would be missed by $`r`$ heavy enders. So all starters missed by $`v`$ that are not heavy are in $`T_{B+1}`$. By Lemma 9 $`|T_{B+1}|\le x-1`$, and $`d\ge r+qx-k(x-1)=r+q+1-x`$.

*Let $`d\ge r`$.* We have $`F(1,d)=r+qx+d(r+q-1)`$. If $`x\ge q+1`$, this is at least $`r+q(q+1)+r(r+q-1)=r^2+rq+q^2+q>D_g`$. If $`x\le q+1`$, it is at least $`r+qx+(r+q+1-x)(r+q-1)`$, which has slope $`1-r\le0`$ in $`x`$. So it is at least its value at $`x=q+1`$, which is the same number. Contradiction.

*Let $`d<r`$.* Then $`x\ge r+q+1-d\ge q+2`$.

* If $`2r\le q+1`$: $`D\ge F(1,d)\ge r+q(r+q+1-d)+d(r+q-1)\ge r+qr+q^2+q\ge r^2+2rq`$, because $`r(r+q)\le(q+1)(3q+1)/4\le q^2+q`$. Contradiction.
* If $`2r\ge q+2`$: use the process of section 3.2 with $`b=2r`$. Only Lemmas 5, 6 and 7 are used, which hold for all $`J`$, and $`n\ge b+k`$ because $`F=g-2\ge1`$. Here $`b-q-2\ge0`$. The person $`v`$ misses $`\theta=\beta_t\ge r+q(q+2)`$ items. Let $`\theta'`$ be the number of items $`v`$ misses at the end of the process if $`v`$ is still there, and $`\theta'=0`$ if $`v`$ was removed. Missing pairs only disappear, and those of $`v`$ that disappeared were either subtracted in the process or are extra. So $`D\ge D'+\theta-\theta'`$.
  * The process ends because nobody hears the own item. In the proof of Lemma 6 the term of a person $`w`$ is $`\alpha_w+\beta_w\ge2(n'-1)-B'-\sum_{t\ni w}q_t`$. For $`w=v`$ the right side is at most $`b+q`$, while $`\beta_v=\theta'`$. So $`2D'\ge b^2+qb+\max(0,\theta'-b-q)`$, and $`2D\ge b^2+qb+\theta-b-q`$.
  * The process ends with $`n'=b+k`$. Then $`\theta'\le n'-1=b+q`$, and $`2D\ge b^2+qb+2(\theta-b-q)`$.

  As $`\theta-b-q\ge q^2+q-r\ge q^2/2\ge2r(q-r)`$, (1) gives $`D\ge D_g`$. Contradiction. QED

## 6. Conclusion

Let $`m`$ be such that $`m`$ calls cannot complete. As $`2g-1`$ greedy calls complete, $`m\le2g-2`$. The cases $`m<g`$, $`J\ge2`$ (Theorem 1), $`J=1`$ (Theorem 2) and $`J=0`$ (Theorem 3) cover all these $`m`$. So the Main theorem is proved, and the largest total is $`G(n,k,m)`$ of Lemma 3.

**Which m are these?** The least number of calls that completes is $`2g-2`$ if $`g\ge r+2`$ and $`2g-1`$ otherwise (Lebensold 1973; Kleitman and Shearer 1980; the translation into $`g`$ and $`r`$ is ours). So the Main theorem concerns $`m\le2g-3`$ if $`g\ge r+2`$, and $`m\le2g-2`$ if $`g\le r+1`$. Parts of this are proved here on the way:

* $`2g-1`$ calls always complete (Lemma 3).
* $`2g-2\ge g`$ calls complete if and only if $`g\ge r+2`$. "If" is Proposition 11. "Only if": everything is known in at most $`g-1`$ calls, and everybody must end in one of them, so $`n\le k(g-1)`$, that is $`r+2\le g`$.
* $`g\le m\le2g-4`$ calls never complete, because $`D_g>0`$ in Theorem 1; nor do $`m<g`$ calls.

That $`2g-3`$ calls never complete is quoted, not proved in this text. It is proved in [Lean](lean/README.md) (`not_canComplete`), as is the formula for the least number of calls (`canComplete_iff_minCalls`). Nothing above depends on it: Theorem 2 only says what happens if $`D\ge1`$.

## 7. Calls of at most k people

> **Corollary.** Let calls of at most $`k`$ people be allowed, $`2\le k\le n`$, and let $`m`$ be such that $`m`$ calls cannot complete. Then every schedule of $`m`$ calls in which each call has the largest gain among all calls of at most $`k`$ people has the largest total. Each of its calls has exactly $`k`$ people.

*Proof.* Filling a call up to $`k`$ people never loses knowledge, now or later. So the largest total is the same as for calls of exactly $`k`$ people, and completion is not made easier.

Suppose a greedy call has $`c<k`$ people. Let $`U`$ be the union of what they know. If $`c=0`$, the largest gain is 0, so any two people know the same, and the schedule is complete. Let $`c\ge1`$. Let $`p`$ be a person outside the call, who knows the set $`K_p`$. Adding $`p`$ changes the gain by

```math
c\,(|U\cup K_p|-|U|)+(|U\cup K_p|-|K_p|).
```

Both terms are at least 0. The call was greedy, so both are 0, and $`K_p=U`$. This holds for every person outside the call. After the call everybody knows exactly $`U`$. As everybody knows the own item, $`U`$ contains everything, so the schedule is complete. This contradicts the choice of $`m`$.

So every greedy call has exactly $`k`$ people, and the Main theorem applies. QED

The corollary was found by the second referee and checked by the supervising AI session. The first referee found it independently, with the sharper ending used here.
