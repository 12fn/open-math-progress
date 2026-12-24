# Drawing socks until two match: how wrong is the obvious guess?

> **Checking status (23 December 2026): AI-generated, read by two AI referees, no human review.** The first part covers socks and the five conjectures ([proof.md](proof.md)). It was written by an AI agent (Claude). One fresh AI referee (also Claude) followed every step and found no error in the proofs of the five conjectures. A separate AI audit looked for prior work. The speed of convergence (Theorem A7) and one step of the fair-coin version were written by that referee. A second AI referee (also Claude), on another machine, then rederived every proof of this part, these two included, and found no error. That referee also certified Lemmas S5 and S6 with new programs that do not use Arb, but could not rerun our Arb programs.
>
> **Newer part, same day: the worst drawer of shoes for every number of colours** ([shoes-every-n.md](shoes-every-n.md)). It was written by an AI agent (Claude) and read completely by two fresh AI referees (also Claude), the second on our other machine. Their corrections are in. After the second report we changed several of its programs. A third AI referee (also Claude) read those changes and found them correct; the longest computations were rerun only on samples. All these sessions are the same family of model. No human has read any of this page. Nothing here is in Lean.

You pull socks out of a drawer until two of them have the same colour. Which colour will that pair be? You might think the answer is distributed like the colour of two random socks that happen to match. It is not. Richard Arratia and Stephen DeSalvo asked in a paper of 2015 how wrong this shortcut can be, and left five conjectures.

**The error is always below 0.18320006… for socks, and below 0.19980867… for left and right shoes drawn in turn, and no smaller numbers will do. This proves all five conjectures of the paper.** The worst drawer with a given number of colours always has one special colour and all others equally common, for socks and for shoes. The sharp results for shoes need a computer, those for socks do not.

"Error" is total variation distance: for any set of colours, the two chances differ by less than 18.33 percentage points (for shoes, 19.99).

**Links:** [proofs](proof.md) · [the worst drawer of shoes](shoes-every-n.md) · [prior work and credit](PRIOR_WORK.md) · [open questions](CONJECTURES.md) · referee reports: [older part](audit-opus/AUDIT.md), [shoes 1](audit-every-n-1/AUDIT.md), [shoes 2](audit-every-n-2/AUDIT.md), [shoes 3, program changes](audit-every-n-3/AUDIT.md)

## In plain words

Compare two ways to get a pair of socks from a very large drawer.

* **Method 1, the shortcut.** Draw two socks. If they do not match, throw them back and start again.
* **Method 2.** Draw one sock after another and keep them all. Stop when some colour appears for the second time.

Method 2 is much faster, because old socks stay in play. But it changes the odds. Rare colours get more chances to find a partner while you wait, so common colours win less often than under Method 1.

**An example.** Ten colours. Red has a share of 37 percent, the nine others 7 percent each.

| | Chance that the pair is red |
|---|---|
| Method 1, two random socks that match | 75.6 percent |
| Method 2, first repeated colour | 62.8 percent |
| Method 2 with left and right shoes drawn in turn | 63.5 percent |

The shortcut is off by 12.8 percentage points for socks. With only two colours, three white socks to one black, the chance of a white pair is 9/10 against 27/32. That example is from the paper.

**Which drawers are worst?** One special colour, and all other colours equally common. Take socks first. For $`n+1`$ colours there is exactly one worst share $`x_n`$ for the special colour, and no other drawer with $`n+1`$ colours is as bad, up to the names of the colours. This holds for every $`n`$.

| Colours | Worst share of the special colour | Method 1 | Method 2 | Error |
|---|---|---|---|---|
| 2 | 0.69666 | 0.84063 | 0.77978 | 0.06085 |
| 3 | 0.58201 | 0.79498 | 0.71069 | 0.08429 |
| 10 | 0.35650 | 0.73421 | 0.60569 | 0.12852 |
| 100 | 0.13450 | 0.70507 | 0.53985 | 0.16523 |
| 1,000 | 0.04597 | 0.69876 | 0.52135 | 0.17741 |
| 10,000 | 0.01494 | 0.69702 | 0.51566 | 0.18136 |
| limit | 0 | 0.69625 | 0.51305 | 0.18320 |

The numbers for 2 to 10 colours are in the paper, where these drawers were conjectured to be the worst. All entries are rounded. They come from [example.py](checks/example.py), except the limit row, which is formula (20) of the paper at its maximum.

**The same holds for left and right shoes drawn in turn.** For every number of colours the worst drawer has one special colour and all others equally common, and no other kind of drawer is as bad ([Theorem 1](shoes-every-n.md#1-statement)). One thing is weaker than for socks: we have not proved that there is only one worst share.

| Colours, shoes | Worst share of the special colour | Method 1 | Method 2 | Error |
|---|---|---|---|---|
| 2 | 0.68832 | 0.82985 | 0.79119 | 0.03866 |
| 3 | 0.56604 | 0.77287 | 0.70588 | 0.06698 |
| 10 | 0.34812 | 0.71963 | 0.59734 | 0.12229 |
| 100 | 0.13489 | 0.70647 | 0.53375 | 0.17271 |
| 1,000 | 0.04692 | 0.70770 | 0.51686 | 0.19085 |

These are computed numbers, not theorems. They come from [shoe_table.py](checks-every-n/shoe_table.py), which follows the draws one by one, and are rounded.

**How fast does the worst error climb?** It grows with every added colour. For socks the distance to the limit shrinks like $`0.18491/\sqrt n`$ (Theorem A7), for shoes like $`0.29013/\sqrt n`$ ([Theorem 3](shoes-every-n.md#8-the-speed-theorem-3)). So a drawer of socks with 10,000 colours is still about 0.0018 below the limit.

## Exact statements

**Model.** Draws are independent. A sock has colour $`i`$ with chance $`p_i`$, and the set of colours is finite or countable. $`X`$ is the colour from Method 1, so $`P(X=i)=p_i^2/\sum_jp_j^2`$. $`Y`$ is the colour from Method 2, and

```math
D(p)=d_{TV}(X,Y)=\max_S\,\big[P(X\in S)-P(Y\in S)\big],\qquad l_0=\sup_pD(p).
```

For $`n>0`$ and $`1/(n+1)\le x<1`$ let $`p(n,x)=(x,\frac{1-x}n,\ldots,\frac{1-x}n)`$, a distribution on $`n+1`$ colours.

**Shoes.** At times 1, 3, 5, … one left shoe is drawn, at times 2, 4, 6, … one right shoe, all with the same colour law $`p`$. $`Y`$ is the colour of the first left-right match, and $`D(p,p)=d_{TV}(X,Y)`$. The paper also defines an explicit function $`l(a,a)`$, written out in [part B of the proof](proof.md#part-b-shoes).

**The five conjectures** of [arXiv:1211.6486v2](https://arxiv.org/abs/1211.6486v2). Numbers 1 to 3 are quoted, 4 and 5 are given in symbols:

1. "The constant defined by (15) is strictly less than 1, i.e., $`l_0<1`$."
2. "For every nonnegative integer $`n`$, among all probability distributions on $`n+1`$ colors, the maximum value of $`D(p)`$ is achieved by a distribution of the form $`p(n,x_n)`$."
3. "For every nonnegative integer $`n`$, among all probability distributions on $`n+1`$ colors, the maximum value of $`D(p)`$ is achieved uniquely by $`p(n,x_n)`$, where $`x_n=\mathrm{argmax}_x\,D(p(n,x))`$."
4. $`\sup_pD(p,p)<1`$.
5. $`\sup_pD(p,p)=\max_al(a,a)=0.199808674053`$. (The paper writes a dotted equals sign before the number.)

"Uniquely" is up to the names of the colours. For $`n=0`$ there is only one colour and nothing to prove.

**All five are true**, with more detail than asked:

* $`l_0=0.183200062408710606\ldots`$, and $`D(p)<l_0`$ for every $`p`$. The paper gives this number, computed to 16 digits, as what Conjecture 2 would imply.
* $`\sup_pD(p,p)=0.199808674053132294\ldots`$, and it is never reached.
* If $`D_n`$ is the largest error with $`n+1`$ colours of socks, then $`D_n`$ increases strictly and $`\sqrt n\,(l_0-D_n)\to0.184909205667\ldots`$

**Shoes with $`n+1`$ colours.** Let $`M_n`$ be the largest value of $`D(p,p)`$ over all distributions on $`n+1`$ colours, $`n\ge1`$, for shoes drawn in turn with the same law on both sides.

* $`M_n`$ is attained, and only by drawers $`p(n,x)`$ with $`1/(n+1)<x<1`$, up to the names of the colours.
* $`M_1<M_2<M_3<\cdots`$, and $`\sqrt n\,(l^*-M_n)\to0.290127165636\ldots`$ with $`l^*=0.199808674\ldots`$

This is the analogue for shoes of Conjecture 2. It is not a conjecture of the paper, which says: "we do not have evidence for the analog of Conjecture 2" (Section 9.2).

## Which part needs a computer

| Conjecture | Proof | Computer |
|---|---|---|
| 1, with the sharp constant | by hand (Theorem A5) | only for the decimals |
| 2, every $`n`$ | by hand (Theorem A4) | no |
| 3, every $`n`$ | by hand (Theorem A6) | no |
| 4 alone, with the weak bound 161/162 | by hand (Section B4) | no |
| 5, which also gives the sharp form of 4 | by hand, apart from one inequality in two variables | yes, two certified computations (Lemmas S5 and S6) |
| 5 again, by a second route ([Section 10](shoes-every-n.md#10-the-second-question-theorem-4)) | by hand, apart from inequalities in one variable | yes, a much shorter one: 102 boxes in our first program |

| Shoes with $`n+1`$ colours | Proof | Computer |
|---|---|---|
| $`n\le3000`$ | by hand, apart from inequalities for each $`n`$ | yes, one $`n`$ at a time |
| $`n>3000`$ | by hand, apart from a few inequalities that hold for all large $`n`$ at once | yes, a few certified computations; the step "no colour has weight 0" goes one $`n`$ at a time up to 10,100 |
| The speed | by hand | for the digits, and to know that the limit function has one maximum |

## Why it works

**Two clocks.** Let the socks arrive at random times, like calls at a switchboard. Then every colour has its own independent clock, which rings when its second sock arrives. Method 2 picks the colour whose clock rings first.

Now split the colours into a set $`S`$ and the rest, and look at a race between two clocks: the earliest ring in $`S`$ against the earliest ring outside. Method 1 depends only on the sum of $`p_i^2`$ inside $`S`$ and the sum outside. So fix these two sums and ask how slow the clock of $`S`$ can be, and how fast the other.

The answer comes from one convex function. The logarithm of the chance that a colour has not rung yet is convex in $`p_i^2`$. So $`S`$ is slowest when it is a single colour, and the rest is fastest when all its colours are equal. That is the drawer $`p(n,x)`$. The $`p_i`$ must add up to 1, but this costs nothing: speeding up all clocks together does not change who wins.

**Shoes in turn are harder**, because the clocks are no longer independent. A merging lemma and a known inequality of Sidorenko type take their place. What is left for Conjecture 5 is an explicit inequality. That is the part done by computer.

**The worst drawer of shoes** for a given number of colours takes three more steps. First, the set $`S`$ must be a single colour: with two, the error would be too small. Second, two unequal ordinary colours could be moved a little, together or apart, and one of the moves would raise the error. Third, a colour with share 0 is a waste: giving it a little weight raises the error.

**A fair coin for left or right.** If each draw is a left or a right shoe with chance 1/2, the clocks are independent again. Then the worst drawers have the form $`p(n,x)`$ for every $`n`$, and the limit is the same 0.19980867…, all by hand. The fair-coin version is our addition. It is not a conjecture of the paper.

## Credit

* **The conjectures.** Conjectures 1 to 5 are due to Richard Arratia and Stephen DeSalvo, "On the Random Sampling of Pairs, with Pedestrian Examples", *Adv. Appl. Probab.* 47 (2015), 292–305, [doi:10.1239/aap/1427814592](https://doi.org/10.1239/aap/1427814592), [arXiv:1211.6486v2](https://arxiv.org/abs/1211.6486v2).
* **Also theirs:** Conjectures 2 and 3 for two and three colours, the limit formulas for socks and (with a sketched proof) for shoes, the random arrival times, the table for 2 to 10 colours, and the remark that Conjecture 2 would give $`l_0=0.18320006\ldots`$
* **The fair coin.** The version in which a fair coin picks left or right is our addition. Poisson embedding is a standard tool for repeats with unequal probabilities; see M. Camarri and J. Pitman, *Electron. J. Probab.* 5 (2000), [doi:10.1214/ejp.v5-58](https://doi.org/10.1214/ejp.v5-58) (we read only the abstract).
* **The first referee**, an AI, contributed Theorem A7 and one step of the fair-coin proof. The two AI referees of the shoe part contributed corrections and programs.

We found no earlier proof of these conjectures as of 23 December 2026. For the newer part on shoes we made no separate search; the older one covers the same paper. Some of the birthday-problem literature was seen only by title or abstract. Details are in [PRIOR_WORK.md](PRIOR_WORK.md).

## How far to trust it

| Claim | What supports it | Weak point |
|---|---|---|
| Conjectures 1, 2, 3 | Proof by hand, read by two AI referees. Tested on 242,098 pairs of a drawer and a set of colours without a violation. | No human has read it. |
| Conjecture 4 | Two proofs, one by hand with the bound 161/162. | The same. |
| Conjecture 5 | Proof by hand plus two computations, each certified by two programs here, one of them written by the referee, and by a third program of the second referee. | Both programs here for Lemma S6 use the same library for exact error bounds (Arb); the third does not. All three compare a sum with an integral by the same estimate, and rely on an expansion done by hand (the referee's program only where $`t>6`$). Both referees rederived these steps. |
| Conjecture 5, second route | A separate proof ([Theorem 4](shoes-every-n.md#10-the-second-question-theorem-4)) with a short computation, certified by two programs that share no code. | The same author wrote both programs. The second referee reran only the second one. |
| The worst drawer of shoes for every $`n`$ | Proof by hand plus long computations. Each was certified by two programs that share no code. The second referee reran the full computations for one special colour and for equal ordinary colours, and covered the step "no colour has weight 0" with a program of its own. | Two second programs first covered too little; this is repaired. One author wrote most of the programs. The last changes to them were read by a third AI referee, who reran the longest ones only on samples ([list](shoes-every-n.md#9-the-computations)). |
| The speed for shoes | Proof by hand; the constant by ball arithmetic. | The second referee recomputed the constant in floating point only. |
| Theorem A7 and the fair-coin version | Proof by hand, and [tests](checks/second_reading.py) written for this page. | No human has read it. |

## Limits

* Draws are independent, as from a huge drawer or with replacement. A small real drawer, drawn without replacement, is a different problem.
* For shoes, left and right must have the same colour law. The paper sketches why the error can come arbitrarily close to 1 if the two laws differ.
* **Still open:** whether the worst share $`x`$ is unique for shoes, and a proof of the shoe results, Conjecture 5 included, without a computer. See [CONJECTURES.md](CONJECTURES.md).
* We read the arXiv version, not the journal text. The numbering there may differ.

## Running the checks

Run `bash verify.sh` from this folder. It takes about five minutes and does not run the complete computations for shoes. `bash verify.sh full` adds the long searches for a counterexample and the long computations for shoes, and takes about half an hour. Python 3 is enough for the worked example. The other programs need `mpmath`, `numpy`, `scipy` and `python-flint` (which contains Arb), and several need `g++`. The script says what it skips; it then ends with "PASSED WHAT WAS RUN" and still returns exit code 0. Without `python-flint` the computer part of Conjecture 5 is not fully checked. To choose another Python, set `PYTHON`.

| Program | What it checks |
|---|---|
| [example.py](checks/example.py) | The tables and examples on this page, draw by draw. |
| [constants.py](checks/constants.py) | Both constants, with certified error bounds. |
| [shoes_boxes.py](checks/shoes_boxes.py) | **Lemma S5**, used in the proof of Conjecture 5. The limit 0.1965 in place of 0.1998 must be rejected. |
| [shoes_small_eps.py](checks/shoes_small_eps.py) | **Lemma S6**, used in the proof of Conjecture 5. A limit lowered by 0.001 must be rejected. |
| [ref_s5b.cpp](audit-opus/ref_s5b.cpp), [ref_s6b.py](audit-opus/ref_s6b.py) | The referee's own programs for Lemmas S5 and S6. |
| [check_socks.py](checks/check_socks.py), [check_shoes.py](checks/check_shoes.py), [check_lemmas.py](checks/check_lemmas.py) | Tests of the statements and lemmas on random drawers. No proof uses them. |
| [second_reading.py](checks/second_reading.py) | Tests of Theorem A7 and the fair-coin version. Three altered statements must be rejected. |
| [shoe_table.py](checks-every-n/shoe_table.py) | The table for shoes on this page. |
| [checks-every-n](checks-every-n) | The programs for shoes with every number of colours. The [list](shoes-every-n.md#9-the-computations) says which claim each one certifies. |
| [myZ.cpp](audit-every-n-2/myZ.cpp), [exact.py](audit-every-n-2/exact.py), [ref_fixed.cpp](audit-every-n-2/ref_fixed.cpp) | Programs of the second referee of the shoe part. |
| other `ref_*.py` in [audit-opus](audit-opus) | The referee's tests. The second referee added the lines that make them stop at a wrong value. `ref_socks.py` and `ref_shoes.py` run only with `full`. |
