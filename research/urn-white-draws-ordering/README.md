# Which urn shows more white balls?

**In plain English.** An urn holds red and white balls. You draw a ball, note its colour, and then decide by a biased coin whether it goes back. A red ball is **kept out** with probability r, a white ball with probability w. You repeat this n times. How many white balls do you see?

It should help if red balls tend to stay out and white balls tend to go back. Then the urn becomes whiter. So the average number of white draws should be smallest when all white balls are kept out and all red ones go back (r = 0, w = 1), and largest in the opposite case. Burden and coauthors conjectured this in 2024. They could prove it only under the condition that one more white ball in the urn always raises the average. **We prove both statements, by a classical method.** More is true: not only the average is ordered, but the whole distribution.

**An example you can check by hand.** Two red and two white balls, two draws. The first ball is white with probability 1/2.

- *First ball white.* If it is kept out, 1 white and 2 red balls are left, and the second is white with probability 1/3. If it goes back, with probability 1/2. Together 1/2 − w/6.
- *First ball red.* If it is kept out, the second ball is **red** with probability 1/3, otherwise with probability 1/2. Together 1/2 − r/6.

| | probability |
|---|---|
| two white balls | 1/4 − w/12 |
| at least one white ball | 3/4 + r/12 |
| **average number of white balls** | **1 + (r − w)/12** |

So the average goes from 11/12 at (r, w) = (0, 1) to 13/12 at (1, 0). Also each of the two probabilities can only go up when r goes up or w goes down. That is the stronger statement. Note that one of them depends only on w and the other only on r.

**Why it is not obvious.** Compare two urns with different r and w draw by draw. After a few draws their contents can differ, and the urn with more white draws may now have fewer white balls left. So the later draws may favour the other urn.

**The idea of the proof.** Give every ball its own clock, which rings at a random time without memory. A ball is drawn when its clock rings. If the ball goes back, its clock starts again. If it stays out, its clock is stopped. Then the order of the colours is just as in the urn. But now **the white clocks and the red clocks know nothing of each other**. If white balls are put back more often, there are more white clocks, and every white ring comes earlier. The red rings are not affected. So at each stage at least as many white balls have been drawn.

**This is a small result.**

1. **The method is not ours.** It is Herman Rubin's exponential embedding, published by Davis in 1990. Athreya and Karlin used a related one in 1968. With it the proof takes a few lines, and an expert on urns would call it an exercise.
2. **The conjectures and the missing step are the authors'. The model goes back to Engbers and Hammett.** The authors also proved the missing step for r = 0, w = 1.
3. **One of their conjectures stays open:** that the numbers c(n, n, n) defined below decrease. We only prove the value of their limit, which the authors had already found by a heuristic argument. **The limit may well have been proved before us** (see the audit note below).
4. **Status:** see the next two notes.

> **Checking status (22 December 2026):** hand proofs, with programs as a check. **Nothing is checked in Lean.** One AI referee (Anthropic's Claude) checked the notes on which this page is based with its own programs. They contained an elementary proof for the averages, and the limit. The referee found no error, and supplied the shorter and more general form of the elementary proof that is given here as the second proof. The main proof, by clocks, was written after that. A second AI referee, also Claude, then read this page and PROOF.md, with the main proof, and tested the statements with other programs. It found no error in the proofs. It asked for one correction of credit and for clearer wording, which are included here. The programs in `audit/` are by the first referee. **There has been no peer review, and no human expert has checked this page.**

> **Prior-work audit (22 December 2026):** a separate AI audit looked for earlier answers, and pointed out that the classical embedding gives the result. **We found no earlier proof** of the conjecture. For **the limit in Conjecture 4.1** there seems to be an earlier argument. The project cmu-l3/reuF2F has a formal statement of that conjecture without a proof (a [Lean file](https://github.com/cmu-l3/reuF2F/blob/main/lean/reuF2F/burden2024selecting.lean), released in October 2026). Its comment says that an online argument of November 2025 treats the limit, but not the monotonicity. It gives no link, and we could not find that argument. So we do not claim the limit as new. The file does not mention Conjecture 5.3. Two searches of GitHub code showed nothing else, but such a search does not cover everything. The paper is recent, and the authors may have a proof that we do not know of.

## The source

J. Burden, C. Chakraborty, Q. Fang, L. Lin, N. Malibari, S. Matoush, I. Milbank, Z. Parekh, M. Prado, R. Ren, Q. Rong, M. Sánchez Garza, E. Sun, E. Treviño and D. Yamada, [*Selecting balls from urns with partial replacement rules*](https://journals.calstate.edu/pump/article/download/4251/3756/13788), The PUMP Journal of Undergraduate Research 7 (2024), 285–298. On p. 296 they write, symbols retypeset:

> **Conjecture 5.3** Let R, W, and n be positive integers such that $`2\le n\le\min\{R,W\}`$. Then, for any $`r,w\in[0,1]`$, we have
> $`\mathbb E_{0,1}(n,R,W)\le\mathbb E_{r,w}(n,R,W)\le\mathbb E_{1,0}(n,R,W).`$
>
> We can prove the conjecture if we were able to prove
> $`\mathbb E_{r,w}(n-1,R,W-1)<\mathbb E_{r,w}(n-1,R,W),\qquad(28)`$
> which would be a generalization of Lemma 2.1 to the super-preferential distribution. Our proof assuming (28) is long and intricate, so for brevity we will exclude it from the paper.

Here R and W are the numbers of red and white balls, and $`\mathbb E_{r,w}(n,R,W)`$ is the average number of white balls in n draws. On p. 293 they state, for the case r = 0, w = 1 and $`c(n,n,n)=\mathbb E_{0,1}(n,n,n)/(n/2)`$:

> **Conjecture 4.1** The function c(n, n, n) is decreasing and $`\lim_{n\to\infty}c(n,n,n)=2-2e^{-W(1)}`$, where W is the Lambert's W function.

**What stands.** We found no error in the paper. Both conjectures are supported, the second one only in part.

## The result

Let $`X_n`$ be the number of white balls in the first n draws.

**Theorem 1.** For every n and every k, the probability of at least k white balls in n draws

- does not go down if r goes up,
- does not go down if w goes down,
- does not go down if the urn starts with more white or with fewer red balls.

This holds for all R, W ≥ 0 and all r, w from 0 to 1. (If the urn runs empty, there are no more draws. This cannot happen before draw n if n ≤ R + W.)

**Theorem 2.** For $`n\le R+W`$ and $`R,W\ge1`$ the average number of white draws goes strictly up with the number of white balls. For $`n\ge2`$ it also goes strictly up with r and strictly down with w.

Consequences:

1. **Conjecture 5.3 is true,** for all $`n\le R+W`$ and not only up to min(R, W). For $`n\ge2`$ there is equality only if (r, w) is itself the corner (0, 1) or (1, 0).
2. **Inequality (28) is true.**
3. **Conjecture 4.1, the limit:** $`c(n,n,n)\to2-2e^{-W(1)}=0.865713\ldots`$. So no larger number can be a lower bound for all c(n, R, W). **That c(n, n, n) decreases is not proved.** Therefore we also cannot say that this number is the best lower bound.
4. With Theorem 5.1 of the source, which says that the average is nW/(R + W) if r = w: the average is at least nW/(R + W) if r ≥ w, and at most that if r ≤ w.

The proofs are in [PROOF.md](PROOF.md). Its Section 6 has a **second proof** for the averages, which uses only the authors' recurrence. The key is the pair of bounds, for n ≤ R + W,

```math
w\cdot\bigl(E(n,R,W+1)-E(n,R,W)\bigr)\le1,\qquad r\cdot\bigl(E(n,R,W)-E(n,R+1,W)\bigr)\le1 .
```

**The authors' own table shows the idea.** In their Table 2 (p. 296), with seven pairs (r, w), the three rows with r = 0.5 have the same probability of no white ball, and the three rows with w = 0.5 have the same probability of only white balls. With the clocks this is clear: until the first white draw only the red side can change, and the other way round.

## What is ours and what is not

**Not ours:**

- **Burden and coauthors (2024):** the model in the form used here (r and w are the probabilities of keeping a ball out), both conjectures, and the reduction to (28), whose proof they mention but do not print. **Lemma 2.1** gives (28) for r = 0, w = 1, in a sharper form. Also the case r = w (Theorem 5.1), the lower bound c > 4/5 (Theorem 1.1), and the value of the limit with the heuristic (Section 4.1).
- **J. Engbers and A. Hammett,** *To replace or not to replace – that is the question*, College Math. J. 51 (2020), 117–123: the urn with r = 0, w = 1 and bounds for it. According to the source they also have the version with two probabilities, written there as probabilities of putting a ball back, and ask for its distribution and its average. The source credits them with the comparison to drawing with replacement, $`\mathbb E_{0,1}\le nW/(R+W)`$, which is a special case of the order proved here.
- **The method:** Herman Rubin, published in B. Davis, [*Reinforced random walk*](https://doi.org/10.1007/BF01197845), Probab. Theory Related Fields 84 (1990), 203–229; and K. Athreya and S. Karlin, [Ann. Math. Statist. 39 (1968), 1801–1817](https://doi.org/10.1214/aoms/1177698013). See R. Pemantle's [survey](https://arxiv.org/abs/math/0610076), pp. 8–9 and p. 23. M. Kuba and A. Panholzer use it for urns that lose balls ([arXiv:1110.2425](https://arxiv.org/abs/1110.2425), p. 9).

**Ours, as far as the audit found:** the remark that this method settles the conjecture and orders the whole distribution, the details on strict inequality, and the second proof. The proof of the limit in PROOF.md is written by us, but we do not claim that it is the first.

**Related.** P. Donnelly and W. Whitt (J. Appl. Probab. 26 (1989), 477–489) order absorption times in urns. C. Lefèvre and P. Picard (Adv. Appl. Probab. 25 (1993), 63–81) compare sampling procedures by the number of individuals not sampled. We know both only from short summaries, which do not state the result above.

## What stays open

- **Does c(n, n, n) decrease?** The programs here find it for n up to 300, and the referee's program for n up to 1200 (exactly up to 60). If it does, then $`2-2e^{-W(1)}`$ is the best lower bound for c(n, R, W), as the authors expect.

## Check it yourself

```sh
sh check.sh        # about two seconds, needs only Python 3.9
sh check.sh all    # also the referee's programs, needs NumPy
```

| Program | What it does |
|---|---|
| [verify.py](verify.py) | Exact distributions from the urn itself. The example, all seven rows of Table 2, Theorems 1 and 2, the bounds of the second proof, and Conjecture 5.3 with (28) in the authors' range. Also numerical values of c(n, n, n) ([verify.out](verify.out)) |
| [clocks.py](clocks.py) | Tests the embedding: the probabilities from the clocks are computed exactly by integration and compared with the urn. Then 20,000 random pairs of urns driven by the same random numbers ([clocks.out](clocks.out)) |
| [audit/ref_urn.py](audit/ref_urn.py) (by the referee) | The original notes: 5000 cases, strictness, c(n, n, n) ([audit/ref_urn.out](audit/ref_urn.out)) |
| [audit/ref_urn_ext.py](audit/ref_urn_ext.py) (by the referee) | The second proof for n ≤ R + W: 15,325 cases ([audit/ref_urn_ext.out](audit/ref_urn_ext.out)) |
| [audit/ref_urn_strict.py](audit/ref_urn_strict.py) (by the referee) | Where equality occurs ([audit/ref_urn_strict.out](audit/ref_urn_strict.out)). `ref_urn_core.py` is a helper |

The programs test finitely many cases. The statements for all n rest on the proofs.

**Referee fixes applied.** The variance bound in the proof of the limit, the warning about the best lower bound, the strict inequalities, and the second proof in the referee's form. From the second referee: the credit to Engbers and Hammett for the two probabilities, and small corrections of wording.

## Not checked

- We did not read the papers of Engbers and Hammett, Davis, or Athreya and Karlin. The first is cited from the source, the other two from Pemantle's survey.
- We did not check the proofs of the theorems of the source. Only consequence 4, Corollary 5 in PROOF.md and the remarks on the best lower bound use them.
- The audit covers what was public and findable on 22 December 2026. Recent or unindexed work may be missing.

## Use of AI

An AI system (OpenAI's GPT-6.3 Astra) searched journals for open questions and found this paper. That run was interrupted when it reached a usage limit, before it had written a proof or a program on this topic. All proofs, programs, the refereeing, the audit and this text are by Claude models (Anthropic), in separate sessions. The idea to use the embedding came from the audit. The work was directed by Finnegan Norris. Please cite Burden and coauthors for the conjectures, and Rubin, Davis, Athreya and Karlin for the method.
