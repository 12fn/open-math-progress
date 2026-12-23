# If every station tunes its own controller, is there only one stable outcome?

> **Checking status (23 December 2026): AI-generated, read by two AI referees, no human review.** An AI agent (Anthropic Claude) wrote the first proof. One fresh AI referee (also Claude) read it, found it correct, and wrote a shorter proof that replaces it. The proof on this page is that referee's. The supervising AI session read it once by hand and found no gap ([what that reading covered](audit-opus/SECOND-READING.md)). A separate AI audit looked for prior work. A second AI referee (also Claude) re-checked the page on our other machine on 23 December 2026, with separate programs. It confirmed the theorem and the proof, corrected what we said about the route suggested in the paper, and answered two of our open questions. That check had no network access, so it did not compare the quotations with the paper. Its report is not in this folder. Nothing here is in Lean.

**Each station tunes its own constant feedback gain to minimise its own cost, and there is exactly one stable outcome.** "Stable" means that no station can lower its cost by changing its own gain alone, a *Nash equilibrium*. This holds for every symmetric negative definite system, any number of stations and any control penalties. It proves Conjecture 1 of Yan Jiang, Wenqi Cui, Baosen Zhang and Jorge Cortés (2023), who asked for it when the system is also strictly diagonally dominant.

This is a short result. Once a certain function is written down, the proof takes half a page.

**Links:** [proof](proof.md) · [prior work and credit](PRIOR_WORK.md) · [open questions](CONJECTURES.md) · [referee report](audit-opus/AUDIT.md) · [second reading](audit-opus/SECOND-READING.md)

## In plain words

Think of a small power grid with many stations. A disturbance at one station spreads to its neighbours and dies out by itself, but slowly. Every station can push back with a force proportional to its *own* deviation. The factor is its *gain*. A high gain calms things down quickly but costs effort.

Each station picks the gain that is best for itself, given what the others do. When one changes its gain, the best choice for the others changes too. So it is not clear where this ends. Could there be two different settings, both stable, and the starting point decides which one we get?

No. The reason is a single landscape shared by all stations. Whenever a station lowers its own cost, it also goes downhill in this common landscape. In the region that matters the landscape is a bowl. A bowl has one lowest point, and this is the only stable outcome.

**A small example.** Two stations are coupled by

```math
A=\begin{pmatrix}-2&1\\1&-2\end{pmatrix},
```

both have control penalty $`3/13`$, and both may choose any gain from 0 to 2. The only stable outcome is that both choose gain exactly 1. Each then has cost $`3/13\approx0.231`$. Without any control the cost would be $`1/3`$. If one station keeps gain 1 and the other moves to $`1/2`$ or to $`3/2`$, the cost of the one that moves rises, to $`165/676\approx0.244`$ or $`237/988\approx0.240`$.

## Exact statement

**The game.** There are $`n`$ players. The state follows $`x'=Ax+u`$, where $`A`$ is a real symmetric negative definite $`n\times n`$ matrix. Player $`i`$ sees only $`x_i`$ and uses $`u_i=-k_ix_i`$ with a constant gain $`k_i\in[0,\overline K_i]`$, where $`\overline K_i>0`$. The cost of player $`i`$ is

```math
J_i(k)=\mathrm{E}\int_0^\infty\bigl(x_i^2+\rho_iu_i^2\bigr)\,dt,\qquad \rho_i\ge0,
```

where the random starting state has $`\mathrm{E}[x(0)x(0)^T]=I`$. An equilibrium is a choice of gains in which each $`k_i`$ minimises $`J_i`$ over $`[0,\overline K_i]`$ while the other gains stay fixed.

**Theorem.** This game of constant decentralized gains has exactly one equilibrium. With $`K=\mathrm{diag}(k_1,\ldots,k_n)`$, it is the unique minimiser of

```math
\Phi(k)=\sum_{i=1}^n\log(1+\rho_ik_i^2)-\log\det(K-A)
```

over the box of all $`k`$ with $`0\le k_i\le b_i`$. Here $`b_i=\min(\overline K_i,\rho_i^{-1/2})`$, and $`b_i=\overline K_i`$ if $`\rho_i=0`$.

**The conjecture** is on p. 7 of the [arXiv version](https://arxiv.org/abs/2305.09002):

> If A is symmetric strictly diagonally dominant with negative diagonal entries, then the n-player noncooperative game has a unique Nash equilibrium.

Such a matrix is negative definite, so the theorem covers it. The paper itself proves that an equilibrium exists (Theorem 1), and uniqueness for two players without control penalties.

## Why it works

The logarithm of $`2J_i`$ equals $`\Phi`$ plus a term that does not depend on $`k_i`$. So each player, looking only at its own cost, in fact minimises the same function $`\Phi`$. Games of this kind are called potential games. No player ever wants a gain above $`\rho_i^{-1/2}`$, and below that value $`\Phi`$ is strictly convex. The full argument is in [proof.md](proof.md).

**Scope.** The paper suggests a different route: a condition of Rosen, called (15) there, that would imply uniqueness. The authors report that it always held in their numerical tests under strict diagonal dominance. With nonzero control penalties this is not always so. For the matrix $`A`$ above, penalties $`(1000,0)`$ and gains $`(5,0)`$, a determinant that would have to be positive is $`-200023105/4826809`$. The gain 5 is far above what this player would ever choose. If only gains up to $`\rho_i^{-1/2}`$ are allowed, (15) does hold for two players under strict diagonal dominance, but it can still fail for six. So (15) alone does not prove the conjecture. Details are in [proof.md, section 3](proof.md#3-rosens-condition).

## Credit

* **The game, the cost formula, existence and the conjecture:** Yan Jiang, Wenqi Cui, Baosen Zhang and Jorge Cortés, [*Equilibria of Fully Decentralized Learning in Networked Systems*](https://proceedings.mlr.press/v211/jiang23a.html), 5th Annual Learning for Dynamics and Control Conference, PMLR 211 (2023), 333–345, [arXiv:2305.09002](https://arxiv.org/abs/2305.09002).
* Potential games and the convexity of $`-\log\det`$ are standard tools.
* An AI agent (Claude) wrote the first proof, and an AI referee (Claude) the proof shown here. See the status note at the top.

We found no earlier proof, but the search was limited, and we do not claim to be first. See [PRIOR_WORK.md](PRIOR_WORK.md).

## Limits

* **Constant decentralized gains only.** Nothing is said about controllers that use the state of other stations, that have a memory or that are nonlinear.
* **Equal, unrelated disturbances.** The starting state has $`\mathrm{E}[x(0)x(0)^T]=I`$, as in the paper. We did not examine other starting distributions.
* **One outcome is not the best outcome.** The equilibrium need not minimise the total cost.
* **Nothing is said about how to get there.** Whether a learning rule reaches the equilibrium, and how fast, is a separate question. [CONJECTURES.md](CONJECTURES.md) has a short argument for small steps.
* If $`A`$ is symmetric but not negative definite, there can be several equilibria. [CONJECTURES.md](CONJECTURES.md) has two examples with three.

## Running the checks

From this folder, run `bash verify.sh`. It needs Python 3 with its standard library and takes a few seconds. The programs and the small example were made when this page was put together. The first referee has not read them, the second has.

| Command | What it checks |
|---|---|
| `python3 checks/exact.py` | In exact fractions: the example above, the determinant in the Scope paragraph, the link between costs and $`\Phi`$ in 200 random games, the six-player example of proof.md, section 3, and the equilibria in both examples for the indefinite matrix. |
| `python3 checks/random_games.py` | In floating point, as an illustration: 150 random games with 2 to 5 players, eight starting points each, always the same equilibrium. |

Two altered statements are also tested and must be rejected: that Rosen's condition always holds, and that $`\Phi`$ is convex on the whole gain box.
