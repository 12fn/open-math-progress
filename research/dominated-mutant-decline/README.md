# Does adding one resident make a mutant less likely to take over?

> **AI-generated, read by two AI referees, no human review.** The [referee](audit-opus/AUDIT.md) checked the [single-mutant proof](proof.md) and the Lean file. The corrections to scope and credit have been applied. The referee has not read the revised page. The [extensions](fixed-counts.md) were written by an AI referee and checked by one more AI session. **Re-checked on our other machine by a separate AI session** (also Claude): it derived every step again, including the extensions, and compared 61,240 cases in exact arithmetic with its own programs. It found no error and asked for one extra program check, which has been added. It had no network, so it did not compare the page with the 2022 paper or check the prior work.

**Yes, if the mutant earns no more than the resident against either type of opponent.** Its chance of taking over falls strictly every time we add one resident, even if payoffs tie. This extends the two published sufficient conditions of Diogo L. Pires and Mark Broom (2022) for the birth–death Moran process. Reversing the order of birth and death can reverse the answer.

[Proof](proof.md) · [Other starting counts and update rules](fixed-counts.md) · [Prior work](PRIOR_WORK.md) · [Open question](CONJECTURES.md) · [Lean proof guide](lean/faithfulness.md) · [Referee report](audit-opus/AUDIT.md)

## In plain words

Start with one mutant among a group of residents. Everyone plays a game with everyone else. A player with higher average earnings is more likely to reproduce. A copy of the chosen parent replaces one individual picked at random. Repeat until everyone is of one type. The chance that the mutant's descendants take over is its *fixation probability*.

A mutant is *dominated* here if switching from mutant to resident would never lower the payoff against the same opponent. Adding a resident means one more individual to replace. But it also changes everyone's average payoff. Nobody plays against themselves, so a mutant and a resident face slightly different groups of opponents.

In [§3.1.1](https://arxiv.org/pdf/2207.07716#page=11), Pires and Broom studied whether fixation always falls with population size. For dominated mutants they proved this in three of the six possible orders of distinct payoffs and part of a fourth. They reported numerical tests for the remaining cases. The proof here completes those cases and allows ties.

## A small example

Suppose a cooperator earns 3 against another cooperator and 1 against a defector. A defector earns 4 and 2 against the same opponents. Let one cooperator enter a population of defectors. Use the average payoff itself as fitness.

In a population of three, the lone cooperator earns 1. Each defector earns $`(4+2)/2=3`$. With two cooperators, each earns 2 and the defector earns 4. So the ratios of a loss to a gain of one cooperator are 3 and 2. The [fixation formula](proof.md) gives

```math
\rho_3=\frac{1}{1+3+3\cdot2}=\frac1{10}.
```

Add one defector at the start. The ratios become $`8/3,2,12/7`$, giving $`\rho_4=7/127`$, about 5.5%. This Prisoner's Dilemma is one of the orders left by both sufficient conditions.

## Exact statement

Write the mutant as A and the resident as B. Rows give the player's type, columns the opponent's.

| Payoff | Against A | Against B |
|---|---:|---:|
| A | $`a`$ | $`b`$ |
| B | $`c`$ | $`d`$ |

All four payoffs are positive. In a well-mixed population of size $`N`$, fitness is $`1-w+w\pi`$, where $`\pi`$ is the mean payoff against the other $`N-1`$ individuals. Choose a parent in proportion to fitness and independently choose who dies uniformly from all $`N`$ individuals. Keep the game and $`0\le w\le1`$ fixed.

**Theorem.** For one initial A and every integer $`N\ge2`$,

```math
a\le c,\qquad b\le d\qquad\Longrightarrow\qquad \rho_{N+1}<\rho_N .
```

At $`w=0`$ the chance is simply $`1/N`$. The [referee's extensions](fixed-counts.md) give strict decline for every fixed starting number $`1\le k<N`$, also with exponential fitness or the Fermi rule for copying another player.

## What the published theorems cover

In this section the letters denote payoffs after incorporating the background fitness. See [Table 2](https://arxiv.org/pdf/2207.07716#page=6), [Theorem 1](https://arxiv.org/pdf/2207.07716#page=7), [Theorem 2](https://arxiv.org/pdf/2207.07716#page=9) and [their joint coverage](https://arxiv.org/pdf/2207.07716#page=10). Together they cover all of $`d>c>a>b`$, $`c>d>b>a`$ and $`d>c>b>a`$.

The advance over those theorems is the all-size comparison on the following remaining regions, written in effective entries $`u\mapsto1-w+wu`$. The table lists the paper's orders, which have distinct entries. With ties allowed, the part of $`a\le c,\ b\le d`$ covered by neither theorem is exactly $`\{a>b,\ c>d\}\cup\{a\le b,\ c<d,\ bc>ad,\ c+d<2b\}`$.

| Order marked “tested” | Already covered for all sizes | Completed here |
|---|---|---|
| $`c>a>d>b`$ | None | Entire order |
| $`c>d>a>b`$ | None | Entire order |
| $`d>b>c>a`$ | $`bc\le ad`$ or $`c+d\ge2b`$ | $`bc>ad`$ and $`c+d<2b`$ |

In the last order, consider the remaining part with $`bc>ad`$. Their inequality (21) also settles every $`N\ge(d-c)/(d-b)`$ in that order, so for each such game only finitely many sizes were open.

**The step from two to three individuals already follows from [their equations (26)–(30)](https://arxiv.org/pdf/2207.07716#page=13)** throughout the dominated region. It reduces to $`2c(c+d)>(c-d)(a+b)`$. This is immediate for $`c\le d`$. For $`c>d`$ use $`a+b\le c+d`$ and $`c-d<2c`$.

## Why it works

The reciprocal of the fixation probability is a sum of products, one for each possible number of mutants below fixation. Adding a resident adds a positive term but can shrink the old ones. The proof rewrites each product as a weight times a product comparing the two types against the **same** mix of opponents. These ratios are at least one and vary in just one direction. In the hardest case we split each term in two. One part grows at the same index. The other grows if we move it one place to the right. An extra positive term remains.

## Credit and open question

The model, the question and the two sufficient conditions are from D. L. Pires and M. Broom, [*More can be better*](https://doi.org/10.1098/rspa.2022.0577), *Proceedings of the Royal Society A* **478** (2267), 20220577 (2022), [arXiv:2207.07716](https://arxiv.org/abs/2207.07716). An earlier AI analysis for this project suggested the endpoint weight and index shift. The [literature search](PRIOR_WORK.md) found no earlier proof covering all the remaining cases.

After clearing denominators, does the positive difference have only nonnegative coefficients in the payoff gaps? [The question](CONJECTURES.md) is open here beyond size 23.

## What Lean proves

Lean 4.33.1 with Mathlib checks strict decline of the explicit one-mutant formula (`Moran.decline`) and the comparison at one mutant for any two solutions of the first-step equations (`Moran.harmonic_decline`). It does not prove existence of solutions, construct the random process, identify its hitting probabilities by conditioning, or check the extensions. See the [dictionary and scope](lean/faithfulness.md).

## Running the checks

Run `bash verify.sh` here, offline. The exact Python checks need Python 3.8 or later. Set `PYTHON` to choose the interpreter. The script says which checks it skips if an optional dependency is missing.

- `python3 checks/independent.py` checks the coverage, worked examples, and both fitness models with exact fractions. `python3 checks/check_extension.py` checks 343,980 comparisons from fixed counts.
- `python3 checks/check_counts.py` recomputes coefficient counts for starting sizes 2–23. These support only the separate conjecture in CONJECTURES.md §2 and are not used in the proof.
- The [referee program](audit-opus/ref_check.py) uses SymPy and mpmath. The Lean step needs the local toolchain and built Mathlib in a [formal-conjectures](https://github.com/google-deepmind/formal-conjectures) checkout identified by `FC`. Both Lean theorems use only `propext`, `Classical.choice` and `Quot.sound`. The script also checks rejection of a false count, a false failure record and, with Lean, a reversed sign.

## Which update rule matters?

At $`i`$ mutants write $`f_i,g_i`$ for mutant and resident fitness. In the [death–birth example](fixed-counts.md#limits), a uniform death comes first. The survivors compete using their fitness from before the death.

The theorem makes no comparison between different games or intensities. It is specific to update rules whose down/up ratio is the fitness ratio $`g_i/f_i`$. For death–birth updating it fails: $`(a,b;c,d)=(1,100;2,101)`$, $`w=1`$ gives $`\rho_2=1/2<\rho_3=14000/25413`$.
