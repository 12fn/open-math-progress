# Can the linear system for survival probabilities ever break down?

> **Checking status (22 December 2026): AI-generated, read by two AI referees, no human review.** The proofs were written by an AI agent (OpenAI GPT-6.3 Astra, via Codex), then attacked by a separate AI referee from another vendor (Anthropic Claude). The referee found no gap in the proofs and asked for six corrections of wording, credit and scope. All six are applied. The first referee has not read the corrected text. **Re-checked on our other machine by a separate AI session** (also Claude): it read the corrected text, rederived the balance equation and found no mathematical error. Its small corrections are applied. It had no network access, so the matrix (8) and Conjecture 1 were compared with pp. 5–6 of arXiv version 1 once more after that. The order of rows and differences is as quoted here, and the printed recurrences give the reversed sign. **Lean checks the determinant inequalities, not everything**, see below. **One file has a weaker status:** [convergence.md](convergence.md) was written partly by an AI referee and partly by the session that built this page. Other AI sessions checked every part.

**No. In three systems used to compute survival probabilities, for claims arriving against a premium of two per period, the determinant is never zero.** Its absolute value is at least 1 and never shrinks from one step to the next. So each system always has exactly one solution. This proves two conjectures as printed: one of Grigutis and Jankauskas, one of Alencenovič and Grigutis. In a third conjecture, by Alencenovič and Grigutis, the sign printed in arXiv version 1 is reversed at every step. We prove the statement with the sign corrected.

**Links:** [proofs](proof.md) · [the approximations converge](convergence.md) · [prior work and credit](PRIOR_WORK.md) · [open questions](CONJECTURES.md) · [scope of the Lean proof](lean/faithfulness.md) · [referee report](audit-opus/AUDIT.md)

## In plain words

An insurer starts with a reserve of $`u`$ units. Every period it earns a premium of 2 and pays a random claim, a whole number. It *survives* if the reserve stays above zero after every period, forever. How likely is that?

Call this probability $`\varphi(u)`$. Looking one period ahead links the values $`\varphi(0),\varphi(1),\varphi(2),\ldots`$ by a simple recurrence. The recurrence gives everything, once a few starting values are known. To find those, the authors use a trick. For large $`n`$ the values $`\varphi(n)`$ and $`\varphi(n+1)`$ are almost equal. Expressing both through the unknown starting values gives a small linear system.

A linear system can be singular. Then it has no solution, or infinitely many. The authors never met such a case, and conjectured that there is none. They could not prove it for all claims and all $`n`$. **That is what is settled here:** whatever the claim probabilities, and whatever $`n`$ you choose, there is exactly one solution.

**An example.** Each claim is 0 or 3, with probability one half each. The method solves a two-by-two system with determinant $`D_n`$. At first sight nothing guarantees that $`D_n`$ avoids zero. Here are its values and the resulting estimates:

| $`n`$ | $`D_n`$ | estimate of $`\varphi(0)`$ | estimate of $`\varphi(1)`$ |
|---|---|---|---|
| 1 | −2 | 1/2 | 1 |
| 2 | 4 | 1/2 | 1/2 |
| 3 | −8 | 3/8 | 1/2 |
| 4 | 14 | 5/14 = 0.3571… | 3/7 = 0.4285… |
| 10 | 286 | 89/286 = 0.3111… | 5/13 = 0.3846… |
| 30 | 4356616 | 0.3090… | 0.3819… |

The sign alternates, and the size never drops. The exact answers are $`(\sqrt5-1)/4=0.3090\ldots`$ and $`(3-\sqrt5)/2=0.3819\ldots`$, by the formula of Grigutis and Jankauskas (Corollary 4).

## Exact statements

Claims are nonnegative whole numbers, and $`n=0,1,2,\ldots`$ throughout. The three quotations are from the arXiv versions, and we checked them there.

**1. Equal seasons: proved as printed.** All claims are independent copies of one random variable $`Z`$ with $`h_0=P(Z=0)>0`$. The determinant $`D_n`$ of two consecutive coefficient rows is defined in (5)–(8) of [Grigutis and Jankauskas](https://arxiv.org/pdf/2102.06987v3#page=4). Conjecture 1 on p. 4 says:

> For every n ∈ N0, 1 ⩽ D2n ⩽ D2n+2 and D2n+3 ⩽ D2n+1 ⩽ −1.

Here 2n, 2n+1 and so on are indices. In fact $`1\le(-1)^nD_n\le(-1)^{n+1}D_{n+1}`$, without a moment condition. Since $`D_1=-1/h_0`$, this also gives $`D_{2n+3}\le D_{2n+1}\le-1/h_0`$, the form that Coffman attributes to the 2020 paper. We read it there too, as Conjecture 1 on p. 6 of [Grigutis and Šiaulys](https://doi.org/10.3390/sym12122111).

**Part of this was known.** Grigutis and Jankauskas prove the conjecture for Bernoulli and geometric claims (Theorem 2). For claims that take odd values with positive probability, they prove strict growth from some index on, if the second moment is finite, or the fourth when the mean is exactly 2 (Theorem 3). Their formulas for claims that are always even give the statement in that case too (Proposition 7).

**2. Two alternating seasons, zero claims possible: proved with the opposite sign.** Claims alternate between two independent kinds, $`X`$ and $`Y`$. Write $`s_i=P(X+Y=i)`$. The paper assumes $`E(X+Y)<4`$. For $`s_0>0`$, Conjecture 1 on [p. 6 of arXiv version 1](https://arxiv.org/pdf/2104.14771v1#page=6) of Alencenovič and Grigutis says about the three-by-three matrix in their equation (8):

> 1 ⩽ D2n ⩽ D2n+2 and −1 ⩾ D2n+1 ⩾ D2n+3 for all n ∈ N0.

For the matrix as printed there, every such law satisfies this for $`-D_n`$ instead:

```math
1\le(-1)^{n+1}D_n\le(-1)^{n+2}D_{n+1}.
```

The simplest case shows it. If all claims are zero, then

```math
D_0=\det\begin{pmatrix}-1&1&0\\-1&0&1\\-2&-1&-1\end{pmatrix}=-4 .
```

This concerns arXiv version 1. We could not access the journal version and do not know whether it prints the same sign. Alencenovič's thesis states the same sign pattern for the full four-by-four matrix, where it is correct. Taking differences after eliminating φ(3) reverses the initial orientation. The matrix is nonsingular at every index, as the authors expected.

**The authors' method and numbers are not affected.** We recomputed their Example 1, with Poisson claims of mean 1 and 2. At $`n=150`$ the system gives 0.442, 0.650 and 0.790, as in their Table 1. The determinants on the way are about −35.96, 546.5 and −8184.5 for $`n=0,1,2`$. So their own example has the corrected sign.

**3. Two alternating seasons, least total claim one: proved as printed.** Let $`s_0=0<s_1`$. For the two-by-two matrix in equation (9), Conjecture 2 on [p. 7](https://arxiv.org/pdf/2104.14771v1#page=7) says:

> 1 ⩽ Dn ⩽ Dn+1 for all n ∈ N0.

This holds whichever of the two claims has minimum one. **Closely related work came first:** a [note by ricnov](https://lefttosolve.com/api/desk/board?problem=mo-217457) of 28 November 2026 reports a proof of the same kind of growth for *adjacent* determinants of the same coefficient rows. The matrix in (9) needs one more term, see [Credit](#credit).

The determinant inequalities in 2 and 3 do not need $`E(X+Y)<4`$. The link to survival probabilities does.

## What this gives a user of the method

* **The system is always solvable, in exactly one way.** You need no test for a singular matrix, for any $`n`$.
* **The answers approach the truth.** An error in the right side changes each solution value by at most twice its largest entry. Consequently, when E(X+Y)<4, replacing the right side of (8) or (9) by zero gives, in exact arithmetic, a unique solution at every n. Its error in each initial value is at most 2 max_i(φ(n+i)−φ(n)), which tends to zero as n grows. The condition E(X+Y)<4 is still needed, because the balance equation (7) uses it.
* **More on convergence** is in [convergence.md](convergence.md), a file with a weaker checking status. With equal seasons the approximations converge for every law with $`h_0>0`$, with no condition on the second moment. The file also shows that the four conjectures in Alencenovič's thesis hold as printed.

## Why it works

Each coefficient row is a weighted average of earlier and later rows, where part of the weight may fall on zero. The weights are probabilities. Take a few consecutive rows as corner points. By induction all earlier rows, and zero, lie inside the figure they span. For two alternating seasons this uses the balance equation of the model, which puts zero inside from the start.

Now move one step on. The row that leaves is a weighted average of the rows that stay and the new one. So the figure can only grow. The determinant is its signed volume, and it grows by a factor of at least 1. The sign flips or stays according to the number of rows. The sign at the start is a separate short computation, and it is negative for (8).

## What Lean proves and what it does not

Lean 4 with Mathlib proves the inequalities in 1, 2 and 3 for every index, that the printed pattern in 2 fails for **every** law with $`s_0>0`$, and the value −4. It builds the coefficient rows from the claim probabilities. Only the axioms `propext`, `Classical.choice` and `Quot.sound` are used.

**Not in Lean:** The arbitrary-dimensional extension, the upper growth factor, the inverse bounds and the convergence statement are paper results only. The Lean files treat the recurrences and do not define survival probabilities. Nothing in [convergence.md](convergence.md) is in Lean. See [lean/faithfulness.md](lean/faithfulness.md).

## Credit

* **The method and the first conjecture:** Andrius Grigutis and Jonas Šiaulys, [*Symmetry* 12(12), 2111 (2020)](https://doi.org/10.3390/sym12122111). Their Conjecture 2 asks the same question for larger premiums.
* **Equal seasons:** Andrius Grigutis and Jonas Jankauskas, [*Results in Mathematics* 77(5), 204 (2022)](https://doi.org/10.1007/s00025-022-01736-y), with the special cases and the growth from some index on, as described above.
* **Two seasons:** Alina Alencenovič and Andrius Grigutis, [*Communications in Statistics – Theory and Methods* 52(17), 6161–6178 (2023)](https://doi.org/10.1080/03610926.2022.2026962), [arXiv:2104.14771](https://arxiv.org/abs/2104.14771v1). We read only the arXiv version.
* **Two Vilnius theses.** [Alina Alencenovič (2021)](https://epublications.vu.lt/object/elaba%3A107117703/MAIN#page=13) states four conjectures for full systems, before differences are taken, with the right signs. [Daniel P. Coffman](https://epublications.vu.lt/object/elaba%3A193202981/MAIN#page=3) restates the first conjecture, extends it to every premium of at least two, and tests examples.
* **There is a substantive overlap with ricnov's note.** The coefficient rows in (9) are those of [MathOverflow question 217457](https://mathoverflow.net/questions/217457) for a special choice of three seasons. For that question ricnov reports that $`A_n=\det(r_n,r_{n+1})`$ is positive and never decreases, where $`r_n`$ is row $`n`$. The determinant in (9) is $`A_n+A_{n+1}-\det(r_n,r_{n+2})`$. The first two terms are covered by that report. The last term is not.
* **The bound for the inverse matrix** is, for full rows, a classical fact about absorption probabilities.
* **What we add**, as far as a limited search shows: the inequalities for all claim laws and all indices in 1 and 3, the corrected sign with its proof in 2, and the short argument that covers all three.

Priority is uncertain, and we do not claim to be first. See [PRIOR_WORK.md](PRIOR_WORK.md).

## Limits

* **Exact arithmetic only.** Nothing is proved about rounding errors. In Example 1 the determinant is about $`-2.4\cdot10^{178}`$ at $`n=150`$, so working precision matters.
* The claim probabilities, and for two seasons the mean, must be known exactly.
* We give no rate of convergence that can be computed in advance.
* The case $`s_0=s_1=0`$ is outside the two conjectures for two seasons. The paper treats it in Theorems 4 and 5.
* "Never decreases" cannot be sharpened to "always grows". For zero claims the coefficient rows repeat, and so does the size of the determinant.

## Running the checks

From this folder, run `bash verify.sh`. The Python part needs only Python 3 and takes a few seconds. The Lean step needs `lean` on the path and a checkout of [formal-conjectures](https://github.com/google-deepmind/formal-conjectures) with a built Mathlib. Its place is read from the variable `FC`, and the default is `~/lean/formal-conjectures`. We used Lean 4.33.1.

| Command | What it checks |
|---|---|
| `python3 checks/check_witness.py` | The matrix with determinant −4, from the claim probabilities. |
| `python3 checks/check_grid.py` | 1,859 determinants for 169 choices of claims and $`n=0`$ to 10, recomputed by a second method in whole-number arithmetic. |
| `python3 checks/mutate.py` | That damaged versions of both certificates are rejected. |
| `python3 checks/convergence.py` | The example above, Example 1 of the paper, and the statements in [convergence.md](convergence.md). Written by the session that built this page. |
| `python3 checks/overlap.py` | The comparison with the three-season rows. Written by the same session. |
| `bash lean/run.sh` | Compiles the Lean files and prints the axioms. |
| `bash verify.sh` | All of the above. |

`checks/generate.py` writes the two certificates again. It is not part of `verify.sh`. The programs in `audit-opus/programs/` are the referee's own, with their output. `ext.py` needs mpmath.

No finite check stands in for a proof. The proofs are in [proof.md](proof.md).
