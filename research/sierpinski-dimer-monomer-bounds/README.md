# Chang–Chen (6.1) in dimensions 5 through 11

> **Checking status (20 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex), attacked by an independent AI referee from a different vendor (Anthropic Claude) that wrote its own code, and audited for prior work on the web. Not checked by any human.
>
> **Second-machine check (20 December 2026):** **CONFIRMED, Lean rebuilt for d = 2–11.** An independent recursion also gives nested intervals at the first stages. Prior work was not re-audited there.


**Verdict — proved, with both inequalities strict.** This holds simultaneously for every integer stage $m\ge1$ on the ordinary unit-weight Sierpinski gasket. The proof covers $2\le d\le11$, including the earlier dimensions as checks. It does not settle $d\ge12$.

**Prior work and verification (20 December 2026).** Chang and Chen prove the d = 2 case themselves ([Lemma III.4](https://arxiv.org/pdf/cond-mat/0702071#page=12)), and state d = 3 and 4 by the same argument ((5.2), (5.4)). **New here: dimensions 5 through 11**, a complete written proof for 3 and 4, and strictness of both inequalities. We found no other settlement. The stop at d = 11 is only where our stage-one certificate was computed. The referee found the same certificate conditions hold at d = 12, 13 and 14, but those are not claimed here. An independent [Opus referee](audit-opus/AUDIT.md) checked every convention against the paper and reproduced its Tables VII and IX. It validated its own recursion against brute force, matched the certificate for d = 2..11, computed both sides of (6.1) to 1000–5000 digits for d = 2, 3, 4, 5, 8, 11 and m ≤ 8, and rebuilt the Lean development (standard axioms). Unpublished.

## Exact statement settled

Shu-Chiuan Chang and Lung-Chi Chen, [*Dimer-monomer model on the Sierpinski gasket*, Conjecture VI.1, equation (6.1), p. 22](https://arxiv.org/pdf/cond-mat/0702071#page=22), write

> The asymptotic growth constant for the number of dimer-monomers on the $d$-dimensional Sierpinski gasket $SG_d$ is bounded
>
> ```math
> \frac{2\ln f_d(m)+(d+1)\ln[1+2\gamma_d(m)]}{(d+1)^{m+1}}
> \le z_{SG_d}\le
> \frac{2\ln f_d(m)+(d+1)\ln[1+2\alpha_d(m)]}{(d+1)^{m+1}}.
>\qquad\text{(6.1)}
> ```

I use the displayed formula with the paper's earlier conventions. Write $N=d+1$ and let $v_m(k)$ count matchings in which the set of covered outer corners is a **fixed** $k$-subset. Then $f_d(m)=v_m(0)$, $\alpha_d(m)=v_m(1)/v_m(0)$ and $\gamma_d(m)=v_m(N)/v_m(N-1)$. There is no multiplicity for choosing the exceptional corner. See [Definition III.1 and (3.1)](https://arxiv.org/pdf/cond-mat/0702071#page=4) and [the ratios and positive-stage convention around (5.4)](https://arxiv.org/pdf/cond-mat/0702071#page=21). Equation (6.1) itself does not repeat the range of $m$. The limit uses the natural logarithm of the total number of matchings divided by the number of vertices, as in [equations (2.1) and (2.3)](https://arxiv.org/pdf/cond-mat/0702071#page=3).

## Stronger conclusion

For all these $d,m$, write $L_m,U_m$ for the left and right endpoints in (6.1). The [proof](proof.md) gives existence of the limit and

```math
L_m<L_{m+1}<z_{SG_d}<U_{m+1}<U_m,\qquad
0<U_m-L_m\le \frac{4}{d(d+1)^m}\left(\frac14\right)^{2^{m-1}}.
```

It also gives positivity and strict log-concavity of every positive-stage specified-corner row. The key step is a weighted allocation inequality proved by deleting a marked ball. It propagates log-concavity through gluing. The shared junction of each pair gives strictness. Only stage one requires a dimension-dependent calculation.

## Trust and limits

* The [paper proof](proof.md) includes the graph construction, the matching bijection, the infinite argument, both exact enumeration identities, and the interpretation of the kernel computation. No fit, probabilistic numerical estimate or assumption of convergence enters the result.
* [certificate.json](certificate.json) contains all stage-one rows, keyed by dimension. [generate.py](generate.py) uses tournaments. The independent standalone [check.py](check.py) eliminates cliques using three choices at each junction. It imports only the Python standard library. The [mutation test](mutate.py) checks rejection of one-unit errors at three positions, duplicate keys and an omitted dimension.
* [Lean 4.33.1](lean/Solve.lean) verifies the recursive statements from the computed initial row. The formal statements have no unproved input tables or analytic hypotheses. The kernel computes a grouped, packed form of clique elimination, verifies all row equalities and checks exact inequalities by `decide +kernel`. Both final axiom reports contain only `propext`, `Classical.choice` and `Quot.sound`. The [Lean mutation test](lean/reject.py) checks a valid control and rejects a one-unit error.
* **Formalization boundary.** The graphs and the bijections identifying the recursive and packed formulas with their matching counts are proved on paper. Lean starts from those explicit formulas. See [faithfulness.md](lean/faithfulness.md). The remaining stage-one problem is described in [CONJECTURES.md](CONJECTURES.md).

## Reproduction

From this directory with Python 3.9 or later, Bash, a user systemd session, taskset, elan and the specified built Mathlib environment, run

```bash
export FC=~/lean/formal-conjectures
./verify
```

This passed in the supplied environment. The wrapper [scope](scope) sets MemoryMax=6G and restricts work to cores 0–3. The commands below separate the checks.

```bash
set -euo pipefail
./scope python3 generate.py | cmp - certificate.json
./scope python3 check.py certificate.json
./scope python3 mutate.py
python3 lean/bind.py | cmp - lean/Finite.lean
FC=~/lean/formal-conjectures lean/check
FC=~/lean/formal-conjectures python3 lean/reject.py
```

The two comparisons are silent on success. The Python checker prints a verification line for each dimension. Rejection lines in the mutation tests are expected. The Lean build recompiles all project modules and prints the axiom reports, including `Gasket.chang_chen` and `Gasket.quantitative`. Run the Lean rejection test after the build.

## Earlier work

The [prior-work review](PRIOR_WORK.md) found no earlier settlement of the requested cases. [Teufl and Wagner](https://www.math.tugraz.at/~wagner/match.pdf) already cover higher-dimensional matching asymptotics. The distinction here is the direction of **both** bounds at each prescribed finite stage with the exact ratios in (6.1). Search coverage is incomplete and does not establish priority. See [NOTES.md](NOTES.md) and [ESCALATION.md](ESCALATION.md) for the research log and follow-up.

