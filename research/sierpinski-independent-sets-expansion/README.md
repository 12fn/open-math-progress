# Independent sets on the Sierpinski gasket: the N⁻³ coefficient is 17/24, not 17/48

> **Checking status (20 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex), attacked by an independent AI referee from a different vendor (Anthropic Claude) that wrote its own code, and audited for prior work on the web. Not checked by any human.
>
> **Second-machine check (20 December 2026):** **CONFIRMED by a separate derivation (not a rigorous proof).** High-precision extrapolation gives N³(B_N − F_N) → −7/48. A separate leading-order calculation of the later stages gives +1/2, so the N⁻³ coefficient is 17/24. The recursion was checked against direct counts for N = 3, 4. The −803/960 term and the error bound were not re-checked. Mathematics only; Lean and prior work were not re-checked there.


**DONE.** For the ordinary Sierpinski gasket at unit activity, put $N=d+1$. Write $F_N$ for the expression printed below. Taking the stage limit first, the [proof](proof.md) gives

**Headline, prior work and verification (20 December 2026).** Chang, Chen and Yan's Conjecture 7.1 (Filomat 27 (2013), eq. (47)) proposes a five-term large-dimension expansion of z_{SG_d}. Its first four coefficients are confirmed. **The fifth is wrong**: the true coefficient of N⁻³ is **17/24**, not 17/48 (equivalently, with F_N containing the conjectured 17/(48N³), the residual is N³(z − F_N) → 17/48). We also determine the next term, −803/(960 N^{7/2}). The weak "ratio → 1" reading of (47) holds trivially. We found no earlier correction. An independent [Opus referee](audit-opus/AUDIT.md) re-derived every coefficient. It checked its own exact stage recursion against brute-force counts for small d, confirmed that exact values for N = 3..7 lie inside the rigorous bracket, and fitted the bracket for N up to 4096 (17/48 and −803/960 recovered). The Lean part is conditional (graph model and an involution estimate assumed); the N^{−7/2} term and the error bound are proved on paper. Unpublished.
```math
\boxed{\displaystyle z_{SG_d}=F_N+\frac{17}{48N^3}
-\frac{803}{960N^{7/2}}+O(N^{-4}).}
```
In particular $N^3(z_{SG_d}-F_N)\to17/48$ and $z_{SG_d}/F_N\to1$.

## Exact statement settled

The following is the display and its introduction in Chang, Chen and Yan, [*Asymptotic enumeration of independent sets on the Sierpinski gasket*, Filomat 27:1 (2013), p. 37, Conjecture 7.1, equation (47)](https://doiserbia.nb.rs/img/doi/0354-5180/2013/0354-51801301023C.pdf#page=15), with the original variables.

> The asymptotic growth constant for the number of independent sets on the $d$-dimensional Sierpinski gasket $SG_d$ with large $d$ can be approximated as
>
> ```math
> z_{SG_d}\sim \frac{\ln(d+1)-1}{d+1}+\frac{2}{(d+1)^{3/2}}
> +\frac{1/2-\ln 2}{(d+1)^2}-\frac{5}{12(d+1)^{5/2}}
> +\frac{17}{48(d+1)^3}.\qquad\text{(47)}
> ```

The literal ratio equivalence is true. The stronger reading with remainder $o(N^{-3})$ is false. The paper does not explicitly assert the scaled residual limit. It is the additional test requested in item 3. The [arXiv version, §VII](https://arxiv.org/pdf/1103.2203#page=19) has a different conjecture in (7.1). This result neither assumes nor settles the general all-stage bounds.

## Where the coefficient comes from

Let $I_m$ be the involution count. The paper's stage-one expression from (44) is
```math
B_N=2N^{-2}\log I_N+N^{-1}\log\!\left(1+(I_{N-1}/I_N)^2\right).
```
The proof gives $N^3(B_N-F_N)\to-7/48$ and $N^3(z_{SG_d}-B_N)\to1/2$. Thus the stage-one coefficient $5/24$ acquires another $1/2$ from sharing corners, giving $17/24$. Pairing two copies at their outer vertices permits a uniform comparison over every stage. The key is to choose junction odds that cancel the term of order $N^{-1/2}$ in the normalized log weight. The two comparison bounds then differ by only $O(N^{-4})$ per vertex.

## Trust and limitations

* **Complete mathematical proof.** [Sections 1–4](proof.md) are self-contained up to standard elementary analysis, including existence of the stage limit, uniform tails and all remainders. Sections 5–8 document the independent arithmetic, the alternate argument, the finite check and the split above. No fitted constants enter the proof.
* **Exact checks.** [derive.py](derive.py) uses Gaussian moments and the lower estimate. [check.py](check.py) solves the involution recurrence in truncated series and sums the upper estimate by Poisson factorial moments. It checks all fields of [certificate.json](certificate.json) with rational arithmetic. The two calculations share the mathematical normalization and use different algorithms. The checker verifies the arithmetic. The justification that these series give the entropy is analytic.
* **Direct enclosure.** At $N=4096$ the separate [integer and rational checker](verify_interval.py) certifies $`0.340937<N^3(z_{SG_d}-F_N)<0.341355`$ using (4), with exact transposition counts and rigorous logarithm intervals. The [decimal generator](enclose.py) only proposes [interval.json](interval.json). This check is independent of the asymptotic expansion.
* **Partial Lean formalization.** [Gasket.verdict](lean/Verdict.lean) proves the requested limits conditional on the graph facts in Model and a scalar involution estimate. The paper proves these inputs in §§1 and 3. Lean verifies the normalization, thermodynamic comparison, uniform estimates, and passage to the residual and ratio limits. The extra $N^{-7/2}$ coefficient and $O(N^{-4})$ error are proved on paper. There is no end-to-end Lean proof of the graph construction or Gaussian integral. See [faithfulness.md](lean/faithfulness.md). Only propext, Classical.choice and Quot.sound appear in the Lean axiom reports.
* **Prior work.** I found no earlier settlement in the [fresh search](PRIOR.md). The single involution expansion is known, including all local coefficients used here. Citation and tracker coverage is incomplete. No priority claim is implied.

## Reproduction

Run the commands from this directory. Python 3.12 with only the standard library was used. For Lean, use the provided built FC checkout with Lean 4.33.1, Mathlib, systemd user scopes and taskset. The runner sets the toolchain and import path without modifying FC. All checks together run with the following command.

~~~sh
FC=~/lean/formal-conjectures ./test
~~~

The steps can also be run separately.

~~~sh
set -eo pipefail
python3 -I derive.py | cmp - certificate.json
python3 -I check.py certificate.json
python3 -I enclose.py | cmp - interval.json
python3 -I verify_interval.py interval.json
python3 -I mutate.py
(cd lean && FC=~/lean/formal-conjectures ./build)
~~~

The two comparisons are silent on success. The first checker prints the rational coefficients $1/2,-5/12,17/24,-803/960$ after removing $N(\log N-1)+2\sqrt N-\log 2$ from $N^2z_{SG_d}$, in powers of $N^{-1/2}$ starting at zero. It also prints the residual $17/48$. The second checker prints the endpoints in millionths. [mutate.py](mutate.py) runs both checkers as separate processes, requires the controls to pass and requires explicit rejection of each single-entry change, the coordinated printed-coefficient/zero-residual mutation, and an omitted field. Lean rebuilds its local modules and prints the axioms of the main results.

See also [NOTES.md](NOTES.md), [CONJECTURES.md](CONJECTURES.md) and [ESCALATION.md](ESCALATION.md).
