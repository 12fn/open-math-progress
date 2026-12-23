# Zheng's chemical-tree conjecture is false: an independent confirmation of Vukičević (2010)

> **Checking status (20 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex), attacked by an independent AI referee from a different vendor (Anthropic Claude) that wrote its own code, and audited for prior work on the web. Not checked by any human.
>
> **Second-machine check (20 December 2026):** **CONFIRMED numerically:** an exact search over tree shapes gives thresholds rising to −0.7943 at n = 400, below −0.7926 and well past −0.7471. As stated above, this is not a new result. Prior work was not re-audited there.


**Priority (audited 20 December 2026): this is not a new result.** [Damir Vukičević, *Which generalized Randić indices are suitable measures of molecular branching?*, Discrete Appl. Math. 158 (2010) 2056–2065](https://doi.org/10.1016/j.dam.2010.08.013) determined the same sharp negative threshold for chemical trees, with the same equation (ours is Vukičević's multiplied by 4). Together with the monotonicity Zheng states, that already shows α̃(n) → λ ≈ −0.7926 rather than α₁ ≈ −0.7471, so Zheng's conjecture (MATCH 60 (2008), p. 565) is false. The threshold also follows from an earlier theorem: [Balister, Bollobás and Gerke, *The generalized Randić index of trees*, J. Graph Theory 56 (2007) 270–286](https://doi.org/10.1002/jgt.20267), as restated in Theorems 3.4 and 3.6 of the [Li–Shi–Wang survey](https://cfc.nankai.edu.cn/_upload/article/files/df/71/c19cfafd423ba2120480295ecad0/7a344de7-ba9e-46db-8544-7c709ffb844c.pdf), gives the best linear bound for trees of maximum degree at most four. For degree four, its condition for the path's coefficient $4^x$ is three times the inequality $`4\cdot 2^x-11\cdot 4^x+4\cdot 6^x+2\cdot 12^x+16^x\le0`$. (We read the survey, not the 2007 paper, and compared the additive constants numerically only.) We found no paper that says explicitly that the conjecture is false. Our contribution is an independent proof, with an explicit competing family, certified enclosures and a Lean check, confirmed by an independent [Opus referee](audit-opus/AUDIT.md). The referee brute-forced all chemical trees to n = 18 and ran an exact computation to n = 400. A second AI reader (Claude) checked the page again on 23 December 2026: it recomputed the thresholds with its own exact program at sample orders up to n = 400, and showed how the 2007 theorem gives the same equation. Its corrections are included.

**Zheng’s conjecture is false.** The true limit is the unique negative root $\beta$ of
```math
4\cdot 2^x-11\cdot 4^x+4\cdot 6^x+2\cdot 12^x+16^x=0.
```
The certified enclosure is
```math
-0.792629739681396491 < \beta < -0.792629739681396490 .
```

## Statement settled

[Jie Zheng, MATCH 60 (2008), 555–566, §4, p. 565](https://match.pmf.kg.ac.rs/electronic_versions/Match60/n2/match60n2_555-566.pdf#page=11) writes, with the formula transcribed into TeX,

> There is a conjecture that $\tilde\alpha(n)\to\alpha_1$ when $n\to\infty$.

On [p. 557](https://match.pmf.kg.ac.rs/electronic_versions/Match60/n2/match60n2_555-566.pdf#page=3), $\alpha_1$ is the designated negative root of $Z(x)=3\cdot4^x+8^x-2^x-2\cdot6^x-12^x$. We prove **$`Z(\beta)<0`$** symbolically. Independently, $`-0.747061901846804972<\alpha_1<-0.747061901846804971`$.

For each $n\ge10$, maximize $R_x(T)=\sum_{ij\in E(T)}(d_i d_j)^x$ on trees of order $n$ with maximum degree at most four. The left endpoint $\tilde\alpha(n)$ of the interval adjacent to zero in Zheng's Theorem 2.2 has the following exact interpretation for $`x<0`$.

| Exponent | Status of $P_n$ |
|---|---|
| $`\tilde\alpha(n)<x<0`$ | Unique maximizer up to isomorphism |
| $x=\tilde\alpha(n)$ | Maximizer tied with at least one nonpath |
| $`x<\tilde\alpha(n)`$ | Strictly beaten |

Thus weak optimality includes the left endpoint. The thresholds are nondecreasing, strictly below $\beta$ at every finite order $n\ge10$, and converge to $\beta$. The [complete proof](proof.md) derives the interval behavior without relying on the intermediate value argument in the source. A rooted induction gives strict path optimality at the limiting exponent. Adding one degree-four vertex and two five-vertex forks to a chain changes the normalized advantage by exactly the function that defines the new root after normalization. Padding covers every sufficiently large order.

## Verification and trust

**High confidence.** The proof is analytic and constructive. No exhaustive tree search or floating-point sign decision is needed. [Lean 4.33.1](lean/Result.lean) proves the finite-order classification, the exact limit, uniqueness of its negative root, the refutation, and a concrete win at order 117 for $x=-4/5$. [The audit](check.log) also covers path existence, the path score and monotonicity. All seven results use only the three permitted axioms. The [faithfulness note](lean/faithfulness.md) gives the correspondence between the recursive tree datatype and ordinary chemical trees. That correspondence is argued on paper. There is no formal conversion to Mathlib SimpleGraph. The fine decimal enclosures are independent integer certificates, with correctness explained in §6 of the proof. The exact Lean result uses the interval $(-4/5,-3/4)$.

Run the following from this directory with Python 3, Bash, a user systemd session, the Lean toolchain and the prebuilt Mathlib dependencies in FC.

```bash
FC=~/lean/formal-conjectures bash verify.sh
```

To run the checks separately, use the following commands.

```bash
python3 check.py certificates/powers.txt
python3 check_example.py certificates/tree117.txt
python3 mutate.py
python3 generate.py | cmp - certificates/powers.txt
python3 build_example.py | cmp - certificates/tree117.txt
FC=~/lean/formal-conjectures bash lean/check.sh
```

* [check.py](check.py) uses only integer inequalities and directed rounding in binary powering. The [generator](generate.py) uses decimal real powers and bisection. The checker imports no generator code.
* [check_example.py](check_example.py) reconstructs the graph, tests the tree and degree conditions and compares the original scores by integer fifth-power bounds. [build_example.py](build_example.py) just writes edges.
* [mutate.py](mutate.py) runs both checkers as separate processes. The good controls passed. The 76 corrupt arithmetic certificates and five graph replacements were rejected. All temporary candidates stay inside the workspace.
* [lean/check.sh](lean/check.sh) rebuilds every proof module, checks the axiom output and requires Lean to reject a sign change in the equation. [lean/run](lean/run) sets four-core affinity, three Lean threads and the requested 6G systemd scope. No large finite decision procedure is needed.

## Scope and priority

The first [search](PRIOR.md) missed the earlier work. Vukičević (2010) determined this threshold, and the 2007 theorem of Balister, Bollobás and Gerke already implies it (see Priority above). The cited source is a MATCH journal article. No arXiv copy or later version of it surfaced. Some reverse-citation and full-text access failed. The equation and a related family came from an earlier AI search of ours; the proof and checks here were derived separately.

The [Left to Solve proposal's separate formulation](https://github.com/Nick-Maro/open-math-agents/blob/f33957bf3c243fd34620edffbe1ef6dbb31add44/content/chemistry/problems/general-randic-trees-acceptability-near-minus-half.json) includes $-4/5$ among the exponents where a path would win for every unrestricted order. The 117-vertex certificate contradicts that implication. The [older survey](https://cfc.nankai.edu.cn/_upload/article/files/df/71/c19cfafd423ba2120480295ecad0/7a344de7-ba9e-46db-8544-7c709ffb844c.pdf#page=14) describes an approximate cutoff. I make no claim about the exact unrestricted limit, the smallest example, an explicit formula for each finite threshold, or the identity of all maximizers after the path loses.

See also [work log](NOTES.md), [remaining conjectures](CONJECTURES.md) and [assessment](ESCALATION.md).
