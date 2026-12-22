# Single-source acyclic orientations on the truncated square lattice

> **Checking status (22 December 2026):** the bound for free rectangles and their limit is proved in Lean; other boundary conditions are on paper. Written by an AI agent (OpenAI GPT-6.3 Astra, via Codex), then attacked by a separate AI referee from another vendor (Anthropic Claude), which found no error in the main results and asked for corrections to the credit and the wording, all applied. Re-checked on our other machine by a second AI referee (Anthropic Claude), who recomputed small cases and strips with separate code, reran all checks and the Lean build, and asked only for changes of credit and wording. That referee is a fresh session of the same model family as the first. The [first report](audit-opus/AUDIT.md) describes the text before the corrections; it also mentions a planning file, `ESCALATION.md`, that is not included, and calls the square-grid page by its working name `grid-single-source-bound`. **No human expert has reviewed it.**

**Verdict — proved.** Let $a_0(G)$ be the number of acyclic orientations of a connected graph having a specified vertex as the unique source. Let $\alpha_0$ be its limiting exponential growth factor per vertex. For the truncated square tiling,
```math
\boxed{\alpha_0((4\cdot8^2))\le 435^{1/8}<21^{1/4}.}
```
The proved upper bound is between 2.137032648 and 2.137032649.

## Exact statement settled

Chang and Shrock, [*Study of Exponential Growth Constants of Directed Heteropolygonal Archimedean Lattices*, §V, (5.5) and (5.19)](https://arxiv.org/pdf/1810.11322#page=13), state as a conjecture, first made in their companion paper [arXiv:1810.07357, (4.12)](https://arxiv.org/pdf/1810.07357#page=24),

> $`\alpha_0(\Lambda)<\alpha_{0,u,w}(\Lambda)`$
>
> $\alpha_{0,u,w}((4\cdot8^2))=3^{1/4}\times7^{1/4}=2.140695143$.

The radical specifies the exact threshold. This settles the indicated instance of (5.5). The gain is small. Chang and Shrock's strip data put the constant between 2.0326 and 2.0773, well below both 2.1370 and 2.1407. Those endpoints are inferred from finite strips, not proved, and this proof does not validate the inference. The non-strict bound 21^(1/4) follows at once from counting face records (Gioan 2007); the inequality here is strict. The constant is not optimised: a short variant at the end of §3 of the [proof](proof.md) gives $`(10+\sqrt{115})^{1/4}<2.13363`$ on paper.

## Why the inequality is strict

Count the arrows going counterclockwise around each bounded face. Two orientations with the same records differ by a vertex potential. Paths from the prescribed source force this potential to be constant, so the records determine the orientation.

Each square allows three record values and each octagon seven. At a common vertex, a square and two octagons have three shared edges. Each contributes exactly once to the sum of their records. If all three records equal one, their outer boundary is a directed cycle. Reversal rules out the opposite extreme. Pairing neighboring cells now costs at most $3(3\cdot7^2-2)=435$ codes per eight vertices, down from $21^2=441$. Padding absent octagons takes care of open boundaries. Packing rectangles proves existence of the limit.

## Trust and scope

**High confidence.** The paper proof is self-contained. A separate geometric script by the same author and a Lean 4.33.1 formalization both verify the local arithmetic. The script does not enumerate orientations or test injectivity; the Lean proof covers injectivity. Lean proves the bound for every free rectangle (`rectangle`), root independence (`root_eq`), existence of the joint limit (`convergence`), and that this limit is at most 435^(1/8) < 21^(1/4) (`strict`). The axiom audit reports exactly `propext`, `Classical.choice` and `Quot.sound`. The coordinate interpretation, periodic and iterated limits and extension to irregular planar sections with vanishing boundary density are justified in the paper. There is no remaining proof gap for the stated inequality.

The strict inequality is not new to this page. Our earlier square-grid page ([`tilings.md`](../acyclic-orientations-square-lattice/tilings.md), 19 December 2026) already proves the strict product bound for periodic polygon tilings, including all Archimedean lattices, by the same face-record argument. What this page adds is the explicit constant 435^(1/8), a self-contained treatment of this lattice and its boundary conditions, and a Lean proof. Outside our own work, the recheck found no earlier settlement. The cycle-record and rooted-representative principles are classical. Citation indexing and public search have coverage limits, so priority is not guaranteed. The [prior-work page](PRIOR_WORK.md) records the references and search limitations. This work was produced by an AI system; no human expert has checked it.

## Reproduction

From this directory with Bash, Python 3, Elan and an existing built formal-conjectures Mathlib environment, run

```bash
bash verify.sh
```

The script defaults to the formal-conjectures checkout under the user's home Lean directory. Set the environment variable `FC` to select another compatible checkout. It needs no network access with the dependencies installed. `lean` must be on `PATH` (for Elan, `$HOME/.elan/bin`). The full check rebuilds all seven Lean modules and performs both negative tests. The last test deliberately prints a kernel error for 144 in place of 145. A successful run ends with `PASS: kernel rejected the changed triple count` and exits zero.

For the standalone certificate and corruption checks alone, run `python3 check.py` and `python3 mutate.py`. They use only the standard library. The first reconstructs the local geometry, checks the cancellation, enumerates the relaxed record box and verifies the integer comparisons. The second accepts a clean control and requires rejection of seven corruptions. Neither the mathematical proof nor the verification depends on a transfer search.
