# Linking two sinks can increase biomass. Moving toward a slower patch can increase invasion growth.

> **Checking status (22 December 2026):** both counterexamples are proved in Lean (biomass for $`0<k\le1/1000`$, growth for $k=0$ against $k=1$); the signs at every $k$ and the general criteria are paper proofs. Written by an AI agent (OpenAI GPT-6.3 Astra, via Codex), then attacked by a separate AI referee from another vendor (Anthropic Claude), which found no error in the main results and asked for corrections to the scope of the claim and the credit, all applied. A second AI referee on our other machine then found no mathematical error, rebuilt the Lean files and asked for one missing proof and a narrower status line, both added. No one here has read the journal version of the source paper. **No human expert has reviewed it.**

**Verdict: three conjectured extensions to general homogeneous streams are false as worded.** On one four-patch stream a two-way link between sinks strictly increases equilibrium biomass, while a one-way link from the faster to the slower sink strictly decreases it. With a different growth vector on the same stream, a one-way link from a faster to a slower upstream patch strictly increases invasion growth. Each sign holds at **every finite link rate** $k\ge0$, using right derivatives at zero.

The predictions do hold on the illustrated graphs, with equality qualifications for biomass. The difference is the way the linked patches connect to the rest of the stream.

## The statements tested

We use [Nguyen, Tang, Veprauskas, Wu and Zhou, §6 and Table 1, pp. 18–19](https://arxiv.org/pdf/2503.13747v1#page=18), in the public March 2025 manuscript. The following excerpts preserve the wording, including the repeated word in the first bullet. The mathematical conditions below specify the scope of each test.

* The growth conjecture begins “Adding string of one-directional edges to a single level decreases the metapopulation growth rate if the the intrinsic growth rates are decreasing in the direction of flow”. We impose its additional equal-rate caveat on patches feeding or receiving flow from the modified level. A single directed edge qualifies, as in G.3–G.6. The tested quantity is the spectral bound at zero density.
* The second bullet predicts “Adding a bi-directional edge between two sinks ($`u_i^*>K`$) decreases the total biomass”. The table records “B.1   1−1−2   ③ ↔ ④   None   Biomass monotone decreasing”.
* The faster-to-slower prediction of the third bullet, illustrated in B.5 by ③ → ④ with $r_3>r_4$ on 1−1−2, is “Biomass initially increases”. We test whether adding that direction of movement increases the equilibrium sum for sufficiently small positive $k$.

The authors introduce these with “we suspect that a number of these results may apply to more general homogeneous flow stream networks”. Their growth caveat reads: “if multiple patches are flowing into or out of this level, then this holds when these patches have the same growth rate”. Their fourth bullet adds, for some scenarios, the condition $(d/(d+q))^{n-f(i)}>1/2$, where $n$ is the maximum level and $f(i)$ the level of a linked patch. Our examples use $d=3$, $q=1$ and satisfy all of this: the two patches exchanging flow with the modified level have equal growth rates in the growth example, and the drift condition holds at both levels, even in the stricter form $d>q/(\sqrt2-1)$ used in Table 1. The examples therefore refute the general conjectures as worded in the public manuscript. They do not contradict the authors' three-patch theorems, their Theorem 5.4 or the configurations in Table 1.

## One graph, two experiments

Use zero-based indices. Levels are $`\{0,1\}`$ and $`\{2,3\}`$, with pairs $0$–$`2`$, $0$–$`3`$, $1$–$`3`$. Each carries rate 4 downstream and 3 upstream. The movement matrix has zero column sums, and the common carrying capacity is 1. A new link has rate $k$ in each indicated direction.

**Biomass.** Take the equilibrium $(868,965,1091,1185)/1000$ and growth rates $(7250/7161,12200/1351,199000/99281,80/79)$. The last two patches are strict sinks, with patch 2 growing faster intrinsically. The equilibrium sum $M$ satisfies

| Link | Exact derivative at zero | Sign for all finite $k$ |
|---|---:|---|
| $2\leftrightarrow3$ | $149913918958222039/37620994455436986000$ | $M'(k)>0$ |
| $2\to3$ | $-3479916714540856267/75241988910873972000$ | $`M'(k)<0`$ |

The two-way effect is small: the derivative is about $0.0040$ against a total of $4.109$. Even at link rate $5\times10^6$ the total is only $4.117$, a gain of about $`0.2\%`$. The directed effect is larger: the derivative is about $-0.0462$, and the total falls to about $2.78$ at the same link rate. The two-way example settles a sign. It is not evidence of a large ecological effect.

The reverse one-way link initially increases biomass. The key comparison is between the two adjoint entries measuring how the equilibrium sum responds to local inputs. Sink status alone does not order them.

**Invasion growth.** Take rates $(5,4,1,1)$ and add $0\to1$. Both downstream patches have rate 1. The largest real parts of the eigenvalues satisfy
```math
\rho(0)\in(116/41,1061/375),\qquad
\rho(1)\in(278/97,321/112).
```
The second interval lies strictly to the right. By a theorem of [Hadeler and Thieme (2008)](https://doi.org/10.1007/s00285-008-0185-z), which the authors also use, the growth rate under one added directed link is strictly increasing, strictly decreasing or constant in $k$. So $\rho'(k)>0$ at every finite $k\ge0$.

## What survives

The accompanying **proof.md** gives the full arguments.

* **Biomass, §§1–4 and 7.** Take two patches on the most downstream level. The two-way prediction holds for every choice of positive growth rates exactly when the two patches have the same neighbors. The same is true of the initial faster-to-slower prediction. When they do share neighbors, a link from the faster to the slower raises biomass to a single peak and then lowers it. This covers B.1, B.2, B.5 and B.7. On the most upstream level, under the authors' drift condition, the same criteria hold with the two-way sign reversed, and the single peak holds too. This covers B.3, B.4, B.6 and B.8. Biomass is unchanged by a two-way link if the linked rates are equal, and in the zero-rate boundary cases in proof §3. Pairs on intermediate levels are not classified.
* **Growth, §§5–6.** Fix a set of patches on one level and all rates outside it. Remove the other patches algebraically, leaving a small matrix on the chosen set. Every link from a faster to a slower patch in the set lowers growth, whatever the rates on the set, exactly when that matrix has equal diagonal entries and equal off-diagonal entries. This holds for all of G.1–G.6. Equal rates on the neighboring level are not enough.

## Trust and reproduction

**High confidence in the mathematical verdict.** Both counterexamples have Lean 4.33.1 proofs in explicit coordinates and separate exact checks. The general and global theorems have paper proofs. Lean proves the strict biomass comparisons against the baseline for every $`0<k\le1/1000`$, including existence and uniqueness, and the strict spectral comparison between 0 and 1 over the complex spectrum. It does not formalize the derivative formulas or the general theorems. The mapping is in **faithfulness.md**.

From the unpacked project root, run the following with Python 3, Bash and a built Lean 4.33.1 formal-conjectures checkout with Mathlib. The wrapper uses the standard checkout under the home directory or the checkout specified by the environment variable FC.

```sh
bash check.sh
```

For the standalone rational verification and mutation tests alone, no third-party packages are required.

```sh
python3 verify.py
python3 mutate.py
python3 table_check.py
```

The verifier reads **certificate.json**, reconstructs the graph, checks equilibrium and adjoint residuals, rational bounds for the finite and limiting equilibria, determinants and Sturm counts. The table checker verifies the common neighbors and permutation witnesses in **table.json** against a separate transcription of the source and tests corrupted witnesses. The mutation suite runs the same verifier on the original and on separately corrupted copies. The full command also checks both Lean files and their reported dependencies, limited to propext, Classical.choice and Quot.sound.

**Credit and limits.** The conjectures, the model and the Table 1 configurations are due to Nguyen, Tang, Veprauskas, Wu and Zhou. They also proved the smallest cases of our criteria (Theorems 3.6, 3.7, 4.9 and 4.11). The candidate examples, proofs and checkers were produced by AI systems. An earlier AI search found the two examples numerically, and the exact checks here do not use its code. The proofs have had an AI review but no human expert review. The prior-work recheck found no earlier resolution of these specific extensions. The [journal abstract](https://doi.org/10.1007/s00285-026-02366-6) still describes general conjectures. The full journal discussion and one reported citation were unavailable for verification. **PRIOR_WORK.md** records the search and its limits. No priority claim is made.
