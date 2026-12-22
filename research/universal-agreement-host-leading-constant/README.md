# Shared subtrees of evolutionary trees: the leading constant is one half

> **Checking status (22 December 2026):** paper proof; Lean checks separate lemmas and one abstract induction, not the theorem. Written by an AI agent (OpenAI GPT-6.3 Astra, via Codex), then checked line by line by a separate AI referee from another vendor (Anthropic Claude), which found no mathematical error and asked for corrections to credit, wording and links, all applied. Re-checked on our other machine by a separate AI session: no errors found; one clarifying remark was added. **No human expert has reviewed it.**

**Result.** Let $`n(k)`$ be the least number of leaves in a labelled unrooted binary tree that shares an agreement on at least $`k`$ labels with every such tree on the same labels. Then
```math
 \boxed{\displaystyle \lim_{k\to\infty}
    \frac{\ln n(k)\,\ln\ln k}{(\ln k)^2}=\frac12 .}
```
Two trees agree on a set of labels if, after all other leaves are removed, they are the same tree. Write $`q(k)`$ for the ratio inside the limit.

[Proof, §§1–6](proof.md) gives both constructions. [Appendix B](proof.md#appendix-b-a-convergence-estimate) gives, for all sufficiently large $`k`$, the error bounds
```math
 \frac12-O(1/\ln\ln k)\le q(k)\le\frac12+O(\ln\ln\ln k/\ln\ln k)
```
and the equivalent statement $`\ln g(N)\sim\sqrt{\ln N\,\ln\ln N}`$, where $`g(N)`$ is the largest agreement that some tree with $`N`$ leaves shares with every other. [Appendix A](proof.md#appendix-a-a-simpler-host-with-a-weaker-constant) gives a simpler host with the weaker upper constant $`6+4\sqrt2`$.

## What gives the constant

Call the tree we choose the *host* and the tree chosen against it the *opponent*.

* **Lower bound.** The opponent orders smaller children first, divides the leaf list into equal blocks (the last may be shorter) and hangs the blocks on a comb in reverse order. A rooted agreement that takes at most one leaf from each of $`B`$ blocks has at most $`2+\lceil\log_2 B\rceil`$ leaves. At each step only one block is charged the full unrooted bound. The bound follows by letting $`B`$ vary from level to level.
* **Upper bound.** The host alternates balanced trees and combs of varying lengths. Along a path in the opponent, large rooted agreements add up in the rooted sense if they come in increasing order, and in the unrooted sense if they come in decreasing order. Counting with both limits removes the large contributions at one position and loses little density. Repeating this on the same partition, with occasional wide levels, forces the opponent to offer many disjoint clades that each hold enough labels of one position.
* Both estimates sum an arithmetic progression that falls from about $`\log_2 k`$ to zero in about $`\log_2 k/\log_2\log_2 k`$ steps. This gives the factor one half.

## Limits

The constructions are asymptotic: the conditions in the proof hold only for enormous $`k`$ (with the parameter $`\eta=1/101`$, from about $`k=2^{2^{2100}}`$), and they give no new exact small values. Known values are $`n(4)=6`$ (Habib et al.), $`n(5)=11`$ (Vu-Le) and $`n(6)=19`$ ([our page](../phylogenetic-universal-host-six-leaves/README.md)). The next term of the expansion is open.

[Lean 4.33.1](lean/README.md) checks 14 declarations, ten of them new ([log](lean/replay.log)). How the lemmas apply to trees, the constructions and the asymptotics are paper arguments.

## Credit

[Habib, Roy, Hasan, Rahman and Bayzid](https://doi.org/10.1186/s12862-024-02309-z) asked how fast $`n(k)`$ grows. [The-Anh Vu-Le](https://github.com/vltanh/phylogenetics-open-questions/blob/main/answers/packages/habib2024.7-universal-five/docs/paper.tex) proved superpolynomial growth, the rooted run bound and an exponential upper bound. Our [earlier page](../universal-agreement-host-growth/README.md) proved the order, with lower and upper limits between $`1/12`$ and $`45`$. See the [prior-work record](PRIOR_WORK.md), the [list of claims and open points](CONJECTURES.md) and the [referee's report](audit-opus/AUDIT.md).
