# How small can a robust failure be?

> **Checking status** — written by an AI referee and checked by one more AI session. No human review. The referee enumerated trees and forests and counted closed components. The AI session building this page checked each step, derived the formulas below and independently enumerated the graphs by integer determinants and second moments. This finite proof is outside Lean.

Use the [fixed restart model](proof.md#1-setting-and-main-results). Count reachable enzyme states only, excluding product. A failure means that the mean is $`A+B/x`$ for all positive rates but the noise test fails. By Theorem 2 it then fails for all positive rates.

**For a fixed restart law, three states suffice and fewer cannot work.** (Restarts that depend on the last release are a different setting. There two switching states with release rates $`fx,gx`$, each keeping its state at release, already have a robust mean $`B/x`$ and, for $`f\ne g`$, a noise curve outside Eq. 23.) If binding and release must be separate in the following sense, **four are necessary and sufficient**. Call a graph free/bound when its states split into free and bound sets, every possible start is free, every substrate edge runs from free to bound, no constant edge runs from free to bound, and every release is constant from a bound state. This includes the [four-state example](proof.md#5-counterexample-with-reversible-internal-edges).

## A three-state example

Start at $`S`$. Switch from $`S`$ to $`B`$ at $`a`$ and back at $`b`$. Switch from $`B`$ to $`C`$ at $`cx`$ and back at $`h`$. Release directly from $`S`$ at $`fx`$. Here binding itself can produce product. There is no separate productive bound state.

Write $`u_i`$ for the expected time spent at $`i`$ and $`H_i`$ for the mean time to product starting there. One release and zero net flow across each reversible pair give

```math
 u_S=\frac1{fx},\qquad u_B=\frac{a}{bfx},\qquad u_C=\frac{ac}{bfh},
 \qquad m=H_S=\frac{ac}{bfh}+\frac{1+a/b}{fx}.
```

Returning from $`C`$ takes mean $`1/h`$ before starting again at $`B`$. Conditioning on the next jump from $`B`$ gives $`b(H_B-H_S)+cx(H_B-H_C)=1`$. Hence

```math
 H_B=m+\frac{1+cx/h}{b},\qquad H_C=H_B+1/h .
```

In $`x^2(2uH-m^2)`$ only $`2x^2u_C H_C`$ contributes to the cubic term. Its coefficient is $`2ac^2/(b^2fh^2)>0`$. With unit constants, substitution gives

```math
 m=1+2/x,\qquad (x+2)^2r=2x^3+7x^2+6x+4.
```

[An independent calculation](checks/branches.py) differentiates the Laplace transform of the release time.

## Exhaustion through three states

Merge arrows with the same tail, head and label. Their sum still ranges freely over all positive constants. Ignore self events that make no product. For $`n`$ states each tail has $`n`$ possible destinations, counting product. Every ordered pair admits four choices, absent, constant, substrate, or both. This gives $`4^{n^2}`$ graphs. For each size of start support use the first that many vertices. Relabelling recovers any other support of that size, and the tests depend only on support.

[The independent program](checks/minimum.py) uses the following exact computation.

1. Set all constants to one. Form $`D=\det M`$ and $`F=\operatorname{adj}M`$ as in [Section 2](proof.md#2-tree-identities-and-the-necessity-of-one-tree-degree). Reject $`D=0`$, since some state cannot reach product. For the support indicator row $`s`$, require every entry of $`sF`$ positive so that every state is reachable. Smaller pruned graphs are checked separately.
2. Read the powers in $`D`$, $`sF\mathbf1`$ and $`sF^2\mathbf1`$. Each is a positive sum over trees, forests or pairs of forests, so no power can disappear when constants or positive support weights change. Evaluation at $`x=65536`$ encodes the coefficients as digits. Each row offers at most six edges. The tree count is at most $`6^3`$, each cofactor counts at most $`6^2`$ forests, and even the pair sum is at most $`3^3 6^4=34992`$. There are no carries.
3. Require a single degree $`d`$ in $`D`$ and degrees in $`\{d,d-1\}`$ in $`sF\mathbf1`$, by Theorem 1. For these graphs a power outside $`\{2d,2d-1,2d-2\}`$ in $`sF^2\mathbf1`$ is exactly a failure by the raw second moment formula. Test every possible free set containing the start support on every failure.

For one state there are 3 valid cases. For two states there are 171 and 216 with one and two possible starts respectively. None fails. For three states the numbers are 211,950, 231,768 and 245,376 in order of increasing support size. **Exactly 24 labelled graphs fail with one specified start**, including 12 with a parallel pair. Both mean coefficients are positive in all 24. None admits a free/bound partition. There are no failures with two or three possible starts.

These counts agree with the [referee's program](audit-opus/minimal_own.py), which lists the failures. Run it from `audit-opus/` with `python3 -B minimal_own.py`. The independent computation is part of `bash verify.sh`.
