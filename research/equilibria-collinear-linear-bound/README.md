# A linear bound on equilibria when all the masses lie on one line

> **Checking status (22 December 2026):** AI-generated paper proof, checked line by line by AI referees. It has **not** been formally verified, and no human expert has reviewed it. The proof was written by an AI agent (OpenAI GPT-6.3 Astra, via Codex). A first hostile referee from another vendor (Anthropic Claude) found no false step in a longer draft, but listed five steps that were too compressed. Those were written out. A second Claude referee then read the whole repaired proof twice and found no error and no remaining gap. That referee had seen the first report, so the review was not blind. A further blind check on a second machine, by a fresh session of the same model family that wrote the proof, went through every lemma and found every step proved. That session saw only the proof. The argument is long and delicate, and we would welcome a human reader.

**Theorem.** There is an absolute constant $`C`$ with the following property. Take $`n\ge2`$ distinct points $`c_1,\dots,c_n`$ on any one line in the plane, any masses $`m_i>0`$, and any point $`O`$ of the plane. Then
```math
X-O=\sum_{i=1}^n m_i\,\frac{X-c_i}{|X-c_i|^3}
```
has at most $`Cn`$ distinct solutions $`X`$ in the plane.

These solutions are the equilibria of a light particle pulled by $`n`$ point masses and pushed outward from $`O`$ by a centrifugal-type force. The masses sit on a line, but $`O`$ and the particle can be anywhere in the plane.

**What it does not say**
- The constant $`C`$ is not computed, and the proof gives no way to compute it.
- Degenerate equilibria are included, but each one is counted once, not with multiplicity.
- Masses that do not lie on a line are not covered. The general conjecture stays open.

## The question

Arustamyan, Cox, Lundberg, Perry and Rosen study this problem for masses anywhere in the plane. They prove an upper bound that grows exponentially in $`n`$ and write: "We conjecture that the maximum number of equilibria grows linearly with the number of point masses." This page proves linear growth in the special case where all the masses lie on one line. [arXiv:2106.11416](https://arxiv.org/abs/2106.11416) · [J. Math. Phys. 62, 112901 (2021)](https://doi.org/10.1063/5.0060237)

## Prior work (checked 22 December 2026)

- **The line passes through $`O`$: already known.** On 1 December 2026 Zzzaurak posted a proof of the much sharper bound $`n+3`$ for this case, reported as checked in Lean, on the Left to Solve board. The same note shows that at most one equilibrium has total weight $`\sum m_i/|X-c_i|^3`$ below 1. When $`O`$ is off the line, that means at most one equilibrium on the same side of the line as $`O`$. [Notes 907201 and 907412](https://lefttosolve.com/api/desk/board?problem=arxiv-2106.11416)
- **What is new here, as far as we found:** a bound that stays linear, with one constant, when the line misses $`O`$ by any distance, however small or large.
- **Finiteness** for any positions in the plane is due to [Zhou](https://arxiv.org/abs/2611.33570) and [Chandler](https://doi.org/10.5281/zenodo.24700004). Neither gives a linear bound.
- **Our related page:** the exact count $`n+1`$ or $`n+3`$ for a line through $`O`$. [planar-equilibria-collinear-sharp](../planar-equilibria-collinear-sharp/README.md)

Citation searches can miss unindexed work. If you know an earlier proof, please open an issue and we will credit it.

## How the proof works

The full argument is in [proof.md](proof.md). It assumes the bound fails and looks at a sequence of worse and worse examples.

1. **Localize (§2).** Every gap between masses holds at most two equilibria close to the line. The others fit into $`O(n)`$ small squares, so failure means some square holds more and more equilibria.
2. **Complexify (§§3–4).** Treat $`x+iy`$ and $`x-iy`$ as independent variables. The crowded equilibria then lie on a complex curve on which the remaining force is exponentially small in their number $`k`$.
3. **Measure the cost (§§1, 5–7).** An energy integral bounds the number of small disks needed to cover the relevant part of the curve by $`o(k)`$.
4. **Contradiction (§8).** Green's identity on the curve says the exponential smallness needs a cost of order $`k`$.

## Evidence, not proof

The second referee wrote its own root counter and searched 9,676,722 configurations with $`n=2,\dots,12`$. No configuration had more than $`3n-1`$ equilibria. The first referee had found 23 for $`n=8`$, which is also $`3n-1`$. This is an observed ceiling from a floating-point search. It is not a proved bound, and small cases cannot confirm linear growth. Several of the analytic estimates were checked only by reading, not numerically. The report lists them. [Referee report and programs](audit-opus/AUDIT.md)

## Use of AI

The proof was found and written by an AI system (OpenAI's GPT-6.3 Astra). Anthropic's Claude refereed it and wrote this page. The work was directed by Finnegan Norris, who takes responsibility for the content. Please cite Arustamyan, Cox, Lundberg, Perry and Rosen for the problem, and Zzzaurak for the case of a line through $`O`$.
