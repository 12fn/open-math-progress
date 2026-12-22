# The largest resonance-weighted Kirchhoff index at every ring count

> **Checking status (22 December 2026):** paper proof with a computer-checked finite part, not in Lean. Written by an AI agent (OpenAI GPT-6.3 Astra, via Codex), then attacked by a separate AI referee from another vendor (Anthropic Claude), which found no error in the main results and asked for corrections to the credit and the wording, all applied. Re-checked on our other machine by a separate AI session with its own code: it read the whole proof, reran the finite part and tested every system up to ten hexagons, and found no error. It did not reopen Din's paper or check priority. **No human expert has reviewed it.**

**Theorem, with a computer-assisted finite part.** [The proof](proof.md) answers the maximum question in [Din, MATCH 97, §8(1), p. 586](https://match.pmf.kg.ac.rs/electronic_versions/Match97/n2/match97n2_561-588.pdf#page=26), "identify the maximum of $\mathrm{RKf}_p$ over $`\mathcal B_h`$", where $\mathcal B_h$ is the family of catacondensed benzenoids with $h$ hexagons. The other half of §8(1), Din's linear-acene minimum, is [false, already at $`h=4`$](../resonance-kirchhoff-din-open-problem-1/README.md), and the true minimum is not determined here. Benzenoids with internal vertices are outside the question and outside this theorem. The case $h=3$ already follows from Din's Table 1.

For the uniform perfect-matching probabilities as conductances, there is **one maximizing graph up to isomorphism at every $`h\ge3`$**.

Put $H=h-1$. Attach straight runs of
```math
\lfloor H/3\rfloor,\quad \lfloor(H+1)/3\rfloor,\quad \lfloor(H+2)/3\rfloor
```
additional hexagons on alternate edges of a central hexagon. For $h=3$ the empty arm gives phenanthrene. From $h=4$ on the maximizer is the balanced three-arm starphene without exceptions. All arm permutations are equivalent. The same rule holds for abstract trees of hexagons with disjoint fusions and no extra identifications.

The exact maximum is (12) of [the proof](proof.md) at these lengths, equivalently the second return value of [base/formula.py](base/formula.py) at that triple. This is a finite expression in ladder sums and inverse-matrix entries, evaluated by a short recurrence. It is not a closed form in $h$. It grows as $32h^5/243+O(h^4)$. We [released the same maximiser for all sufficiently large $`h`$](../resonance-kirchhoff-din-open-problem-1/maximum.md), without a threshold, on 21 December 2026. New here are the explicit cutoffs and the finite check, which together give every $h\ge3$.

| Rings | Arm lengths | Maximum |
|---:|---|---:|
| 3 | 0, 1, 1 | $12057/26$ |
| 4 | 1, 1, 1 | $15921/14$ |
| 5 | 1, 1, 2 | $14925432233/6500970$ |

## Proof and checks

Constraining each column to a common voltage leaves paths linked by triangles. The optimal currents in this simpler graph give an upper bound as well, after accounting for voltage differences within columns. Keeping one unit of length reserved per segment makes the product estimate effective. For stars a second difference of the harmonic rail sum controls the loss in terms of the excess arm variance.

| Class | Analytic proof | Exact finite comparison |
|---|---|---|
| At most one turn or branch, including straight chains | $h\ge118$ | 47,267 unbalanced triples with $6\le h\le117$, including empty arms |
| At least two turns or branches in total | $h\ge121$ | All tree structures and segment lengths for $6\le h\le120$ by the upper bound recurrence (13) |
| Any | | Direct matching counts and verified grounded inverses at $h=3,4,5$ |

The finite proof compares exact rational values or proved upper bounds with the exact balanced value. No automatic check here compares the multiple-node bounds with true index values. That was done separately in [the audit](audit-opus/AUDIT.md) for every tree with at most nine rings. The second computation reproduces the [integer bounds](bounds.txt) using Python integers and checks all 118 balanced values against a separate determinant formula. See [verify.log](verify.log).

From this directory, using Bash, GNU C++17 with the undefined-behavior sanitizer, and Python 3.10+ with its standard library, run

~~~sh
systemd-run --user --scope -q -p MemoryMax=8G bash run.sh
systemd-run --user --scope -q -p MemoryMax=8G python3 -B audit.py
~~~

The proof is mathematical prose plus reproducible computation. The new extremal theorem has not been formalized in Lean, and no human has refereed it. [Prior work](PRIOR_WORK.md) records what was known and where we looked. [Conjectures](CONJECTURES.md) separates the unresolved local inequalities from the theorem.
