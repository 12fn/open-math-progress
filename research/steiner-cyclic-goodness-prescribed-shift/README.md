# Exact price of a prescribed shift

> **Checking status (21 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex) in a deep run, then attacked by an independent, deliberately hostile AI referee from a different vendor (Anthropic Claude) with its own code, plus a web prior-work audit. **Re-checked on our other machine** (21 December 2026) by a separate AI session: the constructions rebuilt from the prose and tables without our generator, checked for every t from 2 to 1000 (v up to 18,015) in residues 9 and 15 and every shift prime to 3, which is 7,013 order–shift pairs, plus a Lean rebuild. Not checked by any human.

**Scope, prior work and significance (21 December 2026).** This is a short note refining our [exact cyclic-goodness formula](../steiner-cyclic-goodness-exact-formula/README.md) U(v) = ⌊(5v+19)/18⌋, v ≥ 37. Among Steiner triple systems invariant under x ↦ x + s in their natural cyclic order, the maximum window length is U − 1 in exactly three cases and U otherwise:
- s = 1 with v ≡ 9 (mod 18);
- s = 1 with v ≡ 15 (mod 18);
- s = 5 with v ≡ 15 (mod 18).

**Prior work.** [Blackburn and Etzion, Theorem 12](https://arxiv.org/pdf/2001.09103v3#page=21) give cyclic (shift-1) systems that are (v+3)/4-good on an infinite family. [Erskine and Griggs](https://arxiv.org/pdf/2204.02732#page=7) compute the cyclic systems at orders 13–21. A related complementary-window viewpoint appears in [XunDi Bai's *Sliding blocking sets in finite planes* (Zenodo, 15 December 2026)](https://doi.org/10.5281/zenodo.25226570). We found no statement of the full prescribed-shift formula.

**Verification.** An independent [Opus referee](audit-opus/AUDIT.md):
- re-derived the short-orbit weight bound and confirmed that it fires only in those three cases;
- rebuilt and checked the constructions for all 559 (v, s) pairs with 37 ≤ v ≤ 420, and 153 more pairs up to v = 2067;
- confirmed by exhaustive SAT that no cyclic system attains U at v = 45, 51, 63 and 69;
- re-implemented the signed-boundary gluing identity.

**The s = 5 loss** (first case v = 105), where the referee's SAT run timed out, was confirmed on our other machine for every exceptional pair with v ≤ 399, including s = 5 at v = 105, 195, 285 and 375. That check enumerates the proof's weight argument exactly; it is not a separate method. Lean covers only the colour-key counts. Unpublished.

**Proved for every pair in [TARGET.md](TARGET.md).** Let $v\ge37$, $v\equiv1,3\pmod6$, $s$ any positive divisor of $v$, and $U=\lfloor(5v+19)/18\rfloor$. Among Steiner triple systems invariant under addition of $s$, the greatest $K$ for which every cyclic window of length $K$ is free of whole triples is

```math
L(v,s)=\begin{cases}
U-1 & s=1,\quad v\equiv9,15\pmod{18},\\
U-1 & s=5,\quad v\equiv15\pmod{18},\\
U & \text{otherwise}.
\end{cases}
```

The [proof](proof.md) uses the supplied [base theorem](base/proof.md) and exact, solver-free checks of the [new construction tables](cert/). The short-orbit weight test detects all losses. For the other shifts the key step is a signed boundary identity allowing the same color lists to be combined at arbitrary lengths. Lengths 3 and 7 work in residue 9, lengths 3 and 10 in residue 15, with separate certificates at a few shifts and small orders.

**Additional result.** In residues 9 and 15, for every $s$ prime to 3, a maximizing system can have exactly the multiples of $s$ as its preserving translations. The [corollary](proof.md#exact-translation-subgroups) uses the minimum possible number of short orbits, $s\bmod3$.

## Verification and witnesses

Run from this directory with Python 3. The three universal checks are [verify.py](verify.py), [check9.py](check9.py) and [check15.py](check15.py). They use exact integer arithmetic and need no search packages.

~~~bash
bash scope.sh bash -ec 'cd base && python3 -B certify.py && python3 -B check_text.py'
bash scope.sh python3 -B verify.py
bash scope.sh python3 -B check9.py
bash scope.sh python3 -B check15.py
bash scope.sh python3 -B check.py
~~~

These passed. The additional [generator check](check.py) tests all 6,559 order–divisor pairs for 1,188 orders from 37 through 3,597, developing the full block set for the 466 pairs through 357. It is a cross-check on the unbounded proof.

For example, run `python3 -B design.py 123 41 --length` for the value 35, `python3 -B design.py 123 41` for starters, or add `--all` for the 2,501 blocks. Starter columns give step, number of translates and three points. Add nonnegative multiples of the step starting at zero and reduce modulo the order.

The new result is a paper proof with certified computation. [Lean 4.33.1](lean/README.md) also checks the normalized key counts for all eight color files, including the two proofs for arbitrary sums of lengths. The remaining parts of the prescribed-shift theorem are justified in the paper and exact Python checks. With the installed Mathlib build, run the combined [reproduction script](reproduce.sh) via `bash scope.sh bash reproduce.sh`. [Verification output](verified.txt) and [search notes](discovery/README.md) are included.

See the [prior-work screen](PRIOR_WORK.md) for limitations on coverage. No priority claim is made.
