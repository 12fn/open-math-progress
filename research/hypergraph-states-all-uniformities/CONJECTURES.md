# Patterns and evidence

All supported patterns used for the requested classification have proofs. No unproved conjecture is needed. Section numbers refer to [proof.md](proof.md).

| Status | Pattern | Evidence |
|---|---|---|
| Proved | Only $`k=2`$ has a plateau, on all classes from $`N=2`$. More generally equality on a class for periodic phases requires Fourier support in an antipodal pair, which suffices on every class. | §§3–4, 7. All eight plateau rows in [table.csv](checks/table.csv) have $`k=2`$. |
| Proved | Except at powers of two and $`k=h+1`$, the only center of maximal Fourier modulus is $`j=0`$, where $`h=D/2`$. The exceptions have the conjugate pair $`\pm1`$ for powers, the two real centers for $`h+1>3`$, and all four at three. | §5, with the comparisons in §§6–7. Exact DFT check for every $`k`$ from 2 to 32. |
| Proved | For non-powers the leading cosine is $`\cos((N-k+1)\pi/D)`$, with an absolute value for $`k=h+1`$. At powers above two the sign away from zero is opposite that of $`\cos(2(N+1)\pi/D)`$. | §§6–7. Exact arithmetic gives 650 negative and 762 positive $`b=0`$ rows. |
| Proved | Vanishing of the indicated cosine gives a positive $`b=1`$ term. Same-base ties favor the slope. | §§3–7, [Lean limit proof](lean/Local.lean), 68 such winning classes and 40 individual same-base competitions in the finite check. |
| Proved | At the zero-frequency center for non-powers the slope is eventually zero exactly on $`N\equiv k-1\bmod D`$. The tied real center when present obeys the same test. The power-of-two slopes above two are eventually nonzero. | (11)–(13). §6 also gives the exceptional losing slopes at three. The reader found 80 identically zero slopes over 1,872 disks. |
| Proved | A real product eventually suffices for each fixed non-power. At each fixed power of two above two all real products eventually fall short. | Strict concavity in §3 and conjugation in §7. |
| Proved | At $`k=h+1`$, X lengths give the exact endpoint eventually, Y lengths the squared-slope rate. | §8. Stronger all-length results for $`D\ge16`$ are in the supplied [X](base/base/proof.md) and [Y](base/proof.md) work. |
| Proved | The uniform cutoff for the table over all $`h\le k<D`$ has a $`\log D+\log\log D`$ term and the boundary ratio in (15). | §9, paper proof. |
| Disproved | The equivalence stays uniform for arbitrary $`k`$ as soon as $`N/D^2\to\infty`$. | §9.3. The $`h+1`$ family near cancellation has a nonunit limiting ratio. The $`D-1`$ family on a cancellation class can have a divergent ratio. |

**Scope.** The first correction and eventual plateaus do not by themselves give an exact optimum for every finite $`N`$ or a smallest onset for individual asymptotic comparisons. No assertion about such a formula is made.
