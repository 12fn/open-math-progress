# What the Lean statements represent

Run `FC=~/lean/formal-conjectures ./lean/verify` from the workspace root. The runner reads the installed toolchain and Mathlib dependencies from FC, builds in this directory, uses two Lean threads, and runs no package updates. The checked version is Lean 4.33.1. The script validates the printed dependency lists. Large reductions use `decide +kernel`. No external table or Python computation enters Lean.

## Equation (1.3)

The declarations are in namespace `AndrewsUncu`. The notation and numbering below refer to [proof.md](../proof.md) and [the paper](https://arxiv.org/pdf/2609.37920v1#page=2).

| File and declarations | Meaning |
|---|---|
| [Product.lean](Product.lean), series, A, EO | Truncate $\prod_{s\ge1}(1+X^s)^2$ at part size $t$ to compute $A(t)$. The lemma stable proves independence of larger cutoffs. EO vanishes on odd arguments and equals $A(t)$ at $2t$. Substitution $X=q^2$ gives (1.3) by $1+q^{2s}=(1-q^{4s})/(1-q^{2s})$. |
| Product.lean, a, digit, packed, read_correct | $a(s)$ is supported on $s=12t+1$. Integer evaluation at $2^{400}$ with reduction modulo the 193rd power of the base computes degrees 0 through 192. The mass bound $`4^{192}<2^{400}`$ and the digit lemma exclude carries. |
| [Box.lean](Box.lean), term, C, scan, box | The exact sum (1) runs through $1\le d\le m+n$, sufficient for positive arguments. The recursive evaluation is proved equal to that sum in range. The kernel checks all eight rows through index 48. Symmetry and support are proved generally. |
| Box.lean, RowBound, vanish | RowBound is implication (4). Given it, vanish proves (5) by applying it twice. |
| [Conjectures.lean](Conjectures.lean), prime_row, prime_square, iterate, translate | Extracts the two divisors of a prime, checks the multiplier using residues mod 64, iterates, and converts back to even arguments. Theorems conjecture_6_1 through conjecture_6_3 take RowBound explicitly. All variables are natural numbers. Primality, strict inequalities, residue conditions and the range of $r$ occur in the statements. Division is natural division. The lemmas square, even_power, shift and translate justify the shifts. |
| [Eta.lean](Eta.lean), minus, plus, unitPart, P, D | $P(j,n)=[q^{n/12}]P_j$. With $E=\prod(1-X^s)$, $V=\prod(1+X^s)$, the unshifted product for $P_j$ is $E^{32} V^{-32} V^{2j}$, since $E(X^2)=E(X)V(X)$. Only factors $s\le (n-j)/12$ affect the requested coefficient, also for inverse series with constant term 1. Thus $P(1,n)=b(n)$ and D is exactly (3). |
| Eta.lean, lift_congruence, reduce_D, rowBound_of_expansion | The proof of (2) here squares a congruence between $1-X^s$ and $1+X^s$ five times, then cancels the unit $V^{32}$ in series over $\mathbb Z/64$. From the exact integral expansion of D it derives RowBound by triangularity. |
| [Main.lean](Main.lean), interpolate, from_exactBound, all_three | Interpolation over the integers, followed by the previous results, proves the three statements together given ExactBound. |

**Explicit missing Lean proof.** ExactBound says that, for $m\equiv7,11\bmod12$, any integer linear combination of $P_1,\ldots,P_{48}$ matching $D(m,n)$ at $1\le n\le48$ matches it for all $n\ge1$. There is no modulus in this hypothesis. It is proved mathematically in §§2–3 of proof.md. The triangular leading terms force coefficients outside the appropriate four indices to vanish. The transformation and cusp analysis, the analytic Fourier-series argument and the compact modular curve argument are outside the Lean verification. The alternative level-288 route in §6 is also on paper. The dependency report for all_three is for a **conditional theorem**, even though no undeclared assumptions occur. No claim of a fully formal proof of the product congruences is made.

## Counting description after (1.3)

The namespace `Literal` is separate. In [Partitions.lean](Partitions.lean), Valid n n false is the predicate on lists of positive parts with sum $n$ and cap $n$. Pairwise comparison requires nonincreasing order and, after an even part, only strictly smaller even parts. Thus the evens do not repeat and are all below every odd. Conversely those two conditions on a nonincreasing partition imply the pairwise predicate. The cap $n$ excludes no such list. The empty partition is included at zero.

In [Literal.lean](Literal.lean), count either skips the cap or uses it as the next part. An even cap, once used, forces all subsequent parts to be smaller and even. An odd cap can be reused until an even part has been taken. Every step decreases the remaining sum plus the cap. The theorem literal_card proves that the finite set of exactly the valid lists has cardinality L, the initial call with fuel $2n$. The kernel checks counts and concrete witnesses. The three literal_6_i_false theorems negate the paper formulas with L substituted for EO and have no hypotheses.

