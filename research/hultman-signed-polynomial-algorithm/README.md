# Signed circular Hultman distributions in polynomial bit time

> **Checking status (21 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex) in a deep run, then attacked by an independent, deliberately hostile AI referee from a different vendor (Anthropic Claude) with its own code, plus a web prior-work audit. Not yet re-checked on our second machine, and not checked by any human.

**What this is, and prior work (21 December 2026). Read this first.** An explicit polynomial-time algorithm, with a complexity analysis, for the signed circular Hultman distributions and the joint histogram of odd half-lengths and residues mod 3. **This is not the first polynomial route.** [Alexeev–Pologova–Alekseyev (arXiv:1503.05285)](https://arxiv.org/abs/1503.05285) already enumerate signed circular genomes by full cycle type. [Vassilieva's near-hook zonal formula (arXiv:1111.6215, Theorem 5)](https://arxiv.org/abs/1111.6215), via [Kanunnikov–Vassilieva](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v23i1p53), gives a short route to polynomial time. [Grusea–Labarre](https://arxiv.org/abs/1104.3353) do this for total cycle counts. New here is only the explicit degree-lowering algorithm for these joint statistics. An independent [Opus referee](audit-opus/AUDIT.md) re-implemented the formulas from the proof. They match brute force over all genomes for n ≤ 10 (185.8 million at n = 10) and the earlier tables through n = 64, and the timings fit polynomial growth. Unpublished.

**Proved for every \(n\ge1\).** [The paper proof](proof.md) gives both requested signed distance distributions and the full joint histogram of odd half-lengths and the two nonzero residues modulo 3. It also gives polynomial-time evaluation of any one prescribed cycle type. Moves rematch at most \(k\) edges and intermediate genomes have no chromosome-count constraint.

[Two derivations](proof.md) give the normalization, one by contraction and one by gene insertion. The key is to represent a part of size \(j\) by \(x^j+y^j-2z^j\). Summing the known matching contraction over all possible root components with their size weights allows one differential operator to do every contraction at once. A degree-\(m\) layer then has just \(\binom{m+2}{2}\) monomials. The exponential formula for the marked count factors into three one-variable series. No partition table is needed.

For one requested size, the dense algorithm takes \(O(n^4)\) integer operations for the two distance rows together, or \(O(n^8)\) for the stronger trivariate output. The proof bounds all integers, including before division and during cancellation, by \(O(n\log(n+1))\) bits. With indexed memory, schoolbook bit bounds are \(O(n^6\log^2(n+1))\) and \(O(n^{10}\log^2(n+1))\), respectively. Sequential bit complexity is polynomial as well.

## Reproduce

Run from this directory. All Python computations use only the standard library. These commands use the resource limits for the current workspace.

```sh
systemd-run --user --scope -q -p MemoryMax=8G taskset -c 0-3 python3 -B signed.py 64
systemd-run --user --scope -q -p MemoryMax=8G taskset -c 0-3 python3 -B signed.py 12 --joint
systemd-run --user --scope -q -p MemoryMax=8G taskset -c 0-3 python3 -B verify.py
export FC="$HOME/lean/formal-conjectures"
systemd-run --user --scope -q -p MemoryMax=8G taskset -c 0-3 sh lean/run.sh lean/Kernel.lean
```

[The reference program](signed.py) prints \(n,k\) followed by the row from distance zero. The joint option additionally prints \(n\), the word `joint`, \(o,r_1,r_2\) and count for every nonzero entry. Use `--all` to include all smaller positive sizes.

## Verification and limits

* [Lean 4.33.1 with Mathlib](lean/Kernel.lean) proves the central contraction identity over three-variable integer polynomials for arbitrary lists and all iteration counts, the monomial recurrence, and the factorial normalization assuming the weighted matching recurrence. See [the formal statement and its scope](lean/README.md). The graph interpretation, generating-function argument and bit bound are paper proofs. The Python implementation is tested separately.
* [The verifier](verify.py) passed exhaustive rooted words through 8, shortest paths over all matchings through 6, all 28,628 supplied signed type counts through 30, and every one of 1,845 signed distance cells through 64. It independently evaluates the monomial quotient formula without prefix sums, checks the joint enumerator through 30 and recomputes [the 2,625 nonzero joint entries at 64](certificates/joint64.tsv), comparing both projections to the base rows. [The certificate generator](make_joint.py) prints that file to standard output. The algorithm shares the mathematical contraction with the base verifier. Literal enumeration and shortest paths give separate small checks.
* [The time-limited prior-work check](PRIOR_WORK.md) found no earlier solution to the stated bit-complexity problem. Access to the OpenAlex citing list was rate limited. No claim of absolute priority is made. [CONJECTURES.md](CONJECTURES.md) records the status of the patterns and approaches considered.

## Approach status

The proof uses no unproved conjecture. A preliminary normalization that weighted the distinguished occurrence by \(2j\) was incorrect. The single-factor and pair coefficients force weight \(j\), and the factor 2 occurs once at the initial functional. The proposed zonal Pieri construction was unnecessary and remains unevaluated. The prior algorithm on individual partitions is useful as a test oracle but does not give the required bit bound.

**Remark: every break size (21 December 2026).** The same approach gives the full signed circular k-break distance table H_k^h(n,d) in n^{O(k)} bit operations for each fixed k. Since k-break distance is ⌈(n − s)/(k − 1)⌉, a function of the cycle type alone, this is a routine extension of the cycle-type enumeration of Alexeev–Pologova–Alekseyev, and we do not claim it as a separate result. An independent referee matched it against a breadth-first search on 27 tables (every k for n ≤ 6) and an independent recurrence up to n = 32.
