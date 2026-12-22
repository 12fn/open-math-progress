SOUND WITH FIXES

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*

> *Editor's note: `EXTENSION.md`, the referee's own notes, is not published as a file. Its proved results are in [`orbits.md`](../orbits.md) and [`checks/steady_states.py`](../checks/steady_states.py). Since this report was written, a second AI session has rechecked the orbit proofs with a separate program and has also proved the attracting cycles, which the referee had only as numerical results or did not have. Long blocks of replacement text are shortened to notes in square brackets.*

No mathematical error found. Both headline claims are true, and both are stronger than stated. The fixes are one reproduction step, one definition that should be spelled out, and wording that undersells the results.

Referee: Claude (AI). This is not a human review. Own programs only; none of the folder's code was imported. Extra results are in `EXTENSION.md`.

## Verdict per claim

| Claim | Verdict |
|---|---|
| Model, rate numbering, Table 1, conservation laws, class | Match the paper (arXiv v2), checked entry by entry |
| Both quotations | Verbatim. Neither carries a restriction that RESULT.md omits |
| Theorem A (local stability does not imply global stability) | **Correct.** Rederived independently |
| Theorem B / Conjecture 6.2(1) | **Correct.** Rederived independently, both spectral arguments checked |
| Lean statement | **Faithful** to Theorem B and to faithfulness.md. Full build passes, three standard axioms only |
| Statements of scope (no cycle proved at Table 1, nothing on 6.1 or 6.2(2)) | Accurate as written |

### Meaning of the words

- "Locally stable": the paper requires every nontrivial eigenvalue to have negative real part. Theorem A meets that.
- "Globally stable": the paper never defines it formally. It uses the phrase for convergence of all trajectories in the class. A second closed orbit in the same class refutes every reasonable reading, including "all positive trajectories converge".
- The question says "any choice of rate constants and total amounts", so it is not limited to Table 1. The answer is no at Table 1 as well (`EXTENSION.md`, section 2).
- The next sentence of the paper says the statement holds in the Michaelis–Menten limit. That is a statement about a reduced model, so Theorem A does not contradict it.
- "K_tot arbitrarily large" could mean an unbounded set of values or all large values. Theorem B proves the second, stronger one.

### Theorem A, recomputed

- The nine-species characteristic polynomial, taken exactly from the paper's equations, reproduces both coefficient vectors c0 and c1.
- Exact Sturm counts in t = 1/u: the first four Hurwitz determinants have no positive root; the fifth has exactly one, and it is simple. So there is one simple imaginary pair, and the other four eigenvalues are about -4042.6, -342.2, -77.4 and -0.628.
- u* = 0.0727357077229511..., omega = 0.153361731608...
- Re lambda'(t*) = 0.000850096648465 > 0.
- Interval arithmetic with a different textbook route (real centre manifold, then the Guckenheimer–Holmes cubic coefficient): a = 0.128429585129607, which equals Re G21 / 8. Unit-vector l1 = 3.28792248515518. All stated bounds hold.
- Side: cycles sit at t < t*, that is u > u*, where the steady state is stable. Correct.
- Along the curve only k1 = 300/u and S = u + 7441/100 change; K = 1201/100 and P = 2011/1000 are fixed. For a fixed u the steady state and the cycle have the same totals, so they are in the same class. Positivity is inherited from the steady state for small cycles. Correct.

### Theorem B, recomputed

- The limiting quintic and its Hurwitz determinants agree exactly. Its unstable roots are 0.0128060 +- 1.3482322 i.
- One eigenvalue runs off to minus infinity as K grows. Dividing the determinant by k and applying Rouché on a small disc in the open right half-plane handles that correctly.
- The Hurwitz perturbation remark (fourth determinant negative forces a root with strictly positive real part) is correct.
- The reflected-point argument is correct: |F(R)| < |F(L)| is impossible if every root has nonpositive real part.
- Sharp version: the steady state is stable for K < K_c and unstable for **every** K > K_c, with K_c = 11.69663268941954... (exact Sturm count).

### Lean

`verify.sh --lean` was run on a scratch copy and passed: check PASS, all 11 corruptions rejected, build succeeded, axioms propext, Classical.choice, Quot.sound, peak memory about 2.5 GB. I compared the State, Steady and Growing definitions with the paper's equations line by line. Quantifiers: there is K0 > 0 such that for all K > K0 there is a positive steady state, unique among nonnegative ones, with a nonzero growing mode. The kernel theorem is about the linearisation, as faithfulness.md says.

## Findings, most serious first

**1. The Lean step fails as documented if Lean is not on PATH (reproduction).** On this machine `bash verify.sh --lean` stopped with "taskset: failed to execute lean". It passed with the elan directory added. In RESULT.md, after "a built Mathlib checkout specified by FC", add:

[A sentence saying that `lean` must be on PATH. Applied in README.md.]

**2. State the meaning of "globally stable" (clarity).** In RESULT.md, section 1, after "Starting on the orbit disproves global attraction.", add:

[A sentence stating the reading used, and that weaker readings are refuted as well. Applied in README.md.]

**3. Theorem A gives no single parameter value (weaker than necessary).** The text is honest about this, but any summary that says "at explicit rates there is a cycle" is not supported by proof.md: it gives an explicit family and a one-sided interval of unknown width. An explicit point is now available. [If the extension is adopted, replace the sentence on the unknown width by a statement of the certified orbit at u = 37/500, with its totals. Otherwise leave it and do not claim a cycle at explicit rates. The extension was adopted, see README.md and orbits.md.]

**4. The stable side is understated.** proof.md, end of section 2.1. Replace "Consequently the equilibrium is a hyperbolic sink for $`t<t_*`$ sufficiently close." with:

[The same sentence, followed by the exact Sturm count: a sink for every 0 < t < t*, unstable for every t > t*. Applied.]

**5. Theorem B can carry a number.** proof.md, Theorem B, after "is unstable.", add:

[K_0 = 11.7 works, and stability changes exactly once, at K = 11.69663268941954... Applied.]

**6. The rates in Theorem A look artificial (presentation, not an error).** k5 = 7500 and k1 about 4125 invite the reply that the example is unphysical. That objection fails: there is an example with every rate within a factor of two of Table 1 and a clearly visible second attractor (`EXTENSION.md`, section 3), and a thin window exactly at Table 1 (section 2). I would lead with the first.

## Not checked

- Novelty, prior work, the literature search, and whether links are live.
- The journal version. I compared with arXiv v2 only.
- The authors' supplementary Mathematica files.
- The Hopf theorem, Routh–Hurwitz and Rouché themselves. They are standard and were used as such.
- Mathlib internals and the Lean kernel.
- audit.py, citing.py, extra.py, derive.py, and the folders with the literature search.
- The other session's simulation. My own integrations agree with its account: small disturbances decay, larger ones settle on a sustained oscillation, and the instability holds for K = 20 to 100000.
