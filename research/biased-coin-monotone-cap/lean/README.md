# Kernel check and correspondence to the design

Run from the parent directory with the pinned Lean toolchain and a built Mathlib, by default the one in a formal-conjectures checkout at `$HOME/lean/formal-conjectures`.

~~~bash
bash lean/run.sh
~~~

The default FC is set inside the script. Each module is recompiled in order. All six printed declarations should report only propext, Classical.choice and Quot.sound. The larger recursion and heartbeat limits in Table apply to one closed computation using kernel reduction. No external certificate or native decision procedure is trusted.

## Universal cap

* [Inward.lean](Inward.lean) uses the probability $`q(s)`$ of a positive sign on **signed** states. It belongs to $`[0,1]`$, satisfies $`q(-s)=1-q(s)`$, and is at most $`1/2`$ on positive states. Thus $`q(0)=1/2`$ and the paper's $`p_k=1-q(k)`$ for $`k>0`$. No monotonicity is assumed. The expectation of a future state function is computed by iterating P. A inserts the first step as a factor.
* The proof of the sign lemma avoids division at deterministic levels. For state mass $`m_t(k)`$, the auxiliary flow is
  ```math
  F_t(k)=m_t(k-1)q(k-1)q(k)-m_t(k+1)(1-q(k+1))(1-q(k)).
  ```
  It obeys $`F_{t+1}=P F_t`$, vanishes at 0 and stays nonnegative on positive states. The signed mass in the paper at step $`t+1`$ is $`2F_t(k)+(1-2q(k))m_{t+1}(k)`$. Expanding on the finite reachable interval gives **sign_test**.
* [Cap.lean](Cap.lean) uses **Inward.avg**, the recursive sum over the actual two branches at every trial. At horizon zero the continuation is the all-zero path. Pushing a sign prepends it, so the first $`n`$ entries are the assignments indexed from 0. The matrix **Inward.C** subtracts the product of means. The initial state for this matrix is 0. The step-terminal identity supplies the nonnegative row sums. **Inward.bound** proves the quadratic inequality on all vectors and **Inward.cap** bounds every real eigenvalue. The path recursion and some elementary proof steps adapt the Lean files of the constant-coin page.

## Refutation

* [Table.lean](Table.lean) computes two natural-number numerators for the agreement score $`H`$ in §A. With $`t`$ assignments made, $`k`$ of them positive, the state is $`2k-t`$. The plus numerator is 99 at state at least 14, 101 at state at most $`-14`$, and 100 elsewhere, with denominator 200. A row is indexed by $`k=0,\ldots,t`$. Its two children have adjacent indices. The first and second moment tests are **computation**. The norm and absolute weight sum are checked by **nums**.
* [Refutation.lean](Refutation.lean) proves the probability correspondence and the polynomial identity for a real shift of the weighted sum by induction. **Delayed.valid** proves monotonicity, range and maximum bias. **Delayed.refutation** is a strict variance inequality.
* [Example.lean](Example.lean) connects that recursion to the same **Inward.C** as the cap. **Delayed.monotone_failure** includes the profile conditions, their relation to the signed rule, the greatest bias, and existence of a real covariance eigenvalue above $`1+M`$ at length 240. The eigenvalue implication uses the spectral theorem applied to $`(1+M)I-C`$.

The stationary results, strictness statements, small-ceiling asymptotic theorem, numerical enclosures and the other examples are outside the Lean claim.
