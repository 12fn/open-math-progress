# Open questions

None of this is used in the [proof](proof.md). We have no answer to any of these, and only the evidence named here.

## 1. Rounding errors

The theorem is about exact arithmetic. The determinants can be very large, about $`10^{178}`$ in size in Example 1 of the seasonal paper at $`n=150`$. How many digits are needed to get $`\varphi(0)`$ to a given accuracy?

* **Proved:** the inverse matrices have row sums, in absolute value, of at most 1 for full rows and 2 for differences ([proof.md](proof.md), §4). So a small error in the right side stays small.
* **Not known:** a bound for the errors made while computing the rows themselves.

## 2. Uncertain claim data

Claim probabilities are estimated in practice. For two seasons the mean enters too. How much can $`\varphi(0)`$ change if the probabilities change a little? We have not studied this.

## 3. A computable stopping rule

The error at step $`n`$ is at most $`\varphi(n+d-1)-\varphi(n)`$ ([convergence.md](convergence.md), A2), but this uses the unknown $`\varphi`$. Is there a bound that uses only the claim probabilities and works for heavy tails? In the example with infinite variance the first value is still off by about 0.009 at $`n=400`$.

## 4. Strict growth for premium three

Conjecture 2 of [Grigutis and Šiaulys (2020)](https://doi.org/10.3390/sym12122111) also asks, for premium three, whether $`0<\dot D_n<\dot D_{n+1}`$ and $`\ddot D_{n+1}<\ddot D_n<0`$. Here $`\dot D_n`$ is the determinant of the coefficient rows $`n,n+1`$, and $`\ddot D_n`$ that of the rows $`n,n+2`$.

* **Reported by ricnov:** $`0<\dot D_n\le\dot D_{n+1}`$. The rows are those of [MathOverflow 217457](https://mathoverflow.net/questions/217457) with zero claims in the first two seasons and claims $`Z`$ in the third, so the [note of 28 November 2026](https://lefttosolve.com/api/desk/board?problem=mo-217457) applies. Our lemma gives the determinant of the differences, not this.
* **What fails:** strictness for zero claims, where $`\dot D_n=1`$ and $`\ddot D_n=-1`$ for every $`n`$.
* **Open here:** for which laws the strict inequalities hold, and any statement about $`\ddot D_n`$. We have not searched for later work on this.

## 5. The sign in the journal version

We could not read the journal version of the seasonal paper. We do not know which sign it prints for the matrix in (8).
