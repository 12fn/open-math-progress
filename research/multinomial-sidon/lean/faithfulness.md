# Scope of the Lean proofs

Use the toolchain in `$FC/lean-toolchain` and the existing Mathlib build, with `FC=$HOME/lean/formal-conjectures` by default. From the project directory run `bash lean/compare.sh` followed by `bash lean/check.sh`. The wrapper compiles only in this directory. The checked source files are included. Python is only used to generate explicit data for the Lean files and to check that those files correspond to the certificates.

## Definitions in Sidon.lean

* `Huber.coefficient n x` means membership in Huber's set in §2, p. 4. The witness is a list of positive natural numbers with sum $n$ and pairwise nonincreasing order. The product is over factorials of those parts. Natural-number division is exact here by the multinomial identity. Distinct occurrences of the same value give a single membership proposition.
* `Huber.sidon A` expresses the §1 convention on a finite set of natural numbers. Both pairs are put into nondecreasing order, including equal summands. This gives a unique representative of each unordered pair, and equality of these representatives is imposed when the sums agree.
* `Huber.lower n k` asserts the existence of such a subset of cardinality $k$. It implies $s(n)\ge k$ directly. A proof that every such subset has cardinality at most $k$ is the corresponding upper bound.
* `certify` uses an increasing list of values with explicit partition witnesses. It proves the cardinality via conversion to a finite set, membership via `valid`, and uniqueness via `sidon_of_check`. Each row lists $x+y$ for one $x$ and all $y\ge x$. The fuel-bounded merge routines preserve the multiset for any fuel. A final strict order check proves no sum repeats. The `Order*.lean` theorems are **unconditional lower bounds**. All finite proof steps use `decide +kernel`.

## Exact.lean

* `maximumSize n k` states that $k$ is the greatest member of the set of sizes for which `lower n` holds. Thus it is exactly $s(n)=k$. The theorem `maximum_of_bounds` combines an attaining witness with a universal upper bound.
* `sidon_iff_uniqueGaps` proves the equivalence between the unordered-pair convention and uniqueness of positive differences used by the two independent numerical checkers.

## Upper.lean and Test files

* `v i` denotes the value at zero-based index $i$, `b k` the required prefix length for a $k$-set from proof.md. In `atPos`, positions outside the lists have dummy value zero. The instantiated tables and prefix thresholds have the required entries through the last coefficient and the final sentinel respectively.
* `blocked` is the nontrivial equality with outermost pair $(x,z)$ and inner pair $(a,y)$, allowing $a=y$. `walk` tries all indices below an exclusive limit that satisfy the previously established threshold. `violation` tries the top position using the preceding threshold. `test` asserts failure of all such violation searches for cardinalities from one through $U+1$. The top range is empty when its upper endpoint is nonpositive.
* `reaches` proves that prefix indices from a Sidon set satisfying earlier bounds provide a successful path. `propagate` uses strong induction and `upper` uses the first $U+1$ elements of a hypothetical counterexample. `upperList` reduces coverage to a finite branching test over positive nonincreasing partitions. `covers_mem` proves its sufficiency by removing the first part. The `Test*.lean` files use kernel reduction for table order, full coverage, and endpoints.
* **The upper and exact theorems for each order are conditional on a single finite test.** For instance, `exact20_of_test` proves `maximumSize 20 160` given `test (atPos values20) (atPos thresholds20) 160 = true`. The optimized independent C++ program performs the search described in proof.md. The Lean kernel has not executed that large search, and no proof connects the compiled C++ program to Lean machine semantics. The upper results rely on the computation. The reference search uses explicit lists and checks triples at each trial, which makes its full kernel reduction impractical at these sizes. Each final calculation uses a single block. The reference search tries indices in the opposite order from the C++ checker. Both take the disjunction over the same finite range. The repeated-difference table in C++ checks exactly the obstacles in `blocked`, as shown in [proof.md](../proof.md).
