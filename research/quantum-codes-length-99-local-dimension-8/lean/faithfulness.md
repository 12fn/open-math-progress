# What the Lean theorem says

From the project directory use `export FC=~/lean/formal-conjectures` and run `systemd-run --user --scope -q -p MemoryMax=6G taskset -c 0,1 lean/run`. The runner selects the toolchain in FC, imports its prebuilt Mathlib and rebuilds all project modules locally. Checked with Lean 4.33.1. [Result.lean](Result.lean) prints the axioms of `Q99.result` and `Q99.negative_controls`. The former uses propext, Classical.choice and Quot.sound. The latter uses propext and Quot.sound.

## Mathematical interpretation

We use [Ezerman et al., §II, especially (II.1), (II.8)–(II.10) and Proposition II.1](https://arxiv.org/pdf/2405.15057#page=2) and [Ketkar et al., Theorem 13](https://arxiv.org/pdf/quant-ph/0508070#page=11). Here $q=8$, $n=99$, the complex dimension is $8^k$, and the additive check group must have size $8^{99-k}$. The following dictionary refers to [proof.md](../proof.md).

| Lean object | Interpretation |
|---|---|
| `K`, `K.v`, `K.num` | Field of 128 elements and polynomial-basis encoding. Addition is XOR. A checked cyclic power table gives multiplication. `step_spec` verifies the shift and reduction by 131, encoding $T^7+T+1$. Multiplication by the generator distributes over XOR, hence so does multiplication by any element. `K.instField` proves the field laws. |
| `sqn u j`, `tr u` | $u^{2^j}$ and absolute trace, represented by values 0 and 1 **in the auxiliary field**. `binary`, `tr_add`, `tr_test` verify the range, additivity and nondegenerate pairing. |
| `I`, `site`, `a`, `b` | Sites indexed by Fin 99 in expansion order. `entry` reads little-endian bytes from the three packed seed columns, keeps the singleton and raises each successive triple to the seven Frobenius powers. `index_site` verifies an auxiliary left inverse. `momentA` and `momentB` prove (1). |
| `Word`, `label`, `L` | A representative has one element of $K$ per site. A physical label is its image under the sitewise $L_x$. `L_add` and `radical` make equality of labels exactly equality modulo the local subspace $`\{0,1\}`$. Thus the local label space has binary dimension six. |
| `form`, `pair` | The local and total commutators on representatives. `expand`, `alternating`, `symmetric`, `local_radical` and trace additivity give the alternating form on the quotient. In particular either input can be changed by an element of its radical. The identification with $(\mathbb F_8)^2$ by symplectic and trace-dual bases is proved in §1 on paper. |
| `weight w` | Cardinality of the set of **sites** with nonzero label, exactly the symplectic weight of (II.1). |
| `Coef`, `Allowed r t`, `ev` | Arrays of seven coefficients, normalized by a zero low bit in the constant. Positive degrees below $r$ have seven free bits. Degree $r$ has $t$ low bits if present, and higher degrees have none. `ev` evaluates the polynomial at every site. |
| `stab r t` | The finite set of check labels. `mem_iff` identifies this image with allowed evaluations, `additive` proves zero and closure, `count` proves the cardinality by injection. `no_short_check` uses the polynomial root argument. |
| `Dual r t w` | The representative pairs to zero with every allowed evaluation. This is the inverse image of the trace-symplectic dual under the label map. `commute` applies to all pairs of degree at most six. `pure` proves absence of nonzero labels of weight at most $r$ in the dual, via `vanishing` and Mathlib's Vandermonde theorem. |
| `test`, `witness`, `outside` | A packed word has the first site's byte least significant, then consecutive sites and implicit zeros. The kernel checks the support, its first $r$ syndromes, and the trace tests for every padding coefficient. A nonzero label of weight at most eight cannot belong to the stabilizer. |
| `Parameters r t k` | Size $8^{99-k}$, additive closure, self-orthogonality, pure lower bound, and existence in the dual outside the stabilizer of weight $r+1$. This supplies exactly the additive data of (II.10) for the positive dimensions here. |
| `avg`, `Feasible k d` | $F(s)$ and existence of nonnegative reals with $u_0=1$ satisfying all three identities (2) of §5. `upper` proves their incompatibility for $2\le d\le8$, $k+2d\ge99$. |
| `ClosedCell r t k`, `result` | Conjunction of the additive witness and failure of the necessary conditions for detecting every error of weight at most $r+1$. The five parameter triples $(r,t,k)$ in order are $(3,1,92),(4,0,90),(5,2,87),(6,1,85),(7,0,83)$. |

## Boundary of the formalization

The kernel proves the finite-field stabilizer statement and the upper-bound implication from the enumerator identities. The symplectic basis identification, Pauli operator and projector argument, nesting by compatible lifts, and derivation of (2) from quantum error detection, Parseval, averaging and purification are written proofs. Lean does not define complex Hilbert-space quantum codes here. There is no dependence on Grassl's upper bounds or on a classification of MDS codes.

The large finite proofs use `decide +kernel`. Neither Python nor any native evaluation result enters the theorem. `python3 -B bindings.py` compares the literals against both text files and the displayed data. The in-kernel negative controls falsify the first moment test after changing the singleton's first coefficient to zero and falsify the weight-four test after changing symbol 90 to 88.
