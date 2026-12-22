# Scope of the Lean certificates

Run `bash check.sh` at the project root with FC set to a built formal-conjectures checkout using Lean 4.33.1. The wrapper reads the checkout's toolchain and built libraries without writing there. To run just one proof use `bash lean/check.sh lean/Biomass.lean` or `bash lean/check.sh lean/Growth.lean`. The proofs are separate and do not import any generated data, scripts or project-specific theorems. Each final theorem reports its axiom dependencies.

The interpretation is [Nguyen et al. v1](https://arxiv.org/pdf/2503.13747), (2.1)–(2.3) and §6. Both files specialize to four coordinates numbered 0 through 3, levels 0,0,1,1, pairs 02,03,13, downstream 4, upstream 3. This is a connected bidirected path. The exact translation from edges to matrix entries can also be checked with the independent Python verifier. The Lean statements use explicit coordinates, without a graph or paper-assumptions interface.

## Biomass.reversal

* `V` is a vector of four reals. `u` and `r` are the baseline densities and growth rates in proof §2. `data_ok` proves rate positivity, strict faster-to-slower ordering, strict sink status and baseline equilibrium.
* `incoming k w` is the off-diagonal movement applied to a vector. The top components receive three times each adjacent bottom density. The bottom components receive four times each adjacent top density. Added rates are k from 2 to 3 and w from 3 to 2. `outflow` gives the column losses 8, 4, 3+k, 6+w. `F` adds the logistic term at K=1. `Eqm` is componentwise positivity and stationarity. `mass` is the sum of all coordinates.
* `cmp` uses the maximal component ratio to give uniqueness. `box` constructs a positive equilibrium as a fixed point of the monotone map x ↦ x+F(x)/100 on an order interval. `line` and the four slope vectors implement the barriers of proof §2.
* For every real 0 < k ≤ 1/1000 the theorem proves existence and uniqueness at baseline, (k,0) and (k,k), with directed mass strictly below baseline and symmetric mass strictly above. This suffices to disprove the predicted initial comparisons independently of calculus.

## Growth.reversal

* `characteristic k z` is the characteristic determinant of the growth matrix, $\det(zI-(L+\operatorname{diag}(5,4,1,1)+kE))$. Column zero of E is $(-1,1,0,0)^T$. Other columns vanish. Thus 0 feeds 1, the local rates decrease, and the two downstream rates agree. `expand` proves the polynomial identity for all complex k and z.
* `Bound k t` says t is the greatest real part among **complex** determinant roots, using the standard characteristic determinant definition of an eigenvalue. `bracket` finds four real roots by continuity. `exhaust` uses successive divided differences to prove that every complex root equals one of them. This avoids assuming reality of the spectrum after the directed change.
* The theorem gives the strict comparison between k=0 and k=1. Its rational brackets are slightly wider than those used for Sturm verification.

The local biomass comparisons and the strict spectral comparison are fully formalized in these coordinate models. The derivative values, global monotonicity, general structure theorems and correspondence to the printed conjectures are addressed in the paper proof. No assertion about bibliographic priority follows from formal verification.
