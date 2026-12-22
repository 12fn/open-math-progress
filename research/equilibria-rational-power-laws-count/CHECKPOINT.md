# Checkpoint, 21 December 2026

**DONE.** This was the first session in this directory. The [success rule](TARGET.md) is met for every $n$ and every reduced rational exponent list $e_i>1$. [README.md](README.md) summarizes the theorem, [CONJECTURES.md](CONJECTURES.md) inventories the claims, and [ESCALATION.md](ESCALATION.md) records the decision. No continuation session is needed to finish the target.

## What worked

1. [proof.md](proof.md) carries out the product construction for arbitrary denominators. Fresh-site Eisenstein and the completed field at infinity give the degree and ramification. If $d_i=p_i-q_i$ and $\ell$ is the least common multiple, the only local ideals are $(u_i^{d_i},v_j^{d_j})$ at finite distinct sites and $(t^{\ell e_j},v_j^{d_j})$ or its transpose at infinity. Their colengths give the full correction to the Koszul count. A free rank-$`Q`$ cover descends length even at nonreduced fibers. Translation proves generic simplicity.
2. [continuation.md](continuation.md) independently proves finiteness by valuations and local freeness by regular sequences. Small masses give an exhaustive count and explicit simple starting equations. Only finitely many scalars on any given mass scaling line can be bad.
3. [Lean verification](lean/README.md) includes a direct proof of module finiteness of the explicit relation quotient in Mixed.finite_quotient. Valuation bounds and a prime disjoint from the multiplicative set of monic evaluations permit arbitrary parameter rings with the indicated units. Lean also checks local lengths, tower rank and count identities. Global geometry and simplicity remain paper proofs.
4. [Independent elimination](checks/README.md) produced 16 full resultant certificates. Repeated linear factors, Sylvester determinants and interpolation generate them. The verifier uses a separate binomial expansion, Euclidean remainders and disjoint samples. The five supplied trial counts and nine further modular cases agree, as do two characteristic-zero calculations.

## Limits, failures and corrections

* The [prior-work search](PRIOR_WORK.md) came first. The OpenAlex count was seven, but HTTP 429 prevented a fresh list of citing titles. The previous successful seven-title list in the supplied material was used. The search found no settlement and gives no guarantee of priority.
* A common projective coordinate for roots of unequal pole orders would require extra care at infinity. Normalization with a local uniformizer eliminates that ambiguity. No attempt to deduce the special-mass length from genericity alone is needed because both proofs control specialization.
* The linked trial script from the target was absent here. The new two-site elimination divides by $L=1-h_1-h_2$ only after proving it is a unit under an extra determinant assumption. It cannot be used unchanged for sites collinear with the origin. Both general proofs allow that case.
* Universal simplicity fails. The first test for the singular witness incorrectly expected the Jacobian's diagonal to be nonzero. It vanishes, and the upper-right entry is $-45/2$. The corrected rank test and projected order certify a double point. The formula counts it twice.
* The final clean run of the command below exited successfully. It checked the 16 certificates, two mutation tests and 16 named Lean dependency reports with no warnings or placeholders. No files in the supplied base directory were changed.

## Next steps and estimate

All requested assertions are proved. For review, start with (7)–(8) of [the proof](proof.md), then the small-mass charts and the independent double point. Replay from the project root with the installed Lean 4.33.1 libraries.

~~~bash
FC="$HOME/lean/formal-conjectures" ./verify.sh
~~~

If stronger machine verification is desired later, the main remaining formalization work is the step from module finiteness to local freeness over the parameter ring and either the scaling count or the global curve intersection calculation. This would be substantial. No unresolved conjecture from that program is used in the result.
