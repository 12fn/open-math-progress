SOUND WITH FIXES

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*

The mathematics is right and the example refutes the quoted sentence as quoted. **I could not read either source paper**, so the quotation, its scope and Eqn 23 still need a first-hand check before publication (fix 1).

## Source access: not completed

- PMC2936640 (PNAS 2010) returned a reCAPTCHA page to a plain request. I did not try to get past it.
- The FEBS review has no PMC copy (Europe PMC lists none), so the brief's "PMC copies of both papers" is not available.
- An earlier batch request, which used a browser-like user agent and included publisher and academia.edu links, was blocked by the tool permission system. I did not retry those links.
- The session's web-search budget was already used up.

So I have not confirmed the quoted sentence, the page range, the exact form of Eqn 23, or whether nearby text restricts the class (one free state, reversibility, iid cycles) or discusses this exception. The author's PRIOR_WORK.md says they read only the abstract of the PNAS paper and took Eqs. 23-24 from an academia.edu reproduction.

Readings of the sentence:

| Reading | Status |
|---|---|
| "Every kinetic model", constants N_L, N_S, alpha independent of concentration | False, by this example |
| Irreversible steps not allowed | Still false ([the further results](../further-results.md), Theorem 1) |
| One free state, or free conformers at equilibrium after each release | Not refuted. For one capture at a common rate it is true |
| N_L, N_S, alpha may depend on concentration | The statement has no content |
| Mean is Michaelis-Menten for all rate constants, without tuning | Not addressed. The example needs equal branch means |

Real, non-integer constants do not rescue Eqn 23. The proof excludes every real quadratic numerator.

## What I checked

1. **Main example.** My own symbolic solver, working from the edge list, gives mean 1+1/x, F = 1+x^2-x^2/(2(x+2)) and F''' = 12/(x+2)^4. I also checked equations (1)-(3) of proof.md by hand.
2. **Model legitimacy.** Without the release edges the graph is a tree. Each release cycle can therefore be made thermodynamically consistent by choosing its product-rebinding constant. Cycles are iid because every release lands in A.
3. **Four concentrations.** The values 11/6, 9/2, 91/10, 47/3 and third difference 1/30 are correct. The test needs K_M, which the mean supplies.
4. **One-capture characterisation (section 4).** Correct in both directions, including the power-series step, the behaviour as x -> 0 and the Cayley-Hamilton bound 1 <= j <= n. It assumes one common capture rate, no unbinding, and a start law independent of x.
5. **Second example ([parallel.md](../parallel.md)).** Mean and F confirmed independently. arXiv:1501.06144, just after its condition (v), says the MM equation "is exactly recovered only in the absence of enzymatic conformational fluctuations [condition (i)]". The tuned example is an exception to that sentence, given their initial state E1.
6. **Reruns.** `make check` passes in a scratch copy: both certificates, 81 mutations, and seven Lean axiom reports with only propext, Classical.choice and Quot.sound.
7. **Lean scope.** Lean starts from the backward moment equations. It proves their unique solution, the two-rate formula, the criterion v = w and the failure of any real quadratic. It contains no Markov chain, no random time and no proof of section 4. RESULT.md and faithfulness.md say this correctly.

## Required fixes

1. **Source check.** Someone with journal access must confirm the quotation, Eqn 23, the pages and the surrounding scope in the FEBS review. Until the PNAS paper is read in full, replace "following [Moffitt, Chemla and Bustamante (2010)](https://doi.org/10.1073/pnas.1006997107), conjectured that" in RESULT.md with:
   > conjectured (we quote the 2014 review; for the related 2010 paper by Moffitt, Chemla and Bustamante we read only the abstract) that

2. **Say what the example depends on.** In RESULT.md, after "unequal branch variances at equal mean.", add:
   > Two features are essential. The two branch means are tuned to be equal, which keeps the mean exactly Michaelis-Menten. Product release also returns the enzyme to A, away from the equilibrium of the free conformations. If each cycle instead starts from that equilibrium, the extra term vanishes and Eqn 23 holds for this graph.

3. **Four concentrations.** Replace "Even measurements at four exact concentrations suffice mathematically." with:
   > Once K_M is known from the mean, exact values of r at four concentrations suffice mathematically.

4. **Irreversible steps.** In the Scope section of proof.md, add:
   > The displayed graph uses irreversible steps as a simplification. It makes no claim about models in which every step is reversible.

   If Theorem 1 of [the further results](../further-results.md) passes review, cite it here instead.

## Not checked

The two source papers, the literature search and priority, and the other works cited in PRIOR_WORK.md apart from passages of arXiv:1501.06144, 1312.4909 and 2010.00758.
