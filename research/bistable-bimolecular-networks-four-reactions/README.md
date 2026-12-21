# No further classes

> **Checking status (21 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex), then attacked by an independent AI referee from a different vendor (Anthropic Claude) with its own code, plus a web prior-work audit. **Re-checked on our other machine** (21 December 2026): the whole paper proof read line by line, including the §1 cubic case, with exact code for the case split, the count of 50 and the ten examples. The exclusion of other networks is a paper proof; no human has reviewed it.

**Prior work, scope and verification (21 December 2026).** The question and the ten classes are from [Banaji, Boros and Hofbauer (arXiv:2406.13451, §7)](https://arxiv.org/abs/2406.13451). We found no later claim of completeness or an eleventh class, but the prior-work audit could not account for every citing work, so priority is not fully certain. An independent [Opus referee](audit-opus/AUDIT.md) recomputed the class (27,195 networks: two species, six complexes, four irreversible arrows, rank two). It verified all 50 positive arrow sets with exact rational rates, and found no counterexample among the negatives in about 19 million random rate draws. **Caveat:** the exclusion of every other network rests on the paper proof. The referee re-derived §§2–3, and a second AI checker on our other machine later re-derived §1 (the cubic case) as well. It still needs a careful human read. The bundled checker re-encodes the proof's conditions and is not an independent decision procedure. Unpublished.

**Verdict — DONE.** The ten classes in Banaji, Boros and Hofbauer (BBH)
exhaust the list. For any fixed choice of positive rate constants, every
pair of distinct asymptotically stable equilibria in the nonnegative
quadrant consists of the origin and one strictly positive point.
Exactly **50 labelled sets of arrows** admit such a pair for some choice
of rates. They give the **ten** dynamic equivalence classes already
exhibited by BBH.

## Exact question and scope

In [BBH, arXiv:2406.13451v1, §7, p. 22, last paragraph](https://arxiv.org/pdf/2406.13451#page=22),
the authors ask whether there are “any further bimolecular (2,4,2)
mass-action networks with the same property, and which are not dynamically
equivalent to any of the 10 we have found.” The tuple spacing is normalized.
The property in the preceding sentence means that **one** choice of
strictly positive rates gives at least two distinct equilibria that are
both nonnegative and asymptotically stable relative to the quadrant.

This uses two species, four distinct directed reactions of rank two,
with both sides of every arrow of total count at most two, including
the empty complex. Dynamic equivalence is equality of the attainable
families of differential equations after a possible species permutation,
as in BBH §2.2. The conclusion allows singular Jacobians and repeated
reactant complexes. There is no requirement of a positive fold or of
generic rates.

[The proof and table of representatives](proof.md) give an if-and-only-if
classification. The added result is the exclusion of all further
networks. The examples, their seven-plus-three split by the origin
linearization, and the exclusion of two strictly positive attractors
belong to [BBH, Remark 26(d), Table 1 and Lemma 27](https://doi.org/10.1007/s11071-024-10068-1).
[Wilhelm's earlier example](https://doi.org/10.1186/1752-0509-3-90) is
in Group 3. The proof here includes a separate derivation for the
two-positive case and integer witnesses for all ten examples.

## Why the exclusion works

1. With four sources, padding the complexes to total two reduces the
   interior problem to a quadratic or a special cubic. A pair of interior
   attractors in the cubic case would require three positive roots with
   multiplicities. The allowed reaction vectors violate a necessary
   coefficient inequality.
2. An equilibrium in the interior of an axis forces that axis to be
   invariant. Coexistence with an interior attractor forces all four
   arrows and leads to either a saddle or a line of equilibria.
3. At a singular origin a slope barrier and a weighted concentration
   force all three quadratic sources. At an invertible origin the
   determinant orders the two necessary quadratic sources by their
   exponents. The remaining product choices give exactly the orange
   bullets.

## Reproduction

Run from the directory containing this file. The full replay is
read-only on the certificates. It uses Python 3.12's standard library,
Lean 4.33.1 and the existing Mathlib installation specified in the task.

```bash
FC=~/lean/formal-conjectures systemd-run --user --scope -q -p MemoryMax=6G bash replay.sh
```

For separate runs use the following commands.

```bash
systemd-run --user --scope -q -p MemoryMax=6G python3 -B check.py cases.txt rates.txt
systemd-run --user --scope -q -p MemoryMax=6G python3 -B mutate.py
systemd-run --user --scope -q -p MemoryMax=6G python3 -B generate.py --compare
(cd lean && FC=~/lean/formal-conjectures systemd-run --user --scope -q -p MemoryMax=6G bash run.sh)
```

Running the generator without `--compare` rewrites both certificate files.
No external data or network access is needed for verification.

### Certificates and independent verification

* [cases.txt](cases.txt) has one row per four-element subset of the
  30 arrows. The fields are the eight-character network code, rank,
  source shape and class key (a dash for an exclusion). Read successive
  pairs as source then product. The alphabet `0XYAMB` means zero, X, Y,
  2X, X+Y, 2Y. R means a repeated source. L means a collinear triple,
  P a parallelogram, and C the cubic case of §1. The rows include rank
  one to permit independent verification of the rank filter.
* [rates.txt](rates.txt) gives the key, ordered arrows and four positive
  integer rates in arrow order. The key is BBH's group number, row
  source and last arrow, so `2ABA` means Group 2, row 2X to zero,
  column 2Y to 2X. The positive sink is at (1,1) for every row.
* [generate.py](generate.py) expands the ten templates by ray variants
  and species interchange. [check.py](check.py) is standalone. It
  constructs the full universe, recomputes ranks and homogeneous source
  shapes, checks the cubic product inequality when applicable, and
  derives the surviving labels from stoichiometric sign tests in both
  orientations. It compares the resulting source rays with the ten
  representatives. It computes the equilibrium equations and Jacobians
  directly with integer arithmetic. For singular origins it checks the
  coefficients needed by the Lyapunov proof. No floating point search
  or sampling is used for any conclusion.
* [mutate.py](mutate.py) checks a valid input first, then requires
  rejection with the expected reason for ten corruptions, including
  omitted and duplicated subsets, false labels, missing witnesses and
  an unstable equilibrium that still solves the equilibrium equations.

The replay accepted all 27,405 rows. Of these, 27,195 have rank two.
The 50 labelled survivors include species interchanges and parallel
arrow choices. All ten corruptions were rejected and both regenerated
certificates matched byte for byte.

## Trust and limits

The main result is a **complete mathematical proof**, independent of the
scripts and of BBH's computational enumeration. It uses standard local
ODE theory. A human reader can check the classification from [proof.md](proof.md)
alone. The exact computations provide additional checks, including the
labelled count.

[Lean](lean/faithfulness.md) checks the cubic obstruction, the axis
determinant test, the slope barrier for real functions, the singular and
invertible restrictions under their stated hypotheses, and a separate
finite calculation of the 2,500 remaining product choices with
`decide +kernel`. The latter yields 25 oriented survivors, checks the
ten representatives and verifies the witnesses. The finite theorem
reports no axioms. The real-analysis and algebra theorems report only
`propext`, `Classical.choice` and `Quot.sound`. **The full ODE theorem
has not been formalized end to end.** The [faithfulness map](lean/faithfulness.md)
identifies the bridges supplied by the paper proof. No external referee
has reviewed this work.

The [prior-work recheck](PRIOR_WORK.md) found no existing settlement in
the material inspected. OpenAlex rate-limited the forward citation list
and some other sources were inaccessible. The search gives no guarantee
of priority. See also [notes](NOTES.md), [conjectures](CONJECTURES.md)
and [assessment](ESCALATION.md).
