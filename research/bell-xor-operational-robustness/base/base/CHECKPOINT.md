# Session 1 checkpoint

**DONE.** The full success condition in [TARGET.md](TARGET.md) is met. All 39 original orbits have global upper proofs, algebraic attaining strategies and exact equality classes. There are 21 families under the five-slot action and 14 distinct maxima. All three suggested pairs are equal. No rows or stationary cases remain open for the requested result.

## Where to resume or audit

* Read [README.md](README.md), [proof.md](proof.md) and the prior-work check (unpublished note). The OpenAlex shared-budget limit prevented the intended citation screen there. A Semantic Scholar title screen supplemented the other searches. No prior complete evaluation surfaced. This does not establish priority.
* Run `./run.sh python -B check.py` for the proof arithmetic. It reads table.json, maps.txt and grams.json and uses univar.py and values.py. It needs no base files. Exact vectors are specified in proof.md. Use `./run.sh python -B strategy.py 27 300 301 857` to print example phases.
* [NOTES.md](NOTES.md) documents the full replay. The primary checker passed. Full orbit enumeration, the printed table, all base polynomials, 6,120 principal minors and 972 exact evaluations passed crosscheck.py. The mutation suite passed, the original Walsh formula reproduced all 39 strategies numerically, and the optional generator reproduced the saved certificates. The base checker also passed from here with bytecode disabled. No file in base/ was changed.

## Attempts and resolution

The extra free phase converts the torus problem to a real even-parity five-slot form. Permuting that slot makes several difficult-looking pairs the same problem. Equal splitting of Gram coefficients failed for the four pilot cases. Numerical positive semidefinite projection followed by rational kernel recovery gave exact certificates, even for 301 and 857 where isolated contacts were doubtful. The search converged slowly for 24, so its equivalent seed 129 was handled with a four-vector symmetry block. Excess stationary factors for 281 were removed after checking their domains. The other irrational cases reduce to short univariate root tests. The proof never assumes a numerical stationary point is global.

## Remaining work

None for the stated target. The result is a paper proof with certified computation. A separate referee audit or Lean formalization of the new reductions would provide additional assurance if desired. No claim about all maximizing configurations or about priority is required. The session ended early because verification and the complete success rule were achieved.
