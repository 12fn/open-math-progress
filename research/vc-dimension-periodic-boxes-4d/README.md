# Four periodic axes shatter 16 points

> **Checking status (21 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex), then attacked by an independent AI referee from a different vendor (Anthropic Claude) with its own exact checker, plus a web prior-work audit. **Re-checked on our other machine** (21 December 2026) by an AI agent with its own code. Not checked by any human.

**Prior work and verification (21 December 2026).** The problem is from [Gillibert, Lachmann and Müllner (arXiv:2004.13861)](https://arxiv.org/abs/2004.13861), whose remark after Theorem 1.1 reports a lower bound of 15 in dimension 4, from an unpublished computation credited to Scheucher. That is the strongest bound we could verify. We found no construction of 16 points, but since the baseline itself is unpublished, a private result cannot be excluded. Three of ten citing works could not be identified. An independent [Opus referee](audit-opus/AUDIT.md) checked all 65,536 certificate boxes in exact rational arithmetic, and a separate search that does not use the certificate also reaches every subset. Every arc endpoint is at least 1/64 from every point and no arc exceeds 31/32 of the circle, so the result holds for closed, open or half-open arcs. The Lean statement is faithful (standard axioms only). Unpublished.

**Verdict — proved, including a Lean 4 kernel check.** There exists a set $C\subset\mathbb T^4$ of size 16 such that for every $S\subseteq C$ some product $B$ of four closed circular intervals, each having two distinct endpoints, satisfies $B\cap C=S$. Thus
```math
\boxed{\operatorname{VC}(\mathcal B_{\rm per}^4)\ge 16.}
```

**Exact target.** NOVELTY.md, item 6 (unpublished note) calls for “A four-axis periodic box construction attaining 16.” The [source paper, p. 2, remark following Theorem 1.1](https://arxiv.org/pdf/2004.13861#page=2) reports “the lower bound $\operatorname{VC}(\mathcal B_{\rm per}^{4})\ge 15$” (formula typeset here). Pierre Gillibert, Thomas Lachmann and Clemens Müllner credit the computer-assisted bounds there to **Manfred Scheucher** by personal communication. The paper gives the baseline. The specific 16-point target comes from the shortlist.

**Construction.** Take the permutation supplied in SHORTLIST.md, item 6 (unpublished note).

~~~text
1 8 2 5 3 12 6 7 9 10 11 0 13 4 15 14
~~~

For axis $j=0,1,2,3$ add $4j$ modulo 16 to each label. Give the label at zero-based rank $r$ coordinate $(4r+2)/64$. This common translation of the suggested rank grid avoids the seam. [proof.md](proof.md) gives the geometric argument, finite computation and witness format. The permutation is credited to the supplied probe. The construction of all explicit boxes, the checkers and the formal proof here were carried out afresh.

## Evidence and trust

| Independent check | Result |
|---|---|
| [check_order.py](check_order.py) on [the permutation](cert/order.txt) | Direct intersections give 242, 5,598, 38,506 and 65,536 traces. Final equality to the power set passes. |
| [check_boxes.py](check_boxes.py) on [the box table](cert/boxes.hex) | All 65,536 boxes are valid and all 1,048,576 point memberships agree with the specified labels by modular distances. |
| [Lean](lean/Boxes.lean) on [transposed endpoint data](lean/Data.lean) | `Periodic.sixteen` and `Periodic.lower_bound` pass. Both reports list exactly `propext`, `Classical.choice` and `Quot.sound`. |

**Trust level is high.** Neither Python checker imports the generator. The first does not read the box table. The second uses hard-coded ranks and tests the boxes individually. Lean independently checks the endpoints and trace columns with `decide +kernel` and proves the implication for real torus representatives. Neither the generator nor the bit transposition needs to be trusted for the theorem. As usual the formal guarantee rests on the kernel, the indicated axioms, the environment and the mathematical interpretation of the definitions. See [lean/faithfulness.md](lean/faithfulness.md).

## Replay

Run from this directory. I tested Python 3.12.3 (standard library), Bash and Lean 4.33.1 with Mathlib from the specified prebuilt checkout. The Lean scripts read the checkout's package paths and build local modules under `lean/`. No network or discovery run is needed.

~~~bash
export FC=~/lean/formal-conjectures
systemd-run --user --scope -q -p MemoryMax=6G bash replay.sh
~~~

The final kernel type mismatch **is intentional** in the negative test. It must be followed by `PASS: kernel rejected the modified table` and exit status zero. To run the checks separately use

~~~bash
python3 check_order.py
python3 check_boxes.py
python3 mutate.py
(
  cd lean
  export FC=~/lean/formal-conjectures
  systemd-run --user --scope -q -p MemoryMax=6G bash check.sh
  systemd-run --user --scope -q -p MemoryMax=6G bash mutate.sh
)
~~~

[mutate.py](mutate.py) swaps two labels while preserving the permutation, substitutes a valid witness for the wrong mask, and introduces coincident endpoints in a separate test. [lean/mutate.sh](lean/mutate.sh) replaces row 1 with a box realizing row 0 and requires a kernel error in the trace check. All corruptions were rejected. Mutation tests use temporary local files.

For optional regeneration, the following commands overwrite the two derived certificates from [cert/order.txt](cert/order.txt). Rerun the replay afterwards.

~~~bash
systemd-run --user --scope -q -p MemoryMax=6G python3 make_boxes.py
(cd lean && python3 transpose.py)
~~~

## Scope and gaps

This settles the requested lower bound. It leaves shattering 17 points and the exact VC-dimension unresolved. The side lengths may vary independently, so the result does not settle the cube questions.

The [prior-work recheck](PRIOR_WORK.md) found no public four-axis construction attaining 16. [Left to Solve's checked statement](https://lefttosolve.com/p/mo-260431) is one-dimensional. Citation and OEIS coverage was incomplete, and Scheucher's underlying computations were unavailable. No priority or current world-record claim is made.
