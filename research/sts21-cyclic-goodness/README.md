# The maximum cyclic goodness over all STS(21) is 6

> **Checking status (20 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex), attacked by an independent AI referee from a different vendor (Anthropic Claude) that wrote its own code, audited for prior work on the web, and re-checked on a second machine by a separate AI session. Not checked by any human.
>
> **Second-machine check (20 December 2026):** **CONFIRMED.** Independent code gets total weight −21 and 1,015 seven-window-free triples with minimum weight 0, and a valid 70-block system that is 6-good but not 7-good. The proof was read through, both cases. A clean Lean rebuild passes (all_systems, exact_length; standard axioms). Prior work was not re-audited there.

**Prior work and verification (20 December 2026).** Erskine and Griggs found cyclically 6-good STS(21) sequencings, an upper bound of 7, and restricted searches finding no 7-good one. **New here: no STS(21) has a cyclically 7-good sequencing**, so the maximum is exactly 6. An independent [Opus referee](audit-opus/AUDIT.md) checked the 6-good witness (a genuine STS(21)) and verified the short weighting argument by brute force: over all 1,330 triples the total pair weight is −21, while all 1,015 seven-window-free triples weigh at least 0. Because the argument is short, an earlier general bound covering it cannot be fully ruled out. Unpublished.

**Verdict — settled.** No Steiner triple system of order 21 admits
a cyclically 7-good sequencing. At least one admits a cyclically
6-good sequencing. Thus the maximum over all systems and all orderings
is exactly **6**.

## Source and scope

Erskine and Griggs, [*Good point sequencings of Steiner triple systems*,
arXiv:2204.02732v1, §4, p. 8, final paragraph](https://arxiv.org/pdf/2204.02732#page=8),
write

> We were unable to find an STS(21) with a cyclically 7-good sequencing, but in view of Theorem 1.3 such a system may not exist.

This is the existence issue in their closing remarks. Explicitly, for
every family of triples on 21 points covering each unordered pair once,
and every permutation of the points, at least one of the 21 windows of
seven consecutive entries modulo 21 contains an entire triple. No
automorphism is assumed. The result concerns cyclic windows. It leaves
open here whether every individual system can attain six, and makes
no claim about the asymptotic questions in the scout notes.

## Proof and trust level

**Complete hand proof, independently checked in Lean 4.33.1.** See
[proof.md](proof.md). Give pairs at distances 1 through 10 the
scout's weights (unpublished note). They sum to $-21$ over all pairs.
A two-case inequality shows that any triple outside all seven-windows
has nonnegative pair sum. Unique pair coverage gives the contradiction.
For six, develop four explicit triples modulo 21 and use the natural order.
The lower bound was already known from the source.

[Main.lean](lean/Main.lean) proves `Cyclic21.no_seven` for arbitrary
systems and orderings and `Cyclic21.exact_length` for the sharp value.
See [faithfulness.md](lean/faithfulness.md) for the precise definitions.
Finite decisions use `decide +kernel`. The axiom reports for the final
theorems contain only `propext`, `Classical.choice` and `Quot.sound`.
Neither a search solver nor either Python program is a premise of the
Lean proof.

## Reproduction

Run from this directory. Python checks use only the standard library
(tested with 3.12.3). Lean uses the installed toolchain and prebuilt
Mathlib under `FC` read-only. The scoped commands use the requested
memory bound and CPU IDs available here.

```bash
set -e
export FC=~/lean/formal-conjectures
python3 -B check.py
python3 -B check_gaps.py
python3 -B mutate.py
systemd-run --user --scope -q -p MemoryMax=6G taskset -c 0-3 bash lean/check.sh
systemd-run --user --scope -q -p MemoryMax=6G taskset -c 0-3 python3 -B lean/mutate.py
```

Both standalone checkers take the two plain integer files
[weights.txt](cert/weights.txt) and [starters.txt](cert/starters.txt).
An optional directory argument replaces `cert`. Neither checker imports
the other or any search code.

| Check | Verified result |
|---|---|
| [check.py](check.py) | Explicit windows and subsets. Pair total −21, minimum legal score 0 on 1,015 legal triples. All 70 distinct developed blocks pass unique pair coverage and all 21 six-windows are clear. |
| [check_gaps.py](check_gaps.py) | All 28 sorted legal gap patterns pass. Weight sum −1. Each directed difference has coverage one after accounting for the short orbit. All starter gaps are at most 15. |
| [mutate.py](mutate.py) | Both checkers accept the control. Both reject each of four corruptions for the intended reason. |
| [lean/check.sh](lean/check.sh) | The kernel checks the full theorem from source and prints the axiom dependencies. |
| [lean/mutate.py](lean/mutate.py) | Both embedded tables agree with the text certificates. Lean rejects the two changed tables at the expected kernel decisions. |

The Python tests change the first weight by $+1$ and $-1$ separately,
move one starter point, and double all labels modulo 21. These test
strict negativity, the local inequality, pair coverage and window
avoidance respectively. The Lean test transfers one unit between
weights while retaining their sum, and doubles the design labels
while preserving pair coverage. It requires both targeted rejections
and returns success only when the test passes.

## Gaps and records

There is no outstanding mathematical case for the stated maximum.
[Prior-work check](PRIOR_WORK.md) found no earlier seven-window
resolution. Bibliographic priority is uncertain. OpenAlex throttled
reverse lookups, one citation dated 2013 remains unidentified, and
some sites were searchable only through indexing or exported data.

See [NOTES.md](NOTES.md), [CONJECTURES.md](CONJECTURES.md) and
[ESCALATION.md](ESCALATION.md) for the log, conjecture status and follow-up.
