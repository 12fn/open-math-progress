# L11a496 requires four crossing changes

> **Checking status (20 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex), attacked by an independent AI referee from a different vendor (Anthropic Claude) that wrote its own code, and audited for prior work on the web. Not checked by any human.
>
> **Second-machine check (20 December 2026):** **u ≥ 4 is CONFIRMED** via the second argument: from the PD code, signature −4 from both surfaces, nullity 0, zero linking numbers and triple linking number of size 1. After switching crossings 1–4, the Kauffman bracket equals that of the 3-component unlink. That is consistent with the unlinking movie but not a proof of it. c₄ and the lattice argument were not checked separately. Prior work was not re-audited there.


**Verdict · DONE.** For the three-component link in

**Prior work and verification (audited 20 December 2026).** LinkInfo lists unlinking_number [3,4], and a four-change unlinking is already public for all orientations. **The new part is the lower bound, u ≥ 4.** An independent [Opus referee](audit-opus/AUDIT.md) matched the diagram byte for byte to LinkInfo's L11a496{0,0}. It confirmed the 4-change unlinking (and that no 3-subset of this diagram unlinks). It re-derived u ≥ 4 from the signature bound plus the Milnor invariant |μ̄(123)| = 1. The companion claim c₄ = 4 relies on cited results (Nagel–Owens, McCoy–Park) that the referee could not re-check offline. Recent citation coverage of the link tables was incomplete in our search. Unpublished.
[LinkInfo's L11a496{0,0} entry](https://knotinfo.org/linkinfo/results.php?searchmode=singleknot&desktopmode=0&mobilemode=0&submittype=singleknot&singleknot=L11a496%7B0%2C0%7D),
\[
                         \boxed{u(L)=c_4(L)=4}.
\]
The first minimum ranges over every diagram. The second counts all
transverse double points in a smooth proper normal immersion of three
disks in the four-ball bounded by the link. The values apply to every
orientation. [Read the proof](proof.md).

## Exact source statement

> unlinking_number: [3,4]

This is the field in the LinkInfo entry above, checked 20 December 2026.
The gap is a table problem. [Dai, Hayman, Juhász and Morellato,
p. 2](https://arxiv.org/pdf/2610.10206v1#page=2) report for the
unoriented 11-crossing links with at least two components,
“We determine the exact value for 690 and obtain lower and upper bounds
for the remaining ones.” The exact corresponding fields of their
[§5.2 final CSV](https://github.com/andras-juhasz/slice-genus-unknotting-rl/releases/tag/v1.0-preprint)
are “L11a496{0,0}” and “[3;4]” under “Name” and “Unknotting Number”.
The arXiv article gives aggregate results. The named interval comes
from the data. The four-change upper bound was already reported.

## Reason for the improvement

The diagram gives \(k=3,\ \sigma=-4,\ \eta=0\) and the positive form
\[
               \begin{pmatrix}4&0&-2\\0&4&-2\\-2&-2&7\end{pmatrix}.
\]
Three double points would all have to be positive. The
[Nagel–Owens obstruction](https://arxiv.org/pdf/1503.03092v2#page=2)
would require this Gram matrix in a lattice of weights \(2,2,2,1\).
A vector of square seven leaves just one vector of square four pairing
to \(-2\) with it, whereas two orthogonal ones are required.
The precise nonembedding concerns the **paired-coordinate condition**
in \(\mathbb Z^7\).

A separate argument uses zero pairwise linking and
\(\lvert\bar\mu_{ACB}\rvert=1\) to rule out the same signed disk
configuration. For the upper bound, switch the first four rows of
LinkInfo's PD, numbered from one. The seven moves in
[proof.md §4](proof.md) leave three circles.

## Trust and scope

**Complete mathematical proof with independently checked finite data.**
The proof cites the signature formula, branched cover facts, the signed
inequality and the stated topological obstruction theorems. Either
lower-bound argument suffices. No heuristic search result or external
trajectory is assumed correct.

[Lean 4.33.1](lean/Verify.lean) proves the nonembedding for arbitrary
integer coordinates. It kernel-checks the PD calculations, the move
replay and the data for triple linking. Its endpoint theorem is
conditional on the topological implications listed in
[lean/faithfulness.md](lean/faithfulness.md). The geometric/topological
steps and the identification of the named link are supplied in the
paper proof. There is no end-to-end formalization of smooth link topology
here. The result makes no assertion about locally flat immersed disks.

The [fresh prior-work audit](PRIOR_WORK.md) found no earlier
case-specific exclusion of three. Priority remains uncertain, especially
because of incomplete citation indexes and rate limits.

## Reproduction

Run from this directory. The independent Python checks need only the
standard library and work offline.

~~~bash
python -B check.py certificate.json
python -B mutate.py
~~~

[check.py](check.py) pins the PD to a separate transcription, recomputes
the faces, signs, linking and Magnus data, reduced Laplacian, minors,
signature and nullity, enumerates vectors in \([-2,2]^7\) with the
required equalities, and checks all face disks and heights by splicing
a matching of half-edges. [certificate.json](certificate.json) stores
the inputs and expected outputs. In `faces` each integer is the first
dart of a side in the paper's table. The matching determines the other.
The vector counts must be `[14,16,16,0]`. [mutate.py](mutate.py) checks
acceptance of the original and rejection of 26 corruptions covering
every field.

For Lean, the supplied FC checkout must already have the matching
Mathlib build. The second command below checks the unmodified file.
The third repeats that check and rejects four separately corrupted
Lean inputs.

~~~bash
export FC=~/lean/formal-conjectures
systemd-run --user --scope -q -p MemoryMax=6G taskset -c 0-3 bash lean/run.sh
systemd-run --user --scope -q -p MemoryMax=6G taskset -c 0-3 python -B lean/mutate.py
~~~

All principal theorems printed only subsets of `propext`,
`Classical.choice` and `Quot.sound`. The Lean replay updates cyclic
visit lists independently of the Python matching.

For optional provenance checking, this reads LinkInfo, Knot Atlas and
the authors' release into memory. It compares both PDs, tests an altered
edge and verifies the published CSV intervals. Omit `--release` to
skip the ZIP. Live tables and HTML formats may change.

~~~bash
systemd-run --user --scope -q -p MemoryMax=6G taskset -c 0-3 python -B sources.py --release
~~~

To reproduce the exploratory search and select the candidate used here,
run

~~~bash
systemd-run --user --scope -q -p MemoryMax=6G taskset -c 0-3 python -B search.py |
  grep -F '((1, 10), (2, 11), (3, 5), (4, 7, 8), (4,), (6, 7), (8, 9))'
~~~

[search.py](search.py) looks for cancellations and one triangle slide
using signed Gauss words. It ignores face conditions and can propose
invalid moves. Neither checker imports it. Only the selected, independently
verified witness is used.

See also [NOTES.md](NOTES.md), [CONJECTURES.md](CONJECTURES.md) and
[ESCALATION.md](ESCALATION.md).
