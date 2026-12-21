# An unweighted graph that amplifies selection under both Moran updates near neutrality

> **Checking status (21 December 2026):** found and self-checked by one AI agent (OpenAI GPT, via Codex), then attacked by an independent, deliberately hostile AI referee from a different vendor (Anthropic Claude) with its own code, plus a web prior-work audit. **Re-checked on our other machine** (21 December 2026) by a separate AI session, which checked the certificate exactly with its own coefficients and matched 14 small graphs against the exact chain under both rules. Not checked by any human.

**Scope, prior work and significance (21 December 2026).** We exhibit an **unweighted**, connected, simple 128-vertex graph (maximum degree 3) whose fixation probability, from a uniformly placed single mutant, exceeds that of the complete graph K_128 under **both** pure birth-death and pure death-birth Moran updating, for every 1 < r ≤ 1 + 1/330000. The death-birth comparison is against K_128 under death-birth itself, not against the classical Moran formula.

**Prior work.** [Svoboda, Joshi, Tkadlec and Chatterjee (arXiv:2401.14914, PLoS Comput. Biol. 2024)](https://arxiv.org/abs/2401.14914) construct **weighted** graphs that amplify in both worlds for r ∈ (1, 1.2). In their discussion they suggest unweighted amplifiers as a route to fast amplifiers, starting with "large and substantially strong unweighted dB-amplifiers". This is only a small first unweighted example. It works near neutrality only, the gain is tiny (about 10⁻¹⁰ in fixation probability), and fixation time is not addressed. It does **not** settle a posed question. The prior-work audit found no earlier unweighted graph amplifying under both pure rules.

**Verification.** An independent [Opus referee](audit-opus/AUDIT.md) matched its own pair-recursion code against exact brute force on small graphs. On this graph it reproduced both first-order advantages (+5.65·10⁻⁴ for birth-death, +1.95·10⁻⁴ for death-birth), and it re-checked the exact quadratic barrier certificate behind the radius, which is rigorous with no Taylor remainder. No connected graph on 3–7 vertices, and no random sparse graph on 8–16 vertices, amplified under both rules at weak selection. Unpublished.

**Verdict — DONE for the local existence question.** A connected simple
unweighted graph on 128 vertices, with maximum degree three, beats the
128-vertex complete graph under **both** pure updating rules for every
\[
                  1<r\le 1+\frac{1}{330000}.
\]
The placement is a single mutant chosen uniformly over sites, with
resident fitness 1 and mutant fitness $r$. Use the same graph for
both experiments.

## Exact question and source

Svoboda, Joshi, Tkadlec and Chatterjee, [arXiv:2401.14914v1, Discussion,
p. 10](https://arxiv.org/pdf/2401.14914#page=10), also in the
[published Discussion](https://journals.plos.org/ploscompbiol/article?id=10.1371/journal.pcbi.1012008#section4),
write the following.

> A possible approach to identify structures that serve as fast amplifiers in both worlds would be to find unweighted amplifiers

This is the relevant clause of a longer sentence. The paper suggests
a research direction. The precise question settled here is the
following excerpt from the supplied candidate (unpublished note).

> Take one uniformly placed mutant, fitness $r$, resident fitness 1. Seek a connected simple graph beating the same-size complete graph for both Birth–death (Bd) and death–Birth (dB) throughout some common interval $1<r<1+\epsilon$.

Their Model, pp. 3–4, defines amplification separately for each rule
by strict improvement of eventual fixation probability. Their own
simultaneous construction uses weights. No assertion is made here about
optimized fixation times, the full window of their Theorem 3, a
size-independent interval, the smallest possible graph, a mixture
of update rules, or a mutant forced to start at a particular site.

## Witness and proof

Join a central vertex to a leaf. From that same center run two paths
to separate triangles. Each path has **60 internal vertices** and its
last vertex belongs to its triangle. Include no other edges. The scout
summary supplied this graph. I rebuilt the computation from the model.
Only the candidate and rejected-leads files were in the supplied scout
directory.

[The proof](proof.md) bounds fixation by a weighted mutant count plus
a quadratic correction counting disagreements. Checking one inequality
per vertex pair gives the neutral drift sign. A row-sum bound controls
how far selection can change that drift. This gives the explicit
interval without enumerating $2^{128}$ configurations or trusting
a numerical Taylor approximation.

**Trust level — kernel-checked main result, with an independent exact
arithmetic check.** [Moran.interval](lean/Interval.lean) proves the
closed upper endpoint version. [Moran.simultaneous and Moran.layout](lean/Main.lean)
give a separate continuity argument and check the graph description.
The clean Lean 4.33.1 build printed only `propext`, `Classical.choice`, `Quot.sound`
for all three. The [faithfulness map](lean/faithfulness.md) explains
the encoding of the process and the slightly looser strict upper
barrier used by Lean. The probability interpretation of the finite-time
recursion follows by conditioning and continuity from below. The proof
also gives positive derivative advantages for each rule.

A supplementary [exact survey](survey/results.tsv) certifies, among
other cases, a **102-vertex** witness near neutrality (47 internal
vertices per arm). The survey, derivative corollary and reduction to
meeting times are proved on paper with exact arithmetic where needed.
They are outside the Lean claim. Unsampled lengths are discussed in
[CONJECTURES.md](CONJECTURES.md) and [ESCALATION.md](ESCALATION.md).

## Reproduction

Run from this directory. The Python checks use only the standard
library. No network or search is needed.

```sh
python3 -I -B check.py
python3 -I -B mutate.py
python3 -I -B survey/test.py
FC=~/lean/formal-conjectures ./lean/rebuild
FC=~/lean/formal-conjectures python3 -I -B lean/mutation.py
```

* [check.py](check.py) reconstructs the graph directly and verifies
  [cert/H.txt](cert/H.txt) with integers and rational numbers. It
  reports residual ranges 39–61 (Bd) and 42–60 (dB) and strictly
  positive endpoint margins. [mutate.py](mutate.py) requires acceptance
  of the original and rejection of truncation, wrong diagonals and
  symmetric off-diagonal changes for each rule.
* [survey/test.py](survey/test.py) decodes [cert/survey.xz](cert/survey.xz)
  in a temporary directory here, runs the standalone
  [survey/verify.py](survey/verify.py), compares the full transcript,
  checks the stated signs and orderings, and requires a drift failure
  on a symmetric corruption. Allow roughly 400 MB of temporary disk.
  Units of the table are $10^{-9}$ in derivative advantage.
* [lean/rebuild](lean/rebuild) reads compiled Mathlib from the given
  FC installation. It checks that the Lean literals match the integer
  certificate, cleans its own object files, and rebuilds serially with
  two Lean threads. Large decisions use `decide +kernel`. The Lean
  mutation test deliberately prints two compiler errors saying that the
  changed row propositions are false. The script succeeds only if the
  decisions reject the altered rows.
* The search program is untrusted. Optional commands to regenerate
  the main table and survey inputs follow. The generated files stay
  separate from the shipped certificates. Floating-point output may
  vary across platforms. Only the verifier decides validity.

```sh
export TMPDIR="$PWD"
g++ -std=c++17 -O3 solve.cpp -o solve
./solve 2 1 60 3 10000000000 0.000000005 > candidate.txt
python3 -I -B check.py candidate.txt
python3 -I -B survey/generate.py survey/generated
python3 -I -B survey/verify.py survey/generated > survey/regenerated.tsv
diff -u survey/results.tsv survey/regenerated.tsv
```

The solver uses diagonally preconditioned conjugate gradients after
the substitution $h_{ij}=w_iw_j x_{ij}$, with a small signed perturbation
of the source before rounding. Its arguments specify arms, central
leaves, internal path length, end cycle length, integer scale and
subtracted slack. For the optional exploratory search in the log,
run `python3 explore.py`, `g++ -O3 -std=c++17 explore.cpp -o explore` and `./explore`.
No theorem relies on that search.

## Prior work and limits

I found **no earlier settlement in the sources checked**. This does
not establish priority. The prior-work log (unpublished note) records the
version, citation, paper, database and AI-math searches and the
OpenAlex rate limit. The closest results I found were
[weighted simultaneous amplification](https://aleckriebel.com/research/simultaneous-amplifiers-beyond-three-halves/)
and [unweighted dB amplification](https://zenodo.org/records/25261092).
See [NOTES.md](NOTES.md) for the research log.
