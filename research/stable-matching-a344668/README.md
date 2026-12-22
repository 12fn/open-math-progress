# A344668(5) = 301374213542975416320

> **Checking status (20 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex), attacked by an independent AI referee from a different vendor (Anthropic Claude) that wrote its own code, and audited for prior work on the web. Not checked by any human.
>
> **Second-machine check (20 December 2026):** **CONFIRMED.** An independent count on our second machine gives 301374213542975416320 for n = 5. It matches brute force from the definition at n = 2, 3 and the OEIS value at n = 4. It uses the same pointer-cycle criterion and a similar subset-transform count, written separately. Mathematics only; Lean and prior work were not re-checked there.


**Verdict — settled by exact computation.** For five labelled men and five labelled women, each with a strict complete ranking of the other side, exactly **301,374,213,542,975,416,320** preference profiles have exactly one stable matching. For each prescribed matching the count is **2,511,451,779,524,795,136**. Under independent uniform rankings the exact probability is

**Prior work and verification (audited 19–20 December 2026).** OEIS [A344668](https://oeis.org/A344668) ends at n = 4 (65,867,261,184), as do Borodin et al. (arXiv:2201.00645) and their 2024 journal version. Drgas-Burchardt asks the general counting question. We found no published or claimed value for n = 5 (Karpov and Du–Li give samples and simulation curves only). Our independent [Opus referee](audit-opus/AUDIT.md) reproduced n ≤ 4 by brute force, the exact n = 5 value with separate code, and the probability 0.48673618… by a lemma-free Monte Carlo over 4·10⁹ profiles (z = −1.38). Unpublished; no human mathematician has checked it.

```math
\frac{301374213542975416320}{120^{10}} =
\frac{3270119504589577}{6718464000000000}.
```

## Statement settled

Borodin et al., [*Sequences of the Stable Matching Problem*, arXiv:2201.00645v1, §5, p. 17](https://arxiv.org/pdf/2201.00645#page=17), describe A344668 immediately after Table 4 with the words

> It is the number of profiles for n men and n women that result in one stable matching

Their first row ends with the $n=4$ entry. This result supplies the $n=5$ entry of that row and of [OEIS A344668](https://oeis.org/A344668/internal). The paper defines the sequence without posing this particular next term as a conjecture. The general counting question also appears in [Drgas-Burchardt, p. 50](https://bibliotekanauki.pl/articles/30146858.pdf#page=2). No other row of the order-five distribution is claimed here.

## Evidence and trust

**High confidence, computer-assisted proof with partial formal verification.** The [proof](proof.md) includes a general criterion for uniqueness, two exact counting identities, their derivations, a description of every certificate field and the arithmetic bounds. The [standalone checker](check.py) needs only Python and [the certificates](cert/). It constructs disjoint cycles recursively, tests individual rank permutations and sums edge markings by row. It checks every graph key, signed multiplicity and graph count, even for classes with coefficient zero. It checks the order-five subtotals for each first permutation, then the fixed counts, totals and reduced probabilities through order five.

Two computations reach the same result. [forest.py](forest.py) counts acyclic pointer choices on willingness masks by a subset transform. [graphs.py](graphs.py) uses inclusion–exclusion and packed polynomial multiplication. They share the mathematical uniqueness criterion, with separate code and counting steps. The checker imports neither. The [mutation test](mutate.py) accepted the unaltered certificates and rejected seven corruptions including an increment by one in the answer, a changed graph count, and a missing graph.

[Lean](lean/faithfulness.md) proves the general signed counting formula from the actual profile cardinality, abstract packing lemmas and, separately, the exact evaluation of the compressed expression. The kernel checks the large computations with `decide +kernel`. The only dependencies printed are among `propext`, `Classical.choice` and `Quot.sound`. The correspondence between the general sum and the specific arithmetic code is proved in the paper proof. It remains outside the Lean formalisation. Verification therefore still requires reading that argument and trusting the chosen verifier and runtime.

## Reproduction

Run from this directory. Python 3.12 with the standard library suffices for the decisive check and all mutations, with no network access or Lean installation required.

```bash
python3 check.py
python3 mutate.py
```

The first command must print five rows ending in `ACCEPT`. The last row has 35 graph keys. The second must accept the control and print seven rejections, exiting successfully. It uses private temporary copies under this directory.

For a single replay including both generators and Lean, run

```bash
FC=~/lean/formal-conjectures bash replay.sh
```

Equivalently, the additional checks beyond the two Python commands above are

```bash
set -o pipefail
python3 forest.py | cmp - cert/counts.txt
python3 graphs.py | cmp - cert/graphs.txt
FC=~/lean/formal-conjectures bash lean/run.sh
```

The certificate [subtotals.txt](cert/subtotals.txt) records the seven values and factors used in [Arithmetic.lean](lean/Arithmetic.lean), in proof §5 order. The checker derives them independently from the cycle families. The Lean script uses Lean 4.33.1 and reads the prebuilt dependencies under FC. No build in FC is required. A full replay passed here in about 54 seconds with peak resident memory below 3 GiB.

## Prior work and scope

I found no earlier exact answer in the [recheck](PRIOR_WORK.md). The [journal version](https://cs.uwaterloo.ca/journals/JIS/VOL27/Khovanova/khova32.pdf#page=18) and the OEIS entry still stop at four. [A368419](https://oeis.org/A368419/internal) covers other multiplicities at order five. Citation coverage was incomplete because of rate limits. In particular I could independently identify only two of three OpenAlex citing links. I make no claim of priority. See also the [log](NOTES.md), [conjecture record](CONJECTURES.md) and [assessment](ESCALATION.md).
