# Exact maximum for the 17-wire average-swap sorter

> **Checking status (20 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex), attacked by an independent AI referee from a different vendor (Anthropic Claude) that wrote its own code, and audited for prior work on the web. Not checked by any human.
>
> **Second-machine check (20 December 2026):** **CONFIRMED.** The network sorts, the exact maximum is 53, and the given input attains it. Mathematics only; Lean and prior work were not re-checked there.


**Verdict — 53 swaps.** The upper bound holds for every permutation. This input attains it, with ranks listed on wires 0 through 16.

**Prior work and verification (audited 20 December 2026).** [Dobbelaere's table](https://bertdobbelaere.github.io/sorting_networks_avgswaps.html#N17L71D12) lists the trivial bound ≤ 71 for this network, which is from Bendkule's preprint. Exact maxima are public for the smaller rows, but we found none for this network. An independent [Opus referee](audit-opus/AUDIT.md) recomputed the maximum by an exact dynamic program over all 2¹⁷ subsets, with two different edge-cost methods (both give 53), checked that the network sorts, and rebuilt the Lean proof. The Lean proof covers the swap bound; sortedness is checked by program. A second AI reader (Claude) checked the page again on 23 December 2026: it recomputed the maximum over all 2¹⁷ subsets with its own program and matched every entry of the stored certificate. Its corrections are included.

```text
14 7 11 16 3 12 9 5 1 13 10 6 2 15 8 4 0
```

## Statement settled

The question is the exact maximum swap count of **this specific network** over permutations.

The [Dobbelaere average-swap table](https://bertdobbelaere.github.io/sorting_networks_avgswaps.html#N17L71D12), dated 12 December 2026, gives the row “17 71 12 24.90392940 ≤ 71”. The last column of numbers is the maximum-swap bound. For this row it can be replaced by **53**.

The paper behind the construction is Shlok Bendkule's [Figshare preprint](https://doi.org/10.6084/m9.figshare.35306311.v1), [§4.1 and Table 4, p. 6](https://ndownloader.figshare.com/files/72524062). The table's witness file is [Sort_LS_17_71_12.json](sources/Sort_LS_17_71_12.json), extracted from the [certificate bundle](https://ndownloader.figshare.com/files/72524065). Its SHA-256 is `c4e768f51a1dbef8abd0d323f894ff1839713abce65df62d073ee5e1cbc2b59e`. The ordered pairs match the [archived catalogue rows](sources/row.html). The paper gives a mean, not a maximum. I found no arXiv edition. A related [aiXiv v2 paper](https://aixiv.online/abs/2612.03872) by Bendkule also reports a mean. Its §2.1 already contains the decomposition used here: for each rank, split the keys into those below, equal to and above it, and count a swap at the rank of its smaller key. Bendkule averages these counts to get the mean. This page maximises their sum over chains of subsets.

Precisely, for this fixed sequence of 71 ascending comparators in 12 layers, count one swap when the value at the first endpoint exceeds the value at the second immediately before the comparison. Maximize the sum over bijections from the 17 input positions to the 17 ranks. I make no optimality claim across networks and do not certify the displayed mean.

## Proof and trust level

**Lean kernel verified, with independent standalone certificate verification.** See [proof.md](proof.md) for the proof, comparator list, and layer-by-layer witness trace. [Sort17.maximum](lean/Result.lean) proves the universal upper bound and attainment. The large checks use `decide +kernel`. Lean reports only `propext`, `Classical.choice` and `Quot.sound`. [faithfulness.md](lean/faithfulness.md) maps the model to the sources and explains the packed arithmetic.

The search tracks a single distinguished key among smaller and larger ones. It supplies a [witness](cert/witness.txt) and [one byte per subset](cert/potential.bin). The independent [checker](check.py) instead simulates all 131,072 binary inputs. The new swap flags between consecutive thresholds count exactly the swaps whose smaller key has the intervening rank. The checker verifies the 1,114,112 directed subset inequalities and both endpoint labels. Summing along a permutation gives the bound. Lean proves the threshold identity and verifies the upper bound using bit operations on whole columns of subsets. Neither verification needs to trust the search or a solver.

The formal theorem refers to the concrete comparator list in [Data17.lean](lean/Data17.lean). Connecting that list to external files is a transcription and provenance check, outside the kernel. Both local comparisons and a fresh download check passed. I know of no mathematical gap for the stated problem. The [prior-work check](PRIOR_WORK.md) found no earlier exact value for this list. It cannot guarantee novelty.

## Reproduction

Run from this directory. The [scope wrapper](scope) uses `systemd-run --user --scope -q -p MemoryMax=6G` and binds to CPUs 0–3. The offline checks used Python 3.12.3 with the standard library, Bash, and Lean 4.33.1 with the built Mathlib under the specified FC checkout. No package downloads are needed.

**Verify the stored files without searching.**

```bash
sha256sum -c SHA256SUMS
./scope python3 check.py
./scope python3 mutate.py
FC="$HOME/lean/formal-conjectures" ./scope lean/check
```

* The Python checker should report 53 witnessed and upper bound 53. It also checks disjoint layers, all binary sorting outputs and the witness's sorted output.
* [mutate.py](mutate.py) first checks the originals. It then requires specific rejections of a valid permutation with the wrong score, a changed endpoint and a zeroed internal label at mask 65536.
* [lean/check](lean/check) runs [audit.py](lean/audit.py), recompiles the local modules in order, prints the dependencies of the theorem, and checks [Mutate.lean](lean/Mutate.lean). The negative cases prove the corrupted upper certificate returns false and the altered witness fails the score test.

**Regenerate and verify from scratch.** This deterministic command overwrites the two files in `cert/` and `lean/Data17.lean`, verifies their digests, and runs the positive and negative checks. [replay](replay) shows each step, including [search.py](search.py) and [generate.py](lean/generate.py).

```bash
FC="$HOME/lean/formal-conjectures" ./scope ./replay
```

**Optional online provenance check.** Run `./scope python3 sources/verify.py` to verify the paper and archive digests, compare the JSON bytes inside the archive, and check both catalogue rows. A later table revision can change the online result. The offline theorem stays tied to the pinned list. [PRIOR_WORK.md](PRIOR_WORK.md) describes how to repeat the bibliographic searches.
