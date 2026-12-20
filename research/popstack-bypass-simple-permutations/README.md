# Simple permutations sortable by two parallel pop stacks with a bypass (Cioni–Ferrari–Smith, §9.2)

**Status: rediscovery.** We give an independent paper proof directly from the sorting machine. The enumeration and the exceptional odd permutation already appear in Lean.

**Prior work (audited 19 December 2026).** [Cioni–Ferrari–Smith, Proposition 8.2](https://arxiv.org/pdf/2503.08285) identifies the parallel machine with the class avoiding nine patterns. [PP25, Conjecture 8](https://sites.cs.st-andrews.ac.uk/pp25/program/booklet-pp25.pdf) confirms the parallel reading of §9.2. Following [preregistration 11689](https://github.com/the-omega-institute/trureturing/issues/11689), AlyciaBHZ’s [PR 12068, merged 2 October 2026](https://github.com/the-omega-institute/trureturing/pull/12068) used insertion and deletion of the minimum. For [that exact class](https://github.com/the-omega-institute/trureturing/blob/dev/D5/S3/Combinatorics/PopStack/PopStackDefs.lean), [`PopStackSimple.result`](https://github.com/the-omega-institute/trureturing/blob/dev/D5/S3/Combinatorics/PopStack/PopStackSimple.lean) gives the same Fibonacci count and hence the same generating function. The [odd exception](https://github.com/the-omega-institute/trureturing/blob/dev/D5/S3/Combinatorics/PopStack/PopStackExtra.lean) also agrees. Incrementing the alternating two-chain word and appending 1 leaves a prefix of length 2k that is an interval.

## Source

- L. Cioni, L. Ferrari, R. Smith, [arXiv:2503.08285](https://arxiv.org/abs/2503.08285) v1, §9.2; [Discrete Math. 349 (2026) 114964](https://doi.org/10.1016/j.disc.2025.114964). In v1 the heading of §9.2 says "in series" but the conjecture says "in parallel"; the machine of §8 is used as defined there.
- Conjecture: with a_n the number of simple permutations of size n sortable by two parallel pop stacks with a bypass, a_n = F_{2n−5} − 1 for odd n ≥ 3 and a_n = F_{2n−5} for even n > 3.

## Theorem

For all n ≥ 3, a_n = F_{2n−5} − [n odd]; generating function x^4(2 − 2x + x^2)/((1 − x^2)(1 − 3x + x^2)). The "−1 for odd n" is a single excluded permutation k+1, 2k+1, k, 2k, …, 2, k+2, 1 of size 2k+1.

Proof idea (`proof.md`): a greedy canonical run decides sortability (§1); non-simplicity of a sortable permutation is characterised by four interval conditions (§2); the move words of simple sortable permutations form an explicit grammar over Smirnov-word blocks minus two exceptional families (§3); transfer to generating functions (§4).

## Verification

Paper proof only. Not formalised by us (the prior solution has a Lean version). Reviewed once by an independent model referee (`REFEREE.md`: no false statement, three small gaps, all fixed in the current text), not by a human. The scripts cross-check each lemma on small cases:

| Script | Checks | Range |
|---|---|---|
| `scripts/simples.c` | brute force via the pattern basis of the paper's Prop. 8.2; simples counted and listed | n ≤ 14 |
| `scripts/check_machine.py N` | canonical run ⇔ some run sorts ⇔ avoids the nine patterns | n ≤ 8 / 9 |
| `scripts/check_structure.py N` | Lemmas 2.2, 2.3, 3.1, Theorem 2.1 | n ≤ 12 |
| `scripts/check_grammar.py N simples14.txt` | Theorem 3.2: grammar words = brute-force simples; counts | n ≤ 14 |
| `scripts/count.py N` | §4 generating functions, exact power series | n ≤ 300 |
| `referee-code/` | referee's independent code (exhaustive machine DFS, patterns, g.f.) | see `REFEREE.md` |

Rebuild: `gcc -O2 -o simples scripts/simples.c && ./simples 14 simples14.txt`. Plain Python 3 / C, no dependencies.

## Files

- `proof.md`: the proof. `REFEREE.md`: the referee report. `novelty.md`: the literature check (written before the prior solution was confirmed).
- `scripts/`, `logs/`: checks and outputs (`scripts/simples14.txt` lists the simples up to n = 14).
- `referee-code/`: referee's code and `run12.log` (large regenerable permutation lists dropped).
