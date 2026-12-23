# Open questions and false statements

Notation of [proof.md](proof.md): $`d(L)`$ is the dimension with leak set $`L`$, and $`\nu(L)`$ the largest number of vertex-disjoint paths from $`T=\mathrm{In}\cup\mathrm{Out}`$ to $`L`$. Every compartment has a path to an output. "Modulo p" means ranks modulo $`2^{61}-1`$ at random points. Such ranks are evidence, not proof.

## Conjecture 1: the formula holds for every leak set in the maximal case

If $`d(V)=|E|+|T|`$, then $`d(L)=|E|+\nu(L)`$ for every $`L`$.

*Proved* if $`L`$ misses at most one sink (Theorem 3), and under condition (∗) (Theorem 4). It would follow from:

## Conjecture 2: sharing an eigenvalue costs no rank

For every graph, maximal or not, the rank of $`dc`$ at a generic point without leaks equals its generic rank on all of $`S`$. In other words: if several sinks are forced to share one eigenvalue and everything else is generic, the rank of $`dc`$ does not drop.

**Evidence for both**

* All models with 2 and 3 compartments, and random ones with several sinks (`checks/check_theorems.py`, modulo p). Almost all of these satisfy (∗), so they say little about the open part.
* Eight maximal models with 17 to 22 compartments in which (∗) fails: $`d(L)=|E|+\nu(L)`$ for all 384 leak sets tested. Computed from the definition in rational arithmetic at random points (`checks/run_referee.py maximal`, only with `verify.sh full`).
* Six models with 17 to 26 compartments that are not maximal and in which (∗) fails: no drop of the rank in 30 cases (`checks/run_referee.py cross`, same arithmetic).

**How much this shows:** less than the numbers suggest. A sink can cause a drop only if its characteristic polynomial is determined by its covectors in the upstream variables (the referee's [Extension C](extensions.md), checked by a second AI referee). The [referee report](audit-opus/AUDIT.md) says that this is extremely rare among random sinks fed by at most four compartments. It also reports larger searches, all without a drop. Those search programs are not in this folder, and `verify.sh` does not reproduce their counts.

**Risk.** For three or more sinks, the degree argument in the proof alone would allow a drop. A counterexample, if there is one, would probably have several larger sinks with few flows leaving the output.

## Open question 3: a graph rule for models that are not maximal

Theorem 1 is a computation. Can the leak sets that keep the full dimension be read off the graph? Can $`d(L)`$? This includes finding $`d(V)`$ from the graph, and we know of no rule for that in general.

## False statements

Compartments are numbered from 0. "0→1" is a flow.

| Statement | Counterexample | How checked |
|---|---|---|
| The dimension is always the smaller of the two bounds in Theorem 2, also for models that are not maximal | Flows 2→0, 2→1; inputs 0, 1; outputs 0, 1; no leaks. The dimension is 1, the bounds are 2 and 3. For the map of proof.md only, because no input reaches the output 0: flows 0→1, 1→2; input 1; outputs 0, 2; leak 0, with dimension 2 and bounds 3 and 4 | first by hand, second symbolic |
| One more leak raises the dimension by at most 1 | Flows 0→1, 0→2, 1→0, 1→2, 2→0; inputs 0, 2; output 0. The dimension is 4 without leaks and 6 with a leak at 2 | symbolic |
| The dimension can be found from the Jacobian at a generic point without leaks | The same model with a leak at 2: the Jacobian has rank 5 there, the dimension is 6 | symbolic |
| The dimension is submodular as a function of the leak set | Flows 1→4, 5→1, 5→3, 1→2, 4→0, 2→5, 3→2, 1→3, 2→3, 3→4, 0→3, 2→0, 0→2, 0→1, 5→2; inputs 0, 2, 4; outputs 2, 5. The dimension is 15, 16, 15, 17 for the leak sets {2}, {2, 4}, {2, 5}, {2, 4, 5} | rational arithmetic at three random points |
| In Theorem 1 one may always take $`d=(1,\dots,1)`$ | Flows 0→1, 0→2, 1→0; input 1; output 2; leak 2. The dimension drops from 4 to 3, but this test says "kept" | symbolic |
| A leak set keeps the full dimension as soon as it meets every sink | Flow 0→1; input 0; output 1; leak 1. The dimension is 2, with all leaks 3 | symbolic, and by hand |
| Theorem 1 holds for the 2022 paper's map without removing outputs that no input reaches | Two compartments, no flows; input 0; outputs 0, 1; leak 0 | by hand, `checks/convention.py` |
| In Step 3 of the proof of Theorem 4, several entry vertices are allowed | 23 of 700 random sinks with two or three entry vertices | modulo p, `checks/check_steps.py` |

In the submodularity example, adding the leaks 4 and 5 to the leak at 2 gains 2. Adding only one of them gains 1 or 0. All four numbers are certain lower bounds. That 16 and 15, for {2, 4} and {2, 5}, are not too small rests on the random points.

A remark on Theorem 1: "the leak set meets every sink" need not be added as a condition. It follows from the test, because $`d`$ vanishes on a sink without a leak.
