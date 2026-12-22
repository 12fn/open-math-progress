# Two orbit families at every resonance of the vertical Hill orbit

> **Checking status (22 December 2026):** computer-assisted paper proof with exact interval arithmetic, not in Lean. It relies on two of our earlier AI-checked pages. Written by an AI agent (OpenAI GPT-6.3 Astra, via Codex), then attacked by a separate AI referee from another vendor (Anthropic Claude), which found no error in the main results and asked for corrections to one guard in the code, the reading of the conjecture and the scope, all applied. **Re-checked on our other machine** (22 December 2026) by a separate AI session, which integrated the full equations with its own code, found both families as actual orbits in the cases it tried, and asked for two stronger tests in the checkers, now added. **No human expert has reviewed it.**

**Result.** In Hill's lunar problem, a satellite can fall straight down onto the Moon along the vertical axis and bounce back up. Aydin and Batkhin conjectured which periodic orbits split off from $`q`$ turns of this vertical orbit when a stability index hits a resonance $`\cos(2\pi p/q)`$. We prove the local form of their conjecture for every resonance with $`q>2`$, at every height. No resonance is excluded.

For any height $`h>0`$ with an index $`\cos(2\pi p/q)`$, $`0<p/q<1/2`$ reduced, two distinct families of collision-free, nonplanar periodic orbits approach the vertical $`q`$-cover. Their least periods tend to $`q`$ times the period of the vertical orbit.

| $`q`$ | First family | Second family | Time between the indicated normal crossings |
|---|---|---|---|
| odd | P1 to C1 | P3 to C3 | half the least period |
| $`2\bmod4`$ | P1 to C3 | P3 to C1 | a quarter of the least period |
| $`0\bmod4`$ | P1 to P3 | C1 to C3 | a quarter of the least period |

P means a crossing near the top of the vertical orbit and C a crossing near the collision. The number 1 means a perpendicular crossing of the plane $`y=0`$, and 3 of the plane $`x=0`$. Odd families have one vertical reflection symmetry and even families have both.

**How it is proved.** A paper argument with exact interval computation, in [proof.md](proof.md). It is not in Lean. It uses two of our earlier results as lemmas: the [reduction on the vertical axis](../hill-problem-elliptic-range/README.md) and the [list of 23 exceptional heights](../hill-problem-exceptional-heights/README.md). Those are also computer-assisted, and no human expert has reviewed them.

**Source.** C. Aydin and A. Batkhin, Celest. Mech. Dyn. Astron. 137 (2025) 12, §2.4.2, [arXiv:2410.21245](https://arxiv.org/abs/2410.21245).

## Scope

- In the conjecture the paper prints “Orbits of the first family have symmetry $`\rho_1`$ – $`\rho_1`$, and orbits of the second one have symmetry $`\rho_2`$ – $`\rho_2`$” for odd $`q`$, and $`\rho_1`$ – $`\rho_2`$ and $`\rho_2`$ – $`\rho_1`$ for even $`q`$. We read $`\rho_2`$ as $`\rho_3`$. The paragraph before the conjecture and its closing sentence both use $`\rho_1`$ and $`\rho_3`$. The printed version is also impossible here, because $`\rho_2`$ turns $`z`$ into $`-z`$ and so swaps the upper vertical orbit with the lower one.
- The theorem covers $`q>2`$ only, not the paper's remarks for $`q=1`$ and $`q=2`$.
- It proves that the two families exist near the vertical orbit. It does not count all nearby families or follow them globally.
- Both indices can lie strictly between $`-1`$ and 1 only below $`h\approx0.7607`$ and in a short window from about 1.3080 to 1.3181. Above $`h\approx1.31808`$ there is no such index, so the statement says nothing there.
- If both indices have the same order $`q`$, we do not claim four families. We do not know whether both rotations are ever rational at the same height.

## What was known

Aydin and Batkhin computed families of this kind numerically for $`q=3`$ to 6, and gave the stability windows and the end height 1.31808046. Belbruno, Frauenfelder and van Koert proved interval bounds for five of the special heights. Joung, Koh and van Koert found four branches numerically at the triple cover, and Park and Howell published a table of predicted symmetry types in November 2026. We found no earlier proof for all heights. Our own earlier pages proved it outside 23 special heights and only when the other index does not also return. See [PRIOR_WORK.md](PRIOR_WORK.md).

## What removes the exceptions

- **Both modes return together.** A quartic Hamiltonian integral, averaged over two circles, has coefficients $`A,B,C`$ with $`4AC-B^2<0`$ on both intervals where two modes are elliptic. One of the two detunings can vanish, but not both. Where one does, a scalar equation with a cubic leading term still has a real root.
- **Extra relations between the two angles.** The proof treats the angle-sum resonance for either sign, and certifies a usable mixed direction at every possible third harmonic. All of these occur with $`q>12`$.
- **The maximum of the rotation.** There the height shifts linearly in the amplitude.
- **The height where the crossing speed vanishes to first order.** Its cubic coefficient lies in $`[3.960257,3.961241]`$.
- **The height where the two indices meet.** The shooting determinant has a simple zero.

At one of the third harmonics, near $`h=0.6020`$, the certified ratio of the two modes is only about $`10^{-5}`$, so the direction there is mixed in name only.

## Reproduce

Run from this folder on 64-bit Linux with Python 3.12, a C++17 compiler, the GMP 6 runtime and the user systemd manager. No Python packages or network are needed. The sampler is built from [transfer.cpp](../hill-problem-exceptional-heights/transfer.cpp) in the neighbouring folder, so keep the repository layout.

```sh
./scope bash run.sh          # rebuild the 312 enclosures, then check everything
./scope bash run.sh --check  # check the stored data only
```

The short replay trusts the stored data. The full replay tests the enclosures. For the five lower height ranges [checks.py](checks.py) compares neighbouring data files, but the sixth range has no neighbour, so an error there is caught only by the checksums and the full replay. Both compare the data with [SHA256SUMS](SHA256SUMS) and the result with [verification.log](verification.log), which records the 614 terminal boxes, the possible relation ranges and the checks at each special height.

[checks.py](checks.py) and [crosscheck.py](crosscheck.py) are extra tests. The second compares the cubic map with direct numerical integration, in floating point, and is not part of the proof. The status of each pattern we noticed is in [CONJECTURES.md](CONJECTURES.md).

An [AI referee](audit-opus/AUDIT.md) read this proof, rebuilt the certificate, found sample orbits with separate code, and found no mathematical error. A second AI referee on another machine reached the same conclusion.
