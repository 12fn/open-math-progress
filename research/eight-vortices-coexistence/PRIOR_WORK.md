# Prior work and credit

Checked 22 December 2026. The stable twofold pattern, the approximate place where it loses stability, and the conjecture that an asymmetric pattern becomes stable nearby are earlier work of the authors below. We found no earlier proof, computation or claim of two stable symmetry types at the same momentum, of the full coexistence interval, or of the energy crossing. Not finding one is not proof that none exists, and we make no priority claim.

## Who asked

K. Constantineau, C. García-Azpeitia, L. C. García-Naranjo and J.-P. Lessard, [*Determination of Stable Branches of Relative Equilibria of the N-Vortex Problem on the Sphere*](https://doi.org/10.1007/s00220-024-05220-2), *Communications in Mathematical Physics* 406 (2025), article 47. The manuscript is [arXiv:2309.04320](https://arxiv.org/abs/2309.04320), last changed on 6 November 2023 (version 2).

* For eight vortices they certified, by computer-assisted proof, a stable branch with fourfold symmetry for $`0.2\le\omega\le1.6`$ and one with twofold symmetry for $`1.62\le\omega\le1.9`$. The same ranges are in their file [N8.m](https://github.com/BaronNashville/vortices_code/blob/main/Continuation%20Parameters/N8.m).
* They observed numerically that the twofold branch loses stability near ω = 1.94 and µ = 3.12, and conjectured that an asymmetric relative equilibrium gains stability around these values (p. 45 of the manuscript; the full sentence is quoted in the [README](README.md)). They do not assert coexistence.
* **How far this overlaps with our result.** Their energy diagram (Fig. 6.3 of the manuscript, [Fig. 5](https://link.springer.com/article/10.1007/s00220-024-05220-2/figures/5) of the published article) also shows the twofold branch, with existence proved but not stability, beyond the segment above, to near µ = 3.12. If their branch and our twofold path are the same, as the numbers suggest, then their certified stable segment ends at $`\mu\approx3.0655`$. That is already inside our coexistence interval, so part of the twofold side was known.
* **Their work on leaving the twofold branch.** The [first version of N8.m](https://github.com/BaronNashville/vortices_code/blob/ac534ff2e53684f8141d7acf8f3958d5d9c99398/Continuation%20Parameters/N8.m#L35-L69) (October 2023) contains switched-off blocks headed "Second Bifurcation & Switching to zero symmetry" and "Third Bifurcation". Their start points are saved [here](https://github.com/BaronNashville/vortices_code/blob/cc6d37b139d2eb0f5390dbb88fd614bc3d565a42/Old%20Data/p0n8m1_bif_1.mat) and [here](https://github.com/BaronNashville/vortices_code/blob/cc6d37b139d2eb0f5390dbb88fd614bc3d565a42/Old%20Data/p0n8m1_bif_2.mat). We read both files. The first is a twofold pattern with $`\mu\approx3.12503`$ and $`\omega\approx1.93985`$, close to our $`P`$, with a direction that breaks the half-turn symmetry. The second is twofold to about five digits, at $`\mu\approx4.0845`$ and $`\omega\approx2.6914`$. So the authors had at least prepared a numerical continuation of the asymmetric branch, and may have followed it. We found no saved asymmetric pattern with its stability, no statement about coexistence and no energy comparison in the repository.
* The conjecture is theirs, and so is the first numerical sign of the loss of stability.

## What was known

* **Dirksen (2012).** [Tobias Dirksen's master's thesis](https://ross.aoe.vt.edu/papers/dirksen-2012-thesis.pdf) (chapter 6 and appendix D.7) lists 43 numerically computed relative equilibria of eight identical vortices on the sphere, four of them with no symmetry, at the single angular velocity ω = 1/2 in the units used here. It leaves their stability open. The solutions studied here have ω between about 1.88 and 1.96, and the asymmetric ones still have a mirror plane.
* **Symmetric patterns.** Chjan Lim, James Montaldi and Mark Roberts, [*Relative equilibria of point vortices on the sphere*](https://doi.org/10.1016/S0167-2789%2800%2900167-6), *Physica D* 148 (2001), 97–135, treat existence and bifurcations by symmetry, including existence at prescribed momentum (Theorem 3.5). They do not give a pair of stable patterns of eight vortices as here. Frédéric Laurent-Polz, James Montaldi and Mark Roberts, [*Point vortices on the sphere: Stability of symmetric relative equilibria*](https://doi.org/10.3934/jgm.2011.3.439), *Journal of Geometric Mechanics* 3 (2011), 439–486, treat stability.
* **Methods.** Symmetry reduction, the use of energy at fixed momentum to prove stability, and computer-assisted continuation of solution branches are all established methods. None of them is new here.

## Related work on other questions

* [Pomaro, arXiv:2611.23270](https://arxiv.org/abs/2611.23270) (2026) treats 24 and 60 vortices with octahedral and icosahedral symmetry.
* Armentano, Bentancur, Carrasco, Fiori, Valdés and Velasco classify critical arrangements of the logarithmic energy for at most six points ([conference version](https://doi.org/10.1145/3747199.3747575), [journal version](https://doi.org/10.1016/j.jsc.2026.102570)). That is the case without rotation.
* [Kryvonos, Liehr and Taylor, arXiv:2609.22077](https://arxiv.org/abs/2609.22077) (2026) find the energy minimizer for eight points on the sphere, a square antiprism, with no condition on the momentum. That minimizer has momentum zero.
* The [eight-vortex problem on Left to Solve](https://lefttosolve.com/physics/p/relative-equilibria-eight-identical-point-vortices) is about vortices in the plane. Classifications are claimed there in entries [222750](https://github.com/lefttosolve2/open-math-agents/pull/222750), [249465](https://github.com/lefttosolve2/open-math-agents/pull/249465) and [297484](https://github.com/lefttosolve2/open-math-agents/pull/297484). We did not check them.

## What was searched

This page combines three literature searches with the referee's own check. The last search looked for the final statements, item by item.

* Citing papers in Semantic Scholar, OpenAlex, Crossref and OpenCitations, and the authors' publication pages and [code repository](https://github.com/BaronNashville/vortices_code).
* arXiv, DataCite and Zenodo, by title, identifier and topic (vortex, sphere, relative equilibria, stability, bifurcation, energy at fixed momentum, eight charges, logarithmic Thomson and Fekete problems), and by the numbers found here.
* Public collections of AI-produced mathematics, among them [Left to Solve](https://lefttosolve.com), [Is It Solved](https://isitsolved.com), [armchair-mathematics](https://github.com/incrediblecrab/armchair-mathematics) and the [AI math catalogue](https://github.com/icyklop/ai-math-catalogue), as well as OEIS and MathOverflow.

## What could not be read

* **Two citing records.** OpenAlex reports five papers citing the source. We identified three. The other two, one from 2025 and one from 2026, could not be named because the service refused the request.
* **The published journal text.** Only the abstract, figures, notes and references were available, not the typeset §6.2, so we do not know whether formula (2.7) or the value 3.05 was corrected in print. All remarks about the paper refer to arXiv version 2.
* **GitHub.** Searching all of GitHub was refused, and a few very large collections were searched only in part.
* Work that is not indexed, or that uses other names, would be missed.
