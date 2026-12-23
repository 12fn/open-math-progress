# Prior work and credit

Checked 22 December 2026, corrected 23 December 2026. We found no public proof or counterexample for the global-stability question. **Conjecture 6.2(1) had been proved in public before us, and so had a result close to our Theorem D** (next section but one). An earlier version of this page said that we had found no public theorem on Conjecture 6.2(1). That was wrong. **The search was incomplete, and there is also real overlap with work by Grasse and Conradi.** We make no priority claim.

## The source

Carsten Conradi, Maya Mincheva and Anne Shiu, [*Emergence of oscillations in a mixed-mechanism phosphorylation system*](https://doi.org/10.1007/s11538-019-00580-6), *Bulletin of Mathematical Biology* 81 (2019), 1829–1852, [arXiv:1809.02886](https://arxiv.org/abs/1809.02886). The questions are in §6. Page numbers here refer to arXiv version 2.

* Proposition 3.1 gives the unique steady state. Theorem 4.5 gives simple Hopf points at the Table 1 rates for generic parameters, and the continuations in Figure 4 are labelled supercritical.
* Proposition 4.1 and Theorem 4.2 give unstable steady states by letting the free kinase grow. The phosphatase and substrate totals are not held fixed there, so they do not settle Conjecture 6.2(1).
* Figure 5(C) shows simulated oscillations at $`(P,S)=(8,40)`$ for $`K=100,\,1000,\,10000`$.

The network and its first oscillations are from Thapanar Suwanmajo and J. Krishnan, [*Mixed mechanisms of multi-site phosphorylation*](https://doi.org/10.1098/rsif.2014.1405), *Journal of the Royal Society Interface* 12 (2015), model 22. Conradi and Shiu, [*Dynamics of posttranslational modification systems: recent progress and future directions*](https://doi.org/10.1016/j.bpj.2017.11.3787), *Biophysical Journal* 114 (2018), simulate it at $`(P,S)=(8,40)`$ and $`K=100`$ in their Figure 3.

## Earlier public proof for Conjecture 6.2

**Shawn Zeng (Zijian Zeng)**, GitHub user ArtificialZeng, has a folder on this model in the public repository [AI-Biology-Lab](https://github.com/ArtificialZeng/AI-Biology-Lab/tree/main/projects/mixed-phosphorylation). Its commits are dated 25 and 26 October 2026, and it describes itself as AI-assisted and without external human review. At the Table 1 rates with $`P=8`$ and $`S=40`$, the totals of the source's Figure 5(C), it states the following.

* For every $`K\ge 4660166/209569`$, about 22.2, the steady state has exactly two unstable and four stable directions. This proves Conjecture 6.2(1).
* For every sufficiently large $`K`$ there is an attracting periodic orbit near that of a limit system. The proof uses rigorous interval integration and gives no explicit bound for "sufficiently large".
* The period is $`T_\infty+T_1/K+O(K^{-2})`$ with $`T_\infty\approx4.692096`$ and $`T_1`$ between 7.657 and 7.684. So on this family the oscillation is not exactly independent of $`K`$ either.

**What this leaves for us.** Theorem B is a second choice of totals, with the exact threshold and a partial Lean check. Theorem D is the same kind of result at those totals, with convergence of the $`x_5`$ curve itself. The answer to the global-stability question (Theorems A and C) does not appear there. We have read the statements in that folder and have not checked its proofs. Our work did not use it.

## The closest talks: robustness under changes in total kinase

**Kim-Joao Grasse**, partly with **Carsten Conradi**, has presented work on this very question.

* A 2023 poster in Berlin is about how robust the oscillations of mixed double phosphorylation are when the total kinase changes ([programme, poster 48](https://www.sbhdberlin.org/pdf/SBHD2023_Poster_Session_Program.pdf#page=3)).
* A talk in Göttingen in March 2025 compares robustness in the cyclic distributive and the mixed network ([programme](https://www.asim-gi.org/fileadmin/user_upload_asim/ASIM_OA/FG_SUG/WS_G%C3%B6ttingen_2025_Program_final.pdf#page=1)).
* A June 2025 abstract studies changes in the total amount of the processive phosphatase in the network with the two enzymes swapped, which is the same mathematical problem ([BIOMATH abstract](https://biomath.math.bas.bg/biomath/index.php/bmcs/article/download/1787/1594/7828)).

This overlaps with our Theorems B and D. The public texts state no theorem, rates or totals, so we could not compare results. Someone who knows this work should be asked before Theorem B or D is called new.

## Other work on this network

* **Badal Joshi and Tung Nguyen**, [arXiv:2611.02523](https://arxiv.org/abs/2611.02523), Corollary 8.9(3), equation (79) and §9, prove uniqueness of the steady state, absence of boundary equilibria and persistence for this network. They flag Conjecture 6.1 as open. Their example of a supercritical Hopf point has a different structure of intermediates.
* **Shodhan Rao**, [*Stability analysis of the Michaelis–Menten approximation of a mixed mechanism of a phosphorylation system*](https://doi.org/10.1016/j.mbs.2018.05.001), *Mathematical Biosciences* 301 (2018), and **Hwai-Ray Tung**, [arXiv:1712.03594](https://arxiv.org/abs/1712.03594), study the Michaelis–Menten reduction, where the steady state is globally stable and there are no oscillations. That is a different, smaller system. Our examples do not contradict it.

## Similar phenomena in other networks

* Chan Ho Park, [Zenodo 25010689](https://doi.org/10.5281/zenodo.25010689), certifies subcritical Hopf points in a ten-species cyclic distributive network.
* Michael Mislan, [Zenodo 23438810](https://doi.org/10.5281/zenodo.23438810), gives one for three-site sequential distributive phosphorylation.

## Tools

The Hopf theorem and the formula for the first Lyapunov coefficient are used as in Yuri Kuznetsov, [*Andronov–Hopf bifurcation*](http://www.scholarpedia.org/article/Andronov-Hopf_bifurcation), *Scholarpedia* 1(10), 1858 (2006). Computer-assisted proofs of periodic orbits by validated integration and by Fourier series are established methods.

## How we searched, and what is missing

We searched arXiv, Zenodo, DataCite, Semantic Scholar, OpenCitations, Europe PMC, the authors' pages, thesis records, MathOverflow and several lists of recent AI results. Three gaps remain.

* OpenAlex reports 36 works that cite the source. It refused the full list, so we could not go through them one by one.
* MathDB has an entry (381417) for Conjecture 6.2. The site refused access. Another index listed the problem as open.
* Search of code and repositories on GitHub was limited. This is how we missed the repository above at first.

## How this work came about

An earlier AI literature search for this project found the questions and suggested the starting parameters for Theorems A and B. The proofs of both, the checks and the Lean files were made by a second AI agent. The AI referee added the explicit orbits, the exact thresholds and Theorem D. A further AI session rechecked the orbits and wrote this page.
