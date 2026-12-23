# Prior work and credit

This is a short version of searches made by AI agents on 23 December 2026. No human expert has checked it. **We found no earlier proof or disproof of Conjecture 3.3**, beyond what the authors prove themselves. We do not claim to be first.

## The source

Masato Kimura, Hirotaka Kuma, Yikan Liu, Kazunori Matsui, Masahiro Yamamoto and Zhenxing Yang, *Threshold dynamics in time-delay systems: polynomial β-control in a pressing process and connections to blow-up*, [International Journal of Dynamics and Control 14(2) (2026), article 75](https://doi.org/10.1007/s40435-026-02011-6); open copy [arXiv:2508.07268](https://arxiv.org/abs/2508.07268) (version 2, November 2025). We read the open copy. From this paper come:

* the model, the function $`g`$, and Conjecture 3.3;
* Theorem 3.2: a solution that reaches the target stays below it before and above it after;
* Proposition 3.4: the comparison (3.7) for $`0<t\le2`$;
* a practical estimate, $`g(\beta)\approx1-0.79\,\beta^{-0.94}`$, from a regression on $`\beta\in[4,100]`$;
* Proposition 5.3: a consequence for blow-up, under the assumption that Conjecture 3.3 holds.

The paper calls a rigorous proof "an important open problem". It states the conjecture for gains in $`(0,1)`$. Our theorems hold for every gain $`w>0`$, which is slightly more.

**Lean files.** Google DeepMind's collection formal-papers-2025 has an AI-written Lean version of parts of the paper. By its own description it proves the result for $`t\le2`$ and leaves Conjecture 3.3 as an explicit hypothesis. We read this description, not the Lean code.

## Result by result

| Result here | What was known |
|---|---|
| Threshold $`g(\beta)`$ for the constant history | For $`\beta=1`$ the value $`1/\mathrm e`$ is classical (Győri and Ladas 1991). For $`\beta>1`$ we found nothing earlier. |
| Larger gain, larger $`u`$, at every time | $`t\le2`$: the authors. For $`\beta=1`$, before the crossing, it is probably covered by comparison theorems for linear equations (Kwong and Patula 1987, not read by us). |
| Order in $`\beta`$ at the threshold | Nothing earlier found. Fixed points of this type are a classical tool. In other words, (3) in the proof is a known fact about stochastic orders. |
| Decay at the threshold | **The double-exponential scale is known** (Olach 2004; Tang 2002). We found the sharp form $`-\log(1-u)=\beta^t(P(t)+o(1))`$ for this history in no work that we read. Two papers that might contain it are unread, see below. |
| Decay below the threshold | The rate is that of the ordinary equation $`v'=-wv^\beta`$. Its proof for the delay equation may be routine. |
| $`g`$ is close to $`\beta/(\beta+1)`$ | Nothing earlier found. |
| General feedback $`F`$ | The threshold for general monotone histories: nothing earlier found. The cases of a linear bound ($`g>0`$) and of sublinear feedback ($`g=0`$) are close to known results. |

## A different notion of threshold

**For $`\beta>1`$ the equation always has some solution that stays positive in the long run, whatever the gain.** This is Corollary 1(ii) of Olach (2004). So in the sense of classical oscillation theory there is no threshold in the gain. Our threshold belongs to the given history: the system rests at its starting point before time 0.

## Works

Read, at least in the part we use:

* Rudolf Olach, [*Oscillation and nonoscillation of first order nonlinear delay differential equations*](http://dml.cz/dmlcz/120603), Acta Mathematica Universitatis Ostraviensis 12 (2004), 41–47. It also constructs solutions that decay double-exponentially, with $`\ln\beta`$ as the borderline rate when the delay is 1.
* N. Prabaharan, R. Srinivasan, J. Graef and E. Thandapani, *Note on the oscillation of second-order hybrid type delay differential equations*, Electronic Journal of Qualitative Theory of Differential Equations 2025, No. 51, 1–10. It quotes Tang's criterion and the sublinear case.

Known to us only by title, abstract or quotation. We name them because they are close, and make no statement about their proofs:

* X. H. Tang, [*Oscillation for first order superlinear delay differential equations*](https://doi.org/10.1112/s0024610701002678), Journal of the London Mathematical Society 65(1) (2002), 115–122. As quoted in the paper above, its criterion has the same borderline rate.
* T. Sakamoto and S. Tanaka, [*Eventually positive solutions of first order nonlinear differential equations with a deviating argument*](https://doi.org/10.1007/s10474-010-9064-3), Acta Mathematica Hungarica 127 (2010), 17–33.
* Man Kam Kwong and William T. Patula, [*Comparison theorems for first order linear delay equations*](https://doi.org/10.1016/0022-0396%2887%2990165-3), Journal of Differential Equations 70(2) (1987), 275–292.
* I. Győri and G. Ladas, [*Oscillation Theory of Delay Differential Equations*](https://doi.org/10.1093/oso/9780198535829.001.0001) (1991).
* John Mallet-Paret and George R. Sell, [*Systems of Differential Delay Equations: Floquet Multipliers and Discrete Lyapunov Functions*](https://doi.org/10.1006/jdeq.1996.0036), Journal of Differential Equations 125(2) (1996), 385–440. Our Lemma 5 is in the spirit of its zero counting.
* Benjamin Kennedy and Eugen Stumpf, [*Multiple slowly oscillating periodic solutions for x'(t) = f(x(t−1)) with negative feedback*](https://doi.org/10.4064/ap3899-10-2016), Annales Polonici Mathematici 118 (2016), 113–140. Background on the same type of equation, another question.
* [*Oscillation for nonlinear delay difference equations*](https://doi.org/10.5556/j.tkjm.32.2001.342), Tamkang Journal of Mathematics 32(4) (2001), 275–280. A discrete analogue.

## Where we looked

* Works citing the paper: none in Crossref, OpenCitations, DataCite or Europe PMC. Later records of the six authors in DataCite: nothing on this problem, but two of the lists were cut off.
* About 20 topic searches in Crossref and DataCite, and the titles of works citing Tang (2002), Sakamoto and Tanaka (2010) and Kwong and Patula (1987).
* Several public lists of recently solved problems.
* GitHub searches were run by the supervising session on 23 December 2026 (paper number, name of the conjecture in the Lean files, issues); only DeepMind's files and lists of papers came up.

## Not opened and not searched

* **The full texts of Tang (2002) and of Sakamoto and Tanaka (2010).** These matter most, for the decay at the threshold.
* The journal version of the source paper. We do not know whether its wording differs from the open copy.
* The full texts of the other works in the second list above, and further monographs on oscillation theory.
* The Lean code in DeepMind's collection.
* OpenAlex and Semantic Scholar (over quota), MathOverflow, Zenodo's own search, the authors' homepages.
