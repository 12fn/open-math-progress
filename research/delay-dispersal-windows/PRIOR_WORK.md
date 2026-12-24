# Prior work and credit

This is a short version of searches made by AI agents on 23 December 2026. No human expert has checked it. **We have not found an earlier answer to the question**, neither for equal nor for unequal mortality. The search has gaps; they are listed at the end.

## The source

Sebastian J. Schreiber, *Coexistence and extinction in flow-kick systems: An invasion growth rate approach*, [Journal of Mathematical Biology 91(5) (2025), article 50](https://doi.org/10.1007/s00285-025-02283-0); open copy [arXiv:2507.02157](https://arxiv.org/abs/2507.02157) (versions of July and September 2025). We read the model sections and Section 5.3 in full text, not the whole paper. From it come:

* the two-patch model, matrix (20), and the statement that its dominant eigenvalue decides whether a small population grows;
* the behaviour for very short and very long delays;
* the conjecture $`\tau_*=\tau^*`$, under the hypothesis mean c > mean m. Mortality may differ between the patches. The one figure on it has equal mortality.

The Discussion says: "How spatial heterogeneity determines the optimal reproductive delay is an interesting question that deserves further analysis."

**Which number we use.** We work with the dominant eigenvalue of matrix (20), which decides whether a rare consumer population grows. Formula (19) as printed is not the logarithm of that eigenvalue when the patches differ. The [README](README.md#the-eigenvalue-and-formula-19) shows both numbers.

The model is a two-patch version of the consumer-resource model of E. Pachepsky, R. M. Nisbet and W. W. Murdoch, *Between discrete and continuous: consumer–resource dynamics with synchronized reproduction*, [Ecology 89(1) (2008), 280–288](https://doi.org/10.1890/07-0641.1) (abstract only).

## Result by result

| Result here | What was known |
|---|---|
| Two patches: at most two windows (Theorem 1) | Some finite bound follows from classical zero counts for exponential polynomials. We have not found the sharp one. |
| Single switch under a condition on mortality (Theorem 2) | We have not found it, not even for equal mortality. An expert in convexity may find that part short. |
| Second window for every mortality ratio above 1 (Theorem 3) | Not found |
| Threshold for a common pool (Theorem 4) | The island model is standard. We have not found the threshold. Its form has a simple origin: $`(1-2p)^2/(p(1-p))`$ is the squared skewness of a variable that is 1 with probability $`p`$ and 0 otherwise, and 9/32 comes from the discriminant $`9b^2=32ac`$ of $`at^2+bt^3+ct^4`$. This case has more patches or other dispersal than the paper, so it is an extension. |
| Between $`n-1`$ and $`n(n+3)/4`$ windows (Theorem 5) | **The limit object is known:** the largest eigenvalue of $`xV-L`$ as a function of $`x`$, and its convexity. Division by $`x^2`$ is not new either. We have not found the count of windows. |
| General survival curves (Proposition 3) | An elementary construction. We give it as a remark. |

## Standard tools

* **Growth decreases with dispersal.** That dispersal lowers growth in a fixed heterogeneous landscape is the reduction principle, which goes back to Feldman, Liberman and Karlin. It does not address the dependence on delay. See S. Kirkland, C.-K. Li and S. J. Schreiber, *On the evolution of dispersal in patchy landscapes*, [SIAM Journal on Applied Mathematics 66(4) (2006), 1366–1382](https://doi.org/10.1137/050628933) (abstract only); L. Altenberg, *Resolvent positive linear operators exhibit the reduction phenomenon*, [PNAS 109(10) (2012), 3705–3710](https://doi.org/10.1073/pnas.1113833109) (abstract only); L. Altenberg, U. Liberman and M. W. Feldman, *Unified reduction principle for the evolution of mutation, migration, and recombination*, [PNAS 114(12) (2017), E2392–E2400](https://doi.org/10.1073/pnas.1619655114) (title only, as cited by Schreiber).
* **Convexity.** The spectral bound of a mixing operator plus a multiple of a potential is convex in that multiple. This is a result of Kato, as described by Altenberg (2012). We read that abstract, not Kato's paper.
* **Counting zeros of exponential polynomials** is classical. We give the short proof by Rolle's theorem in [proof.md](proof.md#4-many-patches-equal-mortality). Problems of this kind are in Part V of Pólya and Szegő, *Problems and Theorems in Analysis* (book not opened). See also G. J. O. Jameson, *Counting zeros of generalised polynomials: Descartes' rule of signs and Laguerre's extensions*, [The Mathematical Gazette 90 (2006), 223–234](https://doi.org/10.1017/s0025557200179628) (title only).
* **Division by $`x^2`$.** The logarithm of a moment generating function divided by $`x^2`$ also arises for optimal sub-Gaussian variance proxies: J. Arbel, O. Marchal and H. D. Nguyen, *On strict sub-Gaussianity, optimal proxy variance and symmetry for bounded random variables*, [ESAIM: Probability and Statistics 24 (2020), 39–55](https://doi.org/10.1051/ps/2019018) (abstract only). The link to our limit is our own remark.
* **Second-order perturbation** of a simple eigenvalue, and moment bounds by interpolation, are textbook tools.

## Neighbouring questions

* **Dispersal-induced growth in periodic environments** is a separate question. There the migration rate or the frequency varies, in continuous time. See G. Katriel, [*Dispersal-induced growth in a time-periodic environment*](https://doi.org/10.1007/s00285-022-01791-7), Journal of Mathematical Biology 85 (2022), article 24; M. Benaïm, C. Lobry, T. Sari and E. Strickler, [*Dispersal-induced growth or decay in a time-periodic environment. The case of reducible migration matrices*](https://doi.org/10.1007/s00285-025-02258-1), Journal of Mathematical Biology 91 (2025), article 26; and, closest to us, S. Liu and H. Wang, [*Dispersal-induced growth in time-periodic two-patch environments with asymmetric migration*](https://doi.org/10.1007/s00285-025-02325-7), Journal of Mathematical Biology 92 (2025), article 20. (Abstracts only.)
* **Delay in one population, without patches.** C. J. Greyson-Gaito, S. H. Streipert and G. S. K. Wolkowicz, [*Adding a fecundity-survival trade-off to a discrete population model with maturation delay*](https://doi.org/10.1016/j.mbs.2026.109767), Mathematical Biosciences 400 (2026), article 109767. For that model, Zixuan He's preprint [*Unimodal positive equilibrium under density-dependent maturation delay*](https://doi.org/10.5281/zenodo.25025491) (December 2026) gives a dependence on the delay with one peak. It is near in theme; the statements do not overlap. (Read only as abstract or record.)

## Where we looked

* Works citing the paper: OpenAlex lists six (24 December 2026), none on this question by title or abstract. Of four of them we read only the start of the abstract, and of one only the title.
* About 45 topic searches in Crossref and Europe PMC, about 30 in the titles and abstracts of DataCite, one request to Semantic Scholar, and OpenCitations.
* Several public lists of recently solved problems.
* **GitHub:** one code search on 24 December 2026, by the arXiv number of the source (2507.02157): 16 files, the first eight looked at by name. They are paper listings and unrelated data. No search by topic.

## Not opened and not searched

* **Not searched:** MathOverflow, two public trackers of solved problems (isitsolved.com and the ORdos list), the search pages of Zenodo, and the publishers' own sites.
* **Refused access and left alone:** the author's home page and a few smaller sites.
* **Not checked:** works that cite the neighbouring papers above.
* **Not opened:** the full text of every work marked "abstract only" or "title only".
