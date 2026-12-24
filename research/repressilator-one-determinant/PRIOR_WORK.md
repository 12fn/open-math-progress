# Prior work and credit

This is a short version of searches made by AI agents in December 2026. No human expert has checked it. **We found no earlier refutation of Conjecture 1.** We do not claim to be first.

## The source

Jonathan Tyler, Anne Shiu and Jay Walton, *Revisiting a synthetic intracellular regulatory network that exhibits oscillations*, [Journal of Mathematical Biology 78(7) (2019), 2341–2368](https://doi.org/10.1007/s00285-019-01346-3); open copy [arXiv:1808.00595v2](https://arxiv.org/abs/1808.00595v2). We read the open copy. From this paper come:

* the model (system (2)), the unique steady state for odd $`n`$, and Conjecture 1;
* Theorem 8: the first $`n+1`$ Hurwitz determinants are always positive, and the steady state is stable if and only if the determinants from $`D_{n+2}`$ to $`D_{2n-1}`$ are positive;
* Corollary 9: for $`n=3`$ the sign of $`D_5`$ decides;
* the caution that "there could be a point in parameter space where E<sub>C</sub> is unstable but nevertheless D<sub>2n−1</sub> > 0."

The authors gave three reasons for the conjecture: the case $`n=3`$; that Müller et al. need only one inequality; and that at each possible bifurcation the first determinants to vanish are $`D_{2n-1}`$ and $`D_{2n}`$. All three hold for the *first* loss of stability. But the single inequality of Müller et al. is $`K<R_1`$, not the sign of $`D_{2n-1}`$ (see the end of section 7 in [proof.md](proof.md)), and at later bifurcations the ring is already unstable.

## Result by result

| Result here | What was known |
|---|---|
| The conjecture fails for every odd $`n\ge5`$ | The authors named the possibility. We found nobody who states that it happens. |
| Formula for $`D_{2n-1}`$ | A short consequence of Orlando's formula (1911). It may be in print; we did not search thoroughly. |
| Number of unstable pairs, all crossings go to the right | **Known:** Page and Perez-Carrasco (2018), for arbitrary rates. We prove it again to keep the note complete. |
| Exact set where the test errs | Nothing earlier found. It is a direct consequence of the two lines above. |
| Correct test $`K<R_1`$ | **Known:** Page and Perez-Carrasco (2018). For equal genes: Müller et al. (2006), as quoted by the source. For equal rates: the secant condition (Tyson and Othmer 1978; Thron 1991). |
| The odd set of determinants decides | **Known**, from Theorem 8 of the source and the Liénard–Chipart criterion. |
| No single determinant decides; which members can be dropped; the even set | **No search was made for these statements.** The tools are standard: Liénard and Chipart, the total nonnegativity of the Hurwitz matrix (Asner 1970), and the Hopf criterion that the source quotes from Yang (2002). |

## Works

Read, at least in the part we use:

* Karen M. Page and Ruben Perez-Carrasco, [*Degradation rate uniformity determines success of oscillations in repressive feedback regulatory networks*](https://doi.org/10.1098/rsif.2018.0157), Journal of the Royal Society Interface 15(142) (2018), 20180157. We read the article at Europe PMC, where the formulas are missing, and not the electronic supplement.

Known to us by title, abstract or quotation, or checked only in part by an AI literature audit. We make no statement about their proofs:

* Stefan Müller, Josef Hofbauer, Lukas Endler, Christoph Flamm, Stefanie Widder and Peter Schuster, [*A generalized model of the repressilator*](https://doi.org/10.1007/s00285-006-0035-9), Journal of Mathematical Biology 53(6) (2006), 905–937.
* Natalja Strelkowa and Mauricio Barahona, [*Transient dynamics around unstable periodic orbits in the generalized repressilator model*](https://doi.org/10.1063/1.3574387), Chaos 21(2) (2011), 023104; [arXiv:1012.3938](https://arxiv.org/abs/1012.3938). The cascade of Hopf bifurcations in rings of identical genes.
* J. J. Tyson and H. G. Othmer, [*The dynamics of feedback control circuits in biochemical pathways*](https://doi.org/10.1016/b978-0-12-543105-7.50008-7), Progress in Theoretical Biology (1978), 1–62.
* C. D. Thron, *The secant condition for instability in biochemical feedback control*, parts [I](https://doi.org/10.1007/bf02460724) and [II](https://doi.org/10.1007/bf02460725), Bulletin of Mathematical Biology 53(3) (1991), 383–401 and 403–424.
* L. Orlando, [*Sul problema di Hurwitz relativo alle parti reali delle radici di un' equazione algebrica*](https://doi.org/10.1007/BF01456650), Mathematische Annalen 71 (1911), 233–245.
* Ali Kinkhabwala, [*Implications of network topology on stability*](https://doi.org/10.1371/journal.pone.0122150), PLoS ONE 10(3) (2015), e0122150. It warns that a vanishing determinant of this kind does not count unstable roots.
* Xiaojing Yang, [*Generalized form of Hurwitz-Routh criterion and Hopf bifurcation of higher order*](https://doi.org/10.1016/s0893-9659%2802%2980014-3), Applied Mathematics Letters 15 (2002), 615–621. Quoted by the source.
* Bernard A. Asner, Jr., [*On the total nonnegativity of the Hurwitz matrix*](https://doi.org/10.1137/0118035), SIAM Journal on Applied Mathematics 18(2) (1970), 407–414.

## Where we looked

* Crossref and Europe PMC, by an AI audit and again by the first referee. Europe PMC lists three papers that cite the source. By title none concerns the conjecture.
* The arXiv copy of the source, for the quotations.
* GitHub code and issue search on 23 December 2026, by the paper's arXiv number and by phrases such as "repressilator" with "secant condition". By title no hit concerns the conjecture. Three pull requests in general formal-biology collections came up for "repressilator conjecture"; we had not opened them when this was written.

## Not opened and not searched

* **Orhan Ozgur Aybar, Ilknur Kusbeyzi Aybar, Brigita Ferčec and Matej Mencinger, [*Breakdown of Diagonal-Product Reduction in Hopf Bifurcations of Cyclic Phosphorylation Networks*](https://doi.org/10.1142/s0218127427500805)**, International Journal of Bifurcation and Chaos. By its title it may be near. This is the first one to look at.
* The journal version of the source. We do not know whether its wording differs from the open copy.
* The supplement of Page and Perez-Carrasco, where the count of crossings is proved.
* The full texts of Müller et al. (2006) and of Asner (1970), and textbooks on Orlando's formula.
* Yutaka Hori, Tae-Hyoung Kim and Shinji Hara, [*Existence criteria of periodic oscillations in cyclic gene regulatory networks*](https://doi.org/10.1016/j.automatica.2011.02.042), Automatica 47(6) (2011), 1203–1209; and the wider literature on ring oscillators and delays, beyond titles.
* Any search for the statements in [extension.md](extension.md).
* Works citing the source: OpenAlex lists twelve (24 December 2026) and showed us eleven. By title none treats this question. One is close in subject: Neko2333OWO, [*A computer-assisted proof of a unique attracting periodic orbit of the six-dimensional repressilator at two specified parameter points*](https://doi.org/10.5281/zenodo.24902106) (December 2026), read as an abstract. It proves how all solutions behave at two parameter points; we ask when the steady state loses stability.
