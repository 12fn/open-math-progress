# Prior work

Checked 22 December 2026. An AI system made this search, and no human expert has checked it.

## What was already known

* **The classical value.** J. Gilbert and F. Mosteller (1966) solved best choice with a known law. S. Samuels gave the constant $v=0.58016\ldots$, and A. Gnedin and D. Miretskiy ([arXiv:math/0510568](https://arxiv.org/abs/math/0510568)) derive it from a planar Poisson process.
* **Uniform spacings (shape one).** Yi-Shen Lin, [Optimal rules for the sequential selection of uniform spacings](https://doi.org/10.1080/17442508.2020.1755286), Stochastics 93 (2021), 479–512, gives the optimal rule at every finite $n$, a lower bound, and the conjecture that the limit is $v$. Our [earlier page](../largest-spacing-best-choice/README.md) proves that limit.
* **The lower bound for every shape.** A gamma sample's total is independent of its fractions (see J. Bertoin, *Exchangeable coalescents*, Lemma 1.5). A player can therefore draw a private total, rebuild an independent gamma sample and use the classical rule. This gives $p(n,a)\ge v_n$ at once.
* **Offline maxima and jump laws.** A. Bose, A. Dasgupta and K. Maulik ([arXiv:0803.3518](https://arxiv.org/abs/0803.3518)) study the largest Dirichlet coordinate. K. Handa ([arXiv:0705.3496](https://arxiv.org/abs/0705.3496)) and Bertoin describe the ranked masses for gamma and stable processes. These laws give simple attainable bounds but not the optimum.
* **Learning the scale.** J. Petruccelli's 1978 dissertation, Theorem 2.2, estimates the scale from an initial block and then uses the full-information cutoffs. That proves the lower bound $v$ for many laws, including each fixed gamma shape. A journal version appeared in Sankhyā A 46 (1984), 370–382. We did not see its details.
* **The tail test.** The condition $x^2\Pr(X>x)=o(\mathbb E[X^2;X\le x])$ is the classical criterion for sums of independent terms to have a Gaussian limit.
* **Uniform laws of unknown scale.** T. Stewart (1978) and S. Samuels (1981) found best rules that use only ranks when no total is announced. A. Gnedin (Ann. Probab. 22 (1994), 1588–1595) constructs exchangeable sequences where a rank rule is optimal.
* **Algebraically independent perfect sets** exist by a theorem of J. Mycielski (Fund. Math. 55 (1964), 139–147). Our atomless law with certain success follows from that theorem.

## What we believe is new

The single curve for all Dirichlet arrays, with its strict decrease and the error bound. The exact condition for the limit $v$ for general continuous and lattice laws. The nonconvergent atomless laws. The strict gain for tail exponents below two and the limits of that curve. The limit $1/e$ for the uniform law when the exact fractions are shown.

## Where we looked

arXiv, Crossref, zbMATH, Semantic Scholar, DataCite, Zenodo, MathOverflow, GitHub, Hugging Face, Is It Solved and the Left to Solve boards. OpenAlex would not return its citing lists that day, so some citing papers were not checked.
