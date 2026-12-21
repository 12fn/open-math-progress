# Exact maxima for all 39 four-site Werner–Wolf orbits

> **Checking status (21 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex) in a deep run, then attacked by an independent, deliberately hostile AI referee from a different vendor (Anthropic Claude) with its own code, plus a web prior-work audit. Not yet re-checked on our second machine, and not checked by any human.

**What is new, and prior work (21 December 2026).** This extends our [four exact rows](../werner-wolf-four-party-bell-exact/README.md) to **all 39 four-site orbits** in [Werner and Wolf's Appendix 2](https://arxiv.org/abs/quant-ph/0102024). It gives certified exact algebraic maxima, shows there are exactly 14 distinct values, and explains the ties by a five-angle permutation symmetry. Werner and Wolf's numerical values are prior work. **All 39 agree with their printed table**: we transcribed it from the rendered PDF page (`printed_appendix2.txt`) and compared it independently. An independent [Opus referee](audit-opus/AUDIT.md) reached every claimed value by its own branch and bound over the 4-torus, agreed with an NPA level-1+AB SDP in 38 of 39 rows (row 367's relaxation is loose; branch and bound settles it), and verified the minimal polynomials and the tie families. Unpublished.

**There are 14 different maxima.** Each line below is one entire equality class. In particular, 7 and 22 tie, 280 and 319 tie, and 287 and 360 tie. In each case a permutation involving an auxiliary fifth angle explains the equality. There are also ties between different families of the five-angle action.

Write $T=M_N^2$. In each row $M_N$ is the unique positive solution of $g(M_N^2)=0$ within $5\cdot10^{-13}$ of the printed center. All decimals specify exact rational centers. The primitive polynomials $g$ are irreducible over $\mathbb Q$.

| Original orbit minima $N$ | Center of $M_N$ | $g(T)$ |
|---|---:|---|
| 0 | 1.000000000000 | $T-1$ |
| 15, 60, 105, 857, 1632 | 1.414213562373 | $T-2$ |
| 3, 6, 301 | 1.666666666667 | $9T-25$ |
| 25, 27, 30, 363, 367 | 1.732050807569 | $T-3$ |
| 281, 282, 303 | 1.818609779183 | $27T^2-128T+128$ |
| 1 | 1.842767429286 | $343T^2-1504T+1152$ |
| 7, 22 | 1.932428587168 | $10125T^3-74133T^2+167528T-119072$ |
| 24, 300, 317, 318, 383, 831, 854, 874, 1647 | 2.000000000000 | $T-4$ |
| 283, 286 | 2.078180854211 | $T^3+47T^2-192T-128$ |
| 280, 319 | 2.138892862171 | $125T^4-1847T^3+28586T^2-156144T+238144$ |
| 23, 278 | 2.236067977500 | $T-5$ |
| 287, 360 | 2.325660809285 | $5T^3-38T^2+60T-4$ |
| 279 | 2.555772416985 | $3T^2-128$ |
| 6014 | 2.828427124746 | $T-8$ |

In particular $M_{281}^2=(64+8\sqrt{10})/27$, $M_1^2=(752+88\sqrt{22})/343$ and $M_{279}^2=\sqrt{128/3}$. All entries agree with the precision given by [Werner and Wolf, Appendix 2 and note 28](https://arxiv.org/pdf/quant-ph/0102024#page=10). The four values in [the base result](base/README.md) are recovered by a different reduction. See the prior-work screen (unpublished note) for scope and limitations. No priority claim is intended.

## Verification

The [proof](proof.md) gives the global bounds and exact attaining strategies. From this directory run

~~~sh
./run.sh python -B check.py
~~~

The [checker](check.py) uses standard-library integer and rational arithmetic, [univariate operations](univar.py), [polynomial data](values.py), the [value table](table.json), [signed transformations](maps.txt) and [Gram matrices](grams.json). It does not import the numerical search, require a solver or run code in base/. This is a paper proof with certified finite computations. There is no new Lean formalization.

To inspect the phases for specific rows, pass their indices to [strategy.py](strategy.py). With no arguments it replays all 39 rows through the original Walsh sum. The output gives numerical approximations to the algebraic construction in proof.md.

~~~sh
./run.sh python -B strategy.py 27 300 301 857
./run.sh python -B strategy.py
./run.sh python -B crosscheck.py
./run.sh python -B mutate.py
~~~

The supplementary [cross-check](crosscheck.py) matched the printed table, the original and enlarged orbits, and all four base polynomials. It also checked the Gram bounds by 6,120 principal minors and 972 exact evaluations in the Walsh convention. The [negative controls](mutate.py) rejected 864 individual symmetric matrix changes and further corrupted data. See [NOTES.md](NOTES.md) for generation, failed approaches and verification boundaries.
