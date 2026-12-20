# Prior-work check

Checked 19 December 2026 Mountain time, 20 December UTC. I found published constructions at the six surviving non-Golay lengths. I found **no prior determination of the eight requested absences**, no matching spectrum through 166, and no prior proof of this odd-half-length exclusion in the materials checked. This is a search result with limits, not a priority guarantee.

## Source and revisions

The [arXiv history](https://arxiv.org/abs/2109.04934) shows v1 and v2, last revised 28 December 2021. The abstract page uses the title *Constructions of Binary Cross Z-Complementary Pairs With Large CZC Ratio*. The [actual v2 PDF](https://arxiv.org/pdf/2109.04934v2#page=11) is headed *New Binary Cross Z-Complementary Pairs With Large CZC Ratio*. I used the latter. Table 1 gives seeds at 6, 12, 24, 28. Table 2 has doubled outputs, with central magnitude four. The length-60 example has width 24.

The journal publication is [IEEE Transactions on Information Theory 69 (2023), DOI 10.1109/TIT.2022.3214532](https://doi.org/10.1109/TIT.2022.3214532). Its [indexed abstract](https://api.openalex.org/works/W4312543088) includes 48 and 56 in the seed parameters, and reports outputs $(96,47),(112,55)$. These facts already answer the literal request for further examples beyond v2's Table 1. I have not obtained a new positive length. The existence of general outputs at 96 and 112 is compatible with the absence of seeds there. I could check the journal abstract and records, not the entire IEEE text.

## Forward citations

[OpenCitations](https://api.opencitations.net/index/v2/citations/doi:10.1109/TIT.2022.3214532) returned ten citing DOIs. [Crossref](https://api.crossref.org/works/10.1109/TIT.2022.3214532) and OpenAlex also reported ten. I resolved the individual DOIs in OpenAlex and checked their reference lists for W4312543088. The corresponding [arXiv work record](https://api.openalex.org/works/W3199868207) had two citations. I verified W3199868207 in both candidates' reference lists. Direct OpenAlex forward queries were rate-limited. A [Semantic Scholar query](https://api.semanticscholar.org/graph/v1/paper/arXiv:2109.04934?fields=title,citations.title) yielded the root-of-unity paper. The checks below use titles and abstracts except where I indicate a text or table.

| Work | Relevance |
|---|---|
| [Liu et al., IEICE 2025, Table 1 and extension formulas](https://www.jstage.jst.go.jp/article/transfun/E108.A/4/E108.A_2024EAL2076/_pdf) | Seeds at $(18,7),(22,9),(34,14),(38,14)$ have lower widths. The extensions do not supply requested seeds. |
| [IEICE 2024](https://doi.org/10.1587/transfun.2023EAP1075) | Constructions at composite lengths from Golay pairs. No matching exclusion in the record. |
| [Chen, 2024, Theorem 1](https://pdf.hanspub.org/aam2024134_292623813.pdf) | Length $4N+6$ with width $N+1$. |
| [Huang et al., Theorem 2](https://repository.essex.ac.uk/37488/1/On_the_Mates_of_Cross_Z-Complementary_Pairs_for_Training_Sequence_Design_in_Generalized_Spatial_Modulation.pdf) and [ICASSP 2025](https://doi.org/10.1109/ICASSP49660.2025.10889689) | Mate constructions. The former doubles both length and width. The latter reports ratio $6/7$. |
| [Flexible lengths](https://doi.org/10.1109/TCOMM.2024.3432451), [enhanced sets](https://doi.org/10.1109/OJCOMS.2024.3420440), [maximum-zone sets](https://doi.org/10.1109/ISIT57864.2024.10619499) | Results on sets. No exclusion of binary seed pairs identified. |
| [Sparse arrays](https://doi.org/10.1109/TCOMM.2025.3569679) and [sparse sequences](https://doi.org/10.1109/TCOMM.2025.3649883) | Training design with sparsity. |
| [Quadriphase pairs](https://doi.org/10.1109/LSP.2022.3144042) and [root-of-unity construction](https://arxiv.org/abs/2308.06687) | The two references to the preprint concern wider alphabets. |

The [2026 training-design paper](https://doi.org/10.3934/amc.2026061) also discusses earlier optimal parameters and constructs sets. The [original CZCP study](https://repository.essex.ac.uk/27188/1/TrainingSeq4SM_TSP_2col.pdf#page=6) discusses a search through length 26. A [search for odd-length ZCPs](https://arxiv.org/abs/2402.06081) concerns a different condition. In our odd case the *half*-length is odd.

## Index and repository searches

I searched the titles, arXiv ID and combinations of CZCP, optimal, seed, binary, computer search, exhaustive, nonexistence, the eight lengths, 48, 56, 96, 112, almost or near complementary pairs, unequal lengths, and Chinese terms including 交叉 Z 互补对 and 最优. I also checked the following public resources.

* [OEIS](https://oeis.org/search?q=6%2C12%2C24%2C28%2C48%2C56) returned no sequence for the six lengths, the nine-length list including Golay numbers, or the phrase cross Z-complementary. The MathOverflow [CZCP](https://api.stackexchange.com/2.3/search/advanced?site=mathoverflow&q=CZCP) and [cross Z-complementary](https://api.stackexchange.com/2.3/search/advanced?site=mathoverflow&q=cross%20Z-complementary) queries were empty.
* [Is It Solved](https://isitsolved.com/search?q=CZCP) gave no CZCP result. The longer phrase returned unrelated matches and the arXiv-ID lookup led to a missing journal page. [Left to Solve](https://lefttosolve.com/api/problems?q=CZCP) gave zero for CZCP. I screened the phrase, ID and Golay results and the [solved feed](https://lefttosolve.com/solved). Its ID search picked up unrelated numerical matches.
* I checked the [armchair-mathematics public repository page](https://github.com/incrediblecrab/armchair-mathematics) and indexed site searches for the ID and terms, plus the public [TrureTuring list](https://www.trureturing.org/conjectures), [Papex claims](https://papex.org/ai-claims) and [AI Proofs coverage](https://aiproofs.org/coverage/). I also ran indexed queries covering TheoremDB, MathDB and Hexagon. No match surfaced.

The searches cover public, accessible material. A citation count is a snapshot. Search engines may miss unindexed files, and I did not inspect every repository branch, every alternate notation or the full text of every citing paper.
