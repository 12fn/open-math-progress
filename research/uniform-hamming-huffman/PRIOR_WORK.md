# Prior work and credit

Checked 22 December 2026. We found no earlier example in which every optimal code for equally likely symbols needs three lengths, and no proof that two always suffice. Not finding one is not proof that none exists, and we make no priority claim.

## The source

**Min C. Lin, Fabiano S. Oliveira, Paulo E. D. Pinto, Moysés S. Sampaio Jr. and Jayme L. Szwarcfiter**, *Restricted Hamming–Huffman trees*, *RAIRO Operations Research* 56(3) (2022), 1823–1839, [doi:10.1051/ro/2022066](https://doi.org/10.1051/ro/2022066), [PDF](https://www.numdam.org/item/10.1051/ro/2022066.pdf). These belong to the authors:

* the model, the question ([§5, p. 1830](https://www.numdam.org/item/10.1051/ro/2022066.pdf#page=8)) and the conjecture that three levels suffice ([§7, p. 1838](https://www.numdam.org/item/10.1051/ro/2022066.pdf#page=16)),
* Theorem 4.1, an exact algorithm for the best tree with two levels. It already gives 525 at 71 symbols, and §6.1 reports a comparison with a lower bound for sizes up to 4096. Where that bound is smaller, as at 71 symbols, the paper does not decide whether three levels can be better,
* Theorem 5.2: the levels of an optimal tree differ by at most four, and some optimal tree has a difference of at most three,
* the search in [§6.3, p. 1836](https://www.numdam.org/item/10.1051/ro/2022066.pdf#page=14). Up to 38 symbols some optimal tree has at most two levels, and "for ℓ = 38, there is also an optimal tree with three levels". That would be a tie. Counting levels of symbols only, we find none at 38 (250 with two lengths, 251 with three), but one at 37 (242). A tie does not contradict the two-level conjecture, which only asks that *some* optimum has two levels.

The paper takes the size of the smallest neighbourhoods from Katona and from Körner and Wei. Our main proof uses a simpler bound instead. [refinements.md](refinements.md) uses the theorem of L. H. Harper, *Optimal numberings and isoperimetric problems on graphs*, *Journal of Combinatorial Theory* 1(3) (1966), 385–393, [doi:10.1016/S0021-9800(66)80059-5](https://doi.org/10.1016/S0021-9800%2866%2980059-5).

## Earlier statements of the conjecture

* **Moysés da Silva Sampaio Júnior**, *Conjuntos independentes de vizinhança mínima no b-cubo*, master's dissertation, UERJ, 2015, [printed p. 28](https://www.bdtd.uerj.br:8443/bitstream/1/7710/1/MoysesFinal_CComp_completa.pdf#page=30) ([catalogue](https://www.bdtd.uerj.br:8443/handle/1/7710)): "Conjectura-se que as árvores ótimas com a restrição de dois níveis sejam ótimas em geral". In English: it is conjectured that the optimal trees with two levels are optimal in general. The page reports experiments for 1 to 64 symbols in which the optimal tree always had one or two levels. We cannot tell whether the search covered all trees. The section first restricts itself to two consecutive levels and an even number of ones. **If it did, it already covered the sizes up to 64 of our Theorem B.**
* **The same five authors**, *Two Level Hamming-Huffman Trees*, [poster 28 at LAWCG 2020](https://www.lawcg.mat.br/lawcg20/posters/LAWCG2020_poster_28.pdf): the conjecture that this page disproves.

## Related

* Paulo E. D. Pinto's doctoral thesis, COPPE/UFRJ, 2006, [chapter 8](https://pesc.coppe.ufrj.br/uploadfile/publicacao/2033.pdf), poses the general optimization problem.
* Moysés S. Sampaio Jr.'s doctoral thesis, COPPE/UFRJ, [§4.4.3](https://pesc.coppe.ufrj.br/uploadfile/publicacao/3076.pdf#page=63), repeats the search up to 38, the tie, and the conjecture on three levels.
* Paulo E. D. Pinto, *Codes for Compression and Error Detection*, *Cadernos do IME – Série Informática* 47 (2022), 61–64, [doi:10.12957/cadinf.2022.70590](https://doi.org/10.12957/cadinf.2022.70590), surveys the area and gives no such example.
* The authors' [programs](https://github.com/moysessj/restricted-hamming-huffman-trees) contain none either.

## What is new here, as far as we found

| Part | Known before | Added here |
|---|---|---|
| Best total with two lengths | An exact algorithm, which gives 525 at 71 symbols | The closed form $`hN+4h`$ for $`N=2^{h-1}+h`$, with proof |
| Three lengths | A tie, reported at 38 symbols | Codes that are strictly better, from 71 symbols on |
| Exact optimum ([refinements](refinements.md)) | Up to 38 symbols, by search | For $`2^{h-1}+q`$ symbols with $`1\le q\le h`$ and $`h\ge7`$ |
| Two lengths suffice ([refinements](refinements.md)) | Up to 38, and the experiments of 2015 up to 64 | Up to 70, with proof |

## Limits of the search

An AI agent looked at the papers that cite the 2022 paper, the authors' theses, talks and programs, and public indexes. Some indexes limited the number of queries. No separate search was made for the refinements.
