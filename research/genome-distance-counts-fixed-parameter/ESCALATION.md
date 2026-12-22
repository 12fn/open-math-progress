# DONE

[TARGET.md](TARGET.md) asks for one algorithm with a computable parameter factor and an explicit absolute polynomial exponent for the entire signed distance table. [Proof §§1–6](proof.md) give two effective constructions with exponent 10. The [quantitative variant](parameter.md) gives \(2^{O(k^2\log(2k))}(n+1)^{10}\) bit time.

Construction of the recurrence and initial data, ties, exceptional indices and parameter choices, integer scaling, memory access, all chromosome rows and output are covered in the proofs. There is no unresolved step in the stated target. The proof is a paper result with [partial Lean verification](lean/README.md) and [finite comparisons](certificates/check.log). It was refereed afterwards by a separate AI system ([report](audit-opus/AUDIT.md)). Practical large-modulus evaluation and improving the exponent remain separate research questions.
