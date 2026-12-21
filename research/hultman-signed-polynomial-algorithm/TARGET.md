## 6. Polynomial-time signed Hultman distributions

**Target.** Given $n$ genes, produce all exact counts of signed circular one-chromosome genomes at each 3-break and 4-break distance from the fixed identity circle, in polynomially many bit operations in $n$. Use at most $k$ rematched adjacencies and allow arbitrary intermediate chromosome counts. A useful stronger output is the joint enumerator of odd parts and both nonzero residues modulo three.

**Why it extends.** The [base contraction and distance projection](../../sweeps/hultman-tables/proof.md) provide a test oracle and isolate the needed marks. The small-part trick still visits partitions. Instead combine [Kanunnikov–Vassilieva](https://arxiv.org/abs/1409.4356) with [Vassilieva, equations 22–23](https://arxiv.org/pdf/1111.6215#page=6), where a full cycle kills every zonal shape containing $(2,2,2)$. This sparsity is published. I found no polynomial bit bound for the marked signed rows in the [APA citation trail](https://api.openalex.org/works?filter=cites:W2286399190). [Alekseyev et al.](https://arxiv.org/abs/2608.30764) treat special families. A direct algorithm would remove the partition bottleneck and give an independent check where the audit's signed replay stopped at 11.

1. Extract the second full-cycle coefficient from the zonal identity. Reconcile the factor converting fixed cycle type to fixed genome using the base double count. Test the row sum $2^{n-1}(n-1)!$.
2. Compute the marked specialization $p_j\mapsto u^{[j\text{ odd}]}v^{[j\equiv1\ (3)]}w^{[j\equiv2\ (3)]}$ directly. Generate one-row functions, get two rows by triangular horizontal [Pieri inversion](https://math.berkeley.edu/~corteel/MATH249/macdonald.pdf#page=342), then multiply the two-row shape by $e_c$. In the vertical strip expansion the unique term with $c$ new rows is $(a,b,1^c)$ for $b\ge1$. Solve by increasing tail length.
3. Bound coefficient lengths by clearing Pieri denominators and bounding minors of the polynomial-size triangular systems. Convert odd count $o$ and residue counts $r_1,r_2$ to $(n-o)/2$ and $\lceil(n-r_1-\lfloor r_2/2\rfloor)/3\rceil$. Test small rows against literal genomes, then compare to the existing certificates.

**Counts as success only if** both signed distributions are correct for all $n$ with a proved polynomial bit bound. An arithmetic-operation count hiding partition enumeration or exponential coefficient sizes fails.

<a id="target-7"></a>

