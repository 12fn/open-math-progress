# Supplementary finite certificates

These examples check the two probes described in the scout material. Neither supports an inference to unbounded time. The general proof has no enumerative step.

## Cyclic group of order four

The local rule adds the values at offsets $(0,0),(1,0),(0,-1)$ modulo four on the square lattice. The initial state has one unit at the origin. In [z4.json](z4.json), entry $t$ lists the rows of a $(2t+1)$ by $(2t+1)$ square. Character $n$ of row $m$ is the residue at $(m-t,n-t)$, with all indexing from zero. Omitted sites are zero. The certificate covers times 0 through 40 inclusive.

[The generator](../make_certificates.py) uses the multinomial coefficient with counts $t-m,n-t,t-(t-m)-(n-t)$ when all are nonnegative and zero otherwise. [The verifier](../check_certificates.py) starts with the seed and distributes each current value to the three affected sites in physical coordinates, adding modulo four. It compares sparse dictionaries after scanning every character. No nonzero value can occur outside the generated sites, since a site with only zero inputs outputs zero.

## Two permutation factors

On $S_3\times S_3$ in multiplicative notation let $\tau=(0\ 1)$, let $U,V$ denote factors 0 and 1, and use

```math
U_{t+1}(i,j)=\tau V_t(i+1,j)\tau^{-1},\qquad
V_{t+1}(i,j)=U_t(i,j-1).
```

Each [s3x2.json](s3x2.json) row is a list of nonidentity entries $[u,i,j,g]$ in physical coordinates, with permutations written as strings of the images of $0,1,2$ in that order. The initial nonidentity entries are $U(0,0)$ with string `210` and $V(1,-1)$ with string `120`. The certificate covers times 0 through 100 inclusive.

The generator uses the parity of the factor path and the number of visits to each factor, with a table for the two possible conjugates. The verifier explicitly composes permutations. At each step it tests the union of every reported nonidentity output and every possible successor of a previously nonidentity input. On the complement the rule and the certificate both give identity. Duplicates and explicit identity records are rejected.

## Reproduction

Run these from the result directory with Python 3 and its standard library.

```sh
python3 check_certificates.py
python3 mutation_test.py
```

The mutation test invokes the verifier in a separate process and requires rejection at the expected row or length check. It changes a coefficient, changes a conjugate, omits a particle, adds an extra particle and truncates the cyclic diagram. It works on private copies in this directory tree. To regenerate the supplied files from scratch, run `python3 make_certificates.py`, which overwrites only the two JSON files, then repeat the checks.
