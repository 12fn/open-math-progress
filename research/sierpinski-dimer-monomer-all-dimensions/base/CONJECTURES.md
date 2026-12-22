# Remaining conjecture

There is no open case in the requested range. I have one further conjecture about the finite start of the recursion.

For every integer $N\ge3$, let $b_k$ denote $v_1(k)$ in dimension $N-1$ as defined in [proof.md](proof.md). Equivalently, on the $N$-clique gluing with one junction per unordered pair, $b_k$ counts matchings with a fixed set of $k$ covered outer corners and every other outer corner uncovered. I conjecture
```math
b_{k+1}^2>b_k b_{k+2}\qquad (0\le k\le N-2).
```
The remaining range is $N\ge13$. Positivity itself is easy for all $N$. Place the indices in a cycle of length $N$. In each marked clique match the outer corner to the junction with its successor. All these junctions are distinct, so this gives an admissible matching. The conjectured minors and the paper proof would give strict (6.1) in every dimension. The explicit uniform coefficient in the gap estimate would require a separate initial spread bound.

## Evidence

Every minor above was checked strictly for every $3\le N\le12$. The exact input for each test is the full integer row in [certificate.json](certificate.json), with key $N-1$. Run `./scope python3 check.py` for a fresh enumeration, or `./verify` for the tournament comparison and Lean checks as well. The sign never changed across this entire set of patterns, including the two endpoint comparisons. The following two-variable calculation also exposes a negative determinant before the final summation. These are reasons to investigate this extension, with no assertion that the signs are forced by the finite evidence.

## Approaches tried and limits

1. **Induction from the elementary clique.** The clique row has $P(0)=P(2)=1$ and $P(1)=0$. Already the first required inequality fails. It has no positive log-concave extension agreeing on those three indices. The marked-ball proof works after one gluing.
2. **Pairing two allocations and applying an orientation comparison.** The proposed centred-interval expansion requires the local two-copy weights $P(s)P(c-s)$ to be largest at the centre. For $c=2$ the weights are $1,0,1$. This failure occurs before the orientation inequality could be used.
3. **Eliminating cliques or aggregating tournaments.** Both recurrences compute exact rows. Sorting reduces a fixed computation but still leaves a dimension-dependent family of states. Taking the determinant after summing different continuation polynomials introduces mixed terms with no sign from their individual minors.
4. **Separating two outer vertices in the moment formula.** Leave variables $X,Y$ for the two distinguished bins and $Z_i$ for the others. Put $p(X)=\prod_i(1+X+Z_i)$ and $(A,B,C)=(\ell p,\ell(Xp),\ell(X^2p))$, using the pairing functional in proof.md on $X$ alone. For fixed other variables, contracting $(1+X+Y)p(X)p(Y)$ against the two choices of exterior exponent, 0 or 1, at each distinguished bin produces the matrix
```math
\begin{pmatrix}A&B\\B&C\end{pmatrix}
\begin{pmatrix}1&1\\1&0\end{pmatrix}
\begin{pmatrix}A&B\\B&C\end{pmatrix}.
```
Its determinant is $-(AC-B^2)^2$. But one must multiply the matrix by the remaining junction and exterior factors and apply the functional on the $Z_i$ **entrywise** before taking its determinant. This is not a determinant-preserving operation. Even a sum of two symmetric matrices of negative determinant can have positive determinant, as happens for diagonal matrices with diagonals $(2,-1)$ and $(-1,2)$. I lack a bound on the mixed terms for the specific remaining factors here.

