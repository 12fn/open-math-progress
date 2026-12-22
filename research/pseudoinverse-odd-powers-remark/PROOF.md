# Zeros in odd powers of a Moore–Penrose inverse

Hand proof, using published identities of Pressman and Penrose. Nothing is checked in Lean.

## Setting

Irwin S. Pressman, [*Generalized Commutators and the Moore–Penrose Inverse*](https://doi.org/10.13001/ela.2021.4991), Electronic Journal of Linear Algebra 37 (2021), 598–612. For n × n matrices put
```math
[A_1|\cdots|A_s]=\sum_{\pi\in S_s}\operatorname{sgn}(\pi)\,A_{\pi(1)}\cdots A_{\pi(s)},\qquad M\operatorname{vec}X=\operatorname{vec}[A_1|\cdots|A_k|X],
```
where vec stacks the columns of a matrix, so $E_{ij}$ has index $i+n(j-1)$. Let $P=P^\diamond$ be the permutation matrix with $P\operatorname{vec}X=\operatorname{vec}(X^T)$. Then $P=P^T=P^{-1}$. The symbol $\circ$ is the entrywise product, and $M^+$ is the Moore–Penrose inverse.

The conjecture is on p. 607, unnumbered, directly after Theorem 4.4:

> Denote the Moore–Penrose inverse of $M$ by $M^+$. Based on experimental evidence, we conjecture that
> ```math
> (M^+)^{2q+1}\circ P^\diamond=O\quad\text{for }q=1,\ldots.
> ```

Theorem 4.4 assumes that $k$ is odd and proves the same pattern for the powers $M^{2q+1}$, $q\ge0$. The conjecture does not repeat the assumption, but it is plainly meant.

**Remark.** For odd $k$ and every $q\ge0$, $(M^+)^{2q+1}\circ P^\diamond=O$.

## Proof

1. *Pressman, Lemma 2.8 and Theorem 2.9(i).* For odd $k$, $PMP=-M^T$, so $MP$ is skew-symmetric. (Theorem 2.9 is stated for $k>2$ and independent matrices, but part (i) uses only Lemma 2.8.)
2. *Penrose (1955), Lemma 1.* $(A^T)^+=(A^+)^T$ for real $A$, $(-A)^+=-A^+$, and $(AU)^+=U^{T}A^+$ for orthogonal $U$. By the first two rules, the Moore–Penrose inverse of a real skew-symmetric matrix is skew-symmetric.
3. Hence $(MP)^+=PM^+$ is skew-symmetric, that is, $PM^+P=-(M^+)^T$.
4. Let $Y=(M^+)^{2q+1}$. As $P^2=I$, step 3 gives $PYP=(PM^+P)^{2q+1}=-Y^T$. So $PY$ is skew-symmetric and has zero diagonal.
5. If row $i$ of $P$ has its single 1 in column $j$, then $(PY)_{ii}=Y_{ji}$. Since $P$ is symmetric, these entries $Y_{ji}$ are exactly the ones selected by $P$. ∎

Nothing is assumed about $n$, the rank of $M$, or the independence of the inputs. Over the complex numbers the same proof works, because $(A^T)^+=(A^+)^T$ holds there too: transposing Penrose's four equations exchanges the two Hermitian products and keeps them Hermitian. More generally, the argument applies whenever $SAS^{-1}=-A^T$ for a symmetric signed permutation $S$, and to every odd polynomial in $A^+$.

**References.** R. Penrose, *A generalized inverse for matrices*, Proc. Cambridge Philos. Soc. 51 (1955), 406–413, Lemma 1, parts 1.2 (adjoint), 1.4 (scalar) and 1.6 (unitary factors), p. 408. Pressman credits Lemma 2.8 to J. D. Dixon and I. S. Pressman, *Generalized commutators and a problem related to the Amitsur–Levitzki Theorem* (2018), equation (4), which we have not read.

## Even k is outside the statement

This is not an error in the paper. For even $k$ the pattern already fails for $M$ itself, so Theorem 4.4 needs its assumption, and the conjecture inherits it.

*Example.* Let $n=k=2$, $A_1=E_{12}$, $A_2=E_{21}$. Expanding the six terms gives
```math
[A_1|A_2|X]=\operatorname{diag}(2x_{11}-x_{22},\;x_{11}-2x_{22}).
```
So $M$ has the entry 2 at position (1,1), which $P$ selects. On the diagonal matrices, $M$ acts as $`B=\left(\begin{smallmatrix}2&-1\\1&-2\end{smallmatrix}\right)`$ with $B^2=3I$, and it is zero on the complement. Hence $M^+$ acts as $B/3$, and the (1,1) entry of $(M^+)^{2q+1}$ is $2/3^{q+1}$.

*A second example*, where the failure is off the diagonal. For $A_1=E_{22}$, $A_2=E_{11}+E_{12}$,
```math
M=\begin{pmatrix}0&-1&0&0\\0&-1&0&0\\-1&0&1&0\\0&-2&0&0\end{pmatrix},\qquad
M^+=\begin{pmatrix}0&0&-1/2&0\\-1/6&-1/6&0&-1/3\\0&0&1/2&0\\0&0&0&0\end{pmatrix},
```
and $(M^+)^3$ has the entry $1/36$ at position (2,3), which $P$ selects.

*Even powers.* These need not have the zeros, even for $k=1$. For $A_1=E_{12}$, the square of $M^+$ sends $E_{12}$ to $-E_{21}/2$, which is a selected entry.
