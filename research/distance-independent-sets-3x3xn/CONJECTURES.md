# Unproved patterns

None remain from the computations. The experimental orders, numerator lengths, and lack of cancellation in characteristic zero are theorems in the proof. The generalization to arbitrary connected sections in §3 is also proved.

## A false lead resolved

Early modular experiments suggested one might prove coprimality throughout the tail just by reducing modulo 3. I saw no common factor for $4\le m\le24$ ($m=\ell-3$). Checking additional residues exposed the problem at $m=54$. This is an auxiliary arithmetic observation, independent of the enumeration proof.

In fact for $m\ge4$ the displayed large-distance pair has a nonconstant common factor **modulo 3 exactly when** $m\equiv54\pmod{80}$. Here is a proof so that the initial pattern is not left as a guess.

Reduce the polynomial identity of §4 modulo 3. Its scalar survives, and $1+2x^2=1-x^2$. A common root in the algebraic closure would be a root of the determinant as before. Zero is impossible and $Q(1)=Q(-1)=1$ in this field. This leaves the quartic $f=x^4+2x^3+x^2+x+2$. It is irreducible. Its values at $0,1,-1$ are nonzero. In a monic quadratic splitting the constants must be 1 and 2. The two linear coefficients have sum 2 and product 1, so both equal 1, contradicting the required coefficient of $x$.

Thus a common factor is equivalent to simultaneous vanishing at $X=x\bmod f$ in the field of 81 elements. As $X^{80}=1$ by Lagrange's theorem and $X\ne0,1$, one can check the cleared determinants $C,H$ using only $z=X^m$ for $4\le m\le83$. The checker `mod3.py` computes in this quotient by polynomial multiplication and long reduction, builds $A$ from site distances and expands the two determinants by permutations. The weight matrix reduces to the identity. Reversing the sign of the last row of the bordered determinant has no effect on vanishing. It returns only 54, as recorded in `cert/mod3.json`. Run `python3 mod3.py` and `python3 mutate.py` to verify and to see rejection of the class 55. The failure of the one-prime shortcut led to the characteristic-zero argument in §4.
