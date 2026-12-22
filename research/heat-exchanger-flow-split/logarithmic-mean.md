# The same example with the logarithmic mean

**Status: written by an AI referee and checked by one more AI session.** No human has reviewed it. It is not in Lean.

The paper's theorems use the arithmetic mean of the two temperature differences at the ends of an exchanger. The usual model of an exchanger uses the *logarithmic mean* instead. One might hope that the four-against-one example is caused by the arithmetic mean. It is not.

**Claim.** In the [four-against-one example](README.md#example-four-against-one), replace the arithmetic mean by the logarithmic mean. The temperatures at equal flows stay the same, so the printed sums are still 31 and 31. The heat derivatives are still 12 and 31/2, and the cost slope is still 7/2.

**Proof.** Write $`F(X,Y)`$ for the mean of the two end differences. For the logarithmic mean, $`F(X,Y)=(X-Y)/\ln(X/Y)`$, extended by $`F(X,X)=X`$. This extension is continuously differentiable, symmetric, and homogeneous of degree one, with positive partial derivatives ([proof, §7](proof.md#7-why-the-driving-force-matters)).

1. *Same temperatures.* In the example both ends of every exchanger have the same difference: 8, 4, 2, 1 on A and 62 on B. There $`F(X,X)=X`$ agrees with the arithmetic mean, so the same temperatures satisfy all balances. They are the only solution. In each exchanger, $`KF(g-Q/w,\,g-Q/b)-Q`$ strictly decreases in $`Q`$, so the duty $`Q`$ is determined.
2. *Same derivatives.* Symmetry gives $`F_X=F_Y`$ at $`X=Y`$, and differentiating $`F(t,t)=t`$ gives $`F_X+F_Y=1`$. So both are 1/2, as for the arithmetic mean. The formula in §7 of the proof then has $`\lambda=1/2`$ in every exchanger. This is the arithmetic recursion, with the same numbers. ∎

The proof uses only the listed properties of $`F`$. So the claim holds for every symmetric, continuously differentiable mean that is homogeneous of degree one, has positive partial derivatives and satisfies $`F(t,t)=t`$.

**Size (floating point, not certified).** With the logarithmic mean the best split is at $`u=-0.1043`$, that is, flows 0.8957 and 1.1043. The heat is 77.1766 there and 77 at equal flows, a loss of 0.23%. These numbers are in part 8 of `checks/independent.py`.

**What it does not say.** The argument needs equal end differences. It does not cover the three-against-one example, where they are unequal. It also does not make the corrected rule exact for the logarithmic mean at other operating points. On the data of Table B.6 the corrected rule still loses about 0.01% there.
