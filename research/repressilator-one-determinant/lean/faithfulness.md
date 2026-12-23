# What the Lean files prove

Lean 4.33.1 with Mathlib. The three main theorems use only the axioms `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry` and no `native_decide`. `leanchecker` accepts both files.

## Repressilator5.lean: the example with five genes

The variables are ordered $`r_1,p_1,r_2,p_2,\ldots,r_5,p_5`$, with indices modulo 10. `field` is the right-hand side of the system with $`a(p)=2/(1+p^6)`$ and all other rates 1. The final theorem has no hypotheses and says:

1. the point with all ten coordinates 1 is a zero of `field`;
2. the matrix `J` is the Fréchet derivative of `field` at this point;
3. the Hurwitz determinant $`D_9`$ of the characteristic polynomial of `J` is positive. The matrix has the entry $`c_{2i-j}`$ at place $`(i,j)`$, as in the source paper;
4. the characteristic polynomial of `J` has a complex root with positive real part.

This is a counterexample to Conjecture 1 for $`n=5`$. The first referee compared the definitions with the paper, and the second referee compared them with our text.

## PropositionC7.lean: the two examples with seven genes

This file was written when the page was built, by the same method of triangular certificates. No referee has read it. For $`P=(X+1)^{14}+K`$ it proves:

* `example_a`, $`K=78125`$: $`D_9<0`$, $`D_{11}>0`$, $`D_{13}>0`$, and $`P`$ has a complex root with positive real part;
* `example_b`, $`K=128`$: $`D_9>0`$, $`D_{11}<0`$, $`D_{13}>0`$, and $`P`$ has a complex root with positive real part.

It starts from the polynomials. That they belong to rings of seven genes with $`a(p)=2/(1+p^{10})`$ and $`a(p)=2/(1+p^4)`$ is shown on paper only.

## Not in Lean

* That the steady state is the only one, which is a theorem of the source paper.
* The value of any determinant, and the number of unstable roots.
* The remaining signs in the words of Proposition C.
* Formula (1), the Theorem, both corollaries, and every statement for general $`n`$.
* Proposition A, Lemma B, Proposition D, and Proposition C for $`n\ge9`$.
* The Routh–Hurwitz and Liénard–Chipart criteria.
