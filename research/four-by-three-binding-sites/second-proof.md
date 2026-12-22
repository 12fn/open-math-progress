# A second proof of the lower bound

> **Written by the referee, not reviewed by anyone else.** The AI referee of [proof.md](proof.md) wrote this argument and its checker. It shares no code with the first proof and replaces its analysis of faces.

**Claim.** For generic complex coefficients of bidegree $`(4,3)`$, one assignment of the opposite-edge factors has at least 1128 nondegenerate solutions.

The mixed volume of the reduced system is 1128, so by Bernstein's bound there are at most 1128 isolated solutions. Together this gives exactly 1128, hence $`4!\,3!\cdot1128=162432`$. No faces are examined. The assignments, the reduced system and the passage to coefficients are those of [proof.md](proof.md), sections 1 and 5.

## The certificate

[certificates/fiber_certificate.json](certificates/fiber_certificate.json) records

* a prime $`p=1073741827`$,
* values modulo $`p`$ of the single-site constants $`g,h`$ and of the row and column products $`r,c`$ of the interactions, with $`\prod r=\prod c`$,
* target values for the six interior coefficients,
* a polynomial $`w(t)`$ of degree 1128 over $`\mathbb F_p`$, and twelve polynomials $`x_{ij}(t)`$.

The interactions at a root $`t`$ of $`w`$ are $`w_{ij}=x_{ij}(t)`$. The program [verify_fiber.py](verify_fiber.py) checks that

1. $`w`$ is squarefree,
2. all thirteen equations (four row products, three column products, six interior coefficients) hold modulo $`w`$,
3. some linear form in the $`x_{ij}`$ equals $`\alpha t+\beta`$ with $`\alpha\ne0`$, so different roots of $`w`$ give different points,
4. the $`12\times12`$ Jacobian of the four row equations, two of the column equations and the six interior equations is invertible modulo $`w`$.

It uses only the Python standard library and takes about 12 seconds. The certificate was found with the solver msolve, but the program does not trust the solver.

## The proof

Over the algebraic closure of $`\mathbb F_p`$ the system has 1128 distinct nondegenerate solutions. Their coordinates are nonzero because the row products are nonzero.

*Lifting to characteristic zero.* Let $`K`$ be the fraction field of the Witt vectors of $`\overline{\mathbb F}_p`$. This is a field of characteristic zero whose ring of integers reduces to $`\overline{\mathbb F}_p`$. Lift $`g,h,r,c_0,c_1`$ and the six targets in any way, and put $`c_2=\prod r/(c_0c_1)`$. By Hensel's lemma each of the 1128 solutions lifts to a solution over $`K`$ of the twelve equations in item 4. The lifts are distinct and nondegenerate, and their coordinates are units, so they are nonzero. The third column equation follows from the other product equations.

*Moving to the complex numbers.* The data and the 1128 solutions generate a finitely generated extension of $`\mathbb Q`$. Such a field embeds in $`\mathbb C`$. So some complex parameter point has at least 1128 nondegenerate solutions with nonzero coordinates.

*From one point to the generic point.* By the implicit function theorem these solutions persist on a neighborhood of that point in the ordinary topology. The number of solutions is constant on a nonempty Zariski open subset of the irreducible parameter space, and this subset meets the neighborhood. So the generic number is at least 1128. ∎

## What it still relies on

The upper bound needs the mixed volume 1128. [check.py](check.py) computes it exactly. The referee also computed it with gfan and by inclusion–exclusion over volumes from qhull.

## Three by three sites

[certificates/fiber_certificate_33.json](certificates/fiber_certificate_33.json) does the same for bidegree $`(3,3)`$. It has 54 points per assignment, and $`3!\,3!\cdot54=1944`$. Ren, Martini and Torres already obtained 1944 from a Gröbner basis (section 5.3 of their paper). Only the short certificate is new.
