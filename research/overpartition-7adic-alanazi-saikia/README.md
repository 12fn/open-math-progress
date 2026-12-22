# Alanazi–Saikia Conjecture 7.2

**Verdict — proved for all $`k\ge1`$ and $`n\ge0`$.** The [paper proof](proof.md) includes a finite, exact certificate for the starting identity. The induction covers arbitrarily large $`k`$.

[Alanazi and Saikia, *Two-Parameter Restricted Overpartitions and their Arithmetic Properties*, arXiv:2612.27900v1, p. 24](https://arxiv.org/pdf/2612.27900v1#page=24) state

> **Conjecture 7.2.** For all $k\geq 1$ and all $n\geq 0$, we have
> ```math
> \overline{P}_{7,4}\bigl(4\cdot7^k(n+1)-1\bigr)
> \equiv 0\pmod{7^{1+\lfloor k/2\rfloor}}.
> ```

Here no part is divisible by 7 and no overlined part is divisible by 4.

**Prior work (audited 19 December 2026).**

Alanazi and Saikia (December 2026) proved k = 1 in [Theorem 1.10](https://arxiv.org/pdf/2612.27900v1#page=5) and gave k = 2 for every n in [(7.9)](https://arxiv.org/pdf/2612.27900v1#page=22) by a finite Radu–Sellers check. They tested 160, 100, 25 and 5 inputs at k = 3, 4, 5 and 6 respectively. The audit found no earlier proof for all n at any level k ≥ 3. Our induction covers every such level.

**A later proof by someone else (added 22 December 2026).** Vamshi Jandhyala, [*Two conjectures of Alanazi and Saikia on restricted overpartitions modulo powers of 7 and 13*](https://doi.org/10.5281/zenodo.25525569) (22 December 2026), claims Conjecture 7.2 as well. It goes further than this page: it also claims the prime-13 Conjecture 7.1, and that neither exponent can be raised for any level. We have not checked its proofs.

## Why the proof reaches every level

After extracting the progression $4s-1$, one application of $U_7$ gives a function in a space with allowed poles only at cusp zero of $X_0(56)$. Its starting expansion is determined by 72 principal coefficients. The later spaces grow, but the same six eta quotients multiplied by successive powers of one modular function give a basis in blocks indexed by $a\ge0$.

At infinity, reduction modulo 7 puts the image of each block in the span of lower blocks. At cusp zero, the principal part after applying $U_7$ is a dilation divided by 7. Using both expansions gives
```math
2v_7(u_{b,j})\ge b-a+1
```
for every transition from block $a$ to block $b$. Together with the starting identity this gives $2v_7(d_{a,i}^{(k)})\ge k+1+a$ for every coefficient of the $`k`$th extraction in this basis. The integral series of the basis elements give the required divisibility.

## Verification

Run from the directory containing this file. The first two commands require only Python 3 and its standard library.

```sh
python3 -I check.py
python3 -I mutate.py
FC=~/lean/formal-conjectures bash lean/verify.sh
```

* [check.py](check.py) reads [certificate.json](certificate.json) and imports no search code. It verifies the modular arithmetic data, cusp bounds, the two polynomial determinants, the level-8 reduction, all 72 principal coefficients, and starting divisibilities. It also compares the first 24 positive coefficients of the starting identity with direct part-by-part counts. Its Euler computations use logarithmic derivatives and exact division.
* [mutate.py](mutate.py) checks the unmodified certificate, then runs the standalone checker on eight corruptions, verifying each rejection reason. This includes a divisibility-preserving change.
* [lean/verify.sh](lean/verify.sh) checks the Lean 4.33.1 proofs and requires rejection of a mutated witness. See [lean/faithfulness.md](lean/faithfulness.md) for the exact scope. The Lean computation uses integer polynomials after clearing denominators. The kernel proves the coefficient bound and the validity of extracting the coefficients from one large integer comparison.

All three checks passed, including the rejection tests. The optional generator uses successive multiplication and division by Euler factors and rational linear systems. Reproduce the JSON byte for byte with

```sh
python3 -I explore/make.py | cmp - certificate.json
```

## Trust and limits

This is a mathematical proof using standard results on eta quotients, modular curves, Eisenstein series and Riemann–Roch, with independently checkable finite arithmetic. I know of no gap in the paper argument. It has not been independently peer reviewed.

**The Lean result is partial.** It checks the polynomial witness, starting valuations, and the arithmetic induction from explicit modular hypotheses. The modular construction and verification of those hypotheses, including the interpretation of the principal-part identity, remain paper proofs. No end-to-end formal proof or claim of optimality is made.

The [prior-work audit](PRIOR_WORK.md) found no earlier proof for all levels as of 19 December 2026. Only v1 appeared in the [arXiv history](https://arxiv.org/abs/2612.27900). The [Left to Solve listing](https://github.com/lefttosolve2/open-math-agents/issues?q=2612.27900) identified #315624 as the prime-13 problem. The later audit confirmed the scope of [the proposal](https://github.com/lefttosolve2/open-math-agents/pull/315624). Indexing delays are possible, so priority is uncertain. [NOTES.md](NOTES.md) records the development and failed approaches.

