# What the Lean theorems say

The target is [Thejitha and Fathima, arXiv:2609.03926v4, p. 29](https://arxiv.org/pdf/2609.03926v4#page=29), with $\bar b^k_{r,s}$ specified by [equation (1.2), p. 3](https://arxiv.org/pdf/2609.03926v4#page=3). All project declarations are in namespace `OC`.

## Statement and definitions

* [Main.lean](Main.lean) defines `first` and `second` as literal sets of natural-number triples in the order $(r,s,k)$, matching the two lists. `conjecture71 (n : ℕ)` is the conjunction of two universally quantified implications, with indices `25*n+10` and `25*n+20` and integer congruence to zero modulo 5. This includes $n=0$. `reflected` separately gives `25*n+15` and `25*n+5`. Neither theorem takes a mathematical hypothesis besides membership in the corresponding list.
* [Series.lean](Series.lean) defines `ZS` as `PowerSeries ℤ`. `euler` takes its coefficient of degree $n$ from $\prod_{j=0}^{n-1}(1-X^{j+1})$. Later factors agree with 1 through that degree. This is precisely $f_1$ with $X=q$. `f2` and `f4` substitute $X^2$ once and twice, giving $f_2$ and $f_4$.
* `num` and `den` place all exponents on the appropriate side of a fraction **before** subtraction, avoiding natural-number truncation. `B r s k` is
  $$
  \frac{f_2^{3(sk)}f_4^{rk}}{f_1^{2(sk)} f_2^{2(rk)} f_4^{sk}}
  =\frac{f_2^{(3s-2r)k}}{f_1^{2sk} f_4^{(s-r)k}}.
  $$
  `denconst` proves that the denominator has constant coefficient 1. `cancelB` uses `mul_invOfUnit` to justify cancellation. `bbar r s k n` is the integer coefficient of degree $n$ in `B r s k`.
* This is a formalization from the authors' generating function. The elementary derivation of (1.2) from choices of colors and overlines is given in [proof.md](../proof.md), Section 1. The Lean development does not define a separate finite type of colored partitions or prove its cardinality equals `bbar`. There is no assumption about the modular behavior of `B`.

## Proof dependencies

| File | Mathematical content |
|---|---|
| [Base.lean](Base.lean) | `F = ZMod 5`, `S = PowerSeries F`, `E` for $q\mapsto q^2$, `D` for $q\,d/dq$, the Frobenius formula `fifth` and two order arguments. |
| [Calculus.lean](Calculus.lean) | `Pair` states the initial terms and duplication laws. `Pair.law` derives the invariant and both derivative identities of Section 3. |
| [Theta.lean](Theta.lean) | `A = theta chi` is the signed square series, defined by finite boxes large enough for each coefficient. `U = E A * A⁻¹` is the quotient $u$, distinct from the extraction operator $U_5$. `binary` proves the lattice identities. `apair` supplies all hypotheses of `Pair.law`. |
| [Gauss.lean](Gauss.lean), [Product.lean](Product.lean) | `finite_gauss` proves the finite identity by telescoping. `Agree` tracks equality through a given order. `gauss` proves $a f_2=f_1^2$ over the prime field. |
| [Extract.lean](Extract.lean) | `Pass F c` is existence of $G$ satisfying (3). `row1` through `row9` use explicit witnesses in the order of the proof table. The local tactic applies product and power rules, then polynomial reasoning modulo 5 with the invariant. Each result is checked by Lean. |
| [Series.lean](Series.lean) | `red` is coefficientwise reduction. `redEuler` connects the integer and prime-field products. `cancelB` proves $B(au)^{rk}=u^{sk}$ in the prime field. `Pass.shift` and `test` implement the 25th power shifts. `conclusion` compares coefficients of degree $5i$ with $i=5n+t$ and applies `Int.modEq_zero_iff_dvd`. |
| [Main.lean](Main.lean) | `group1` and `group2` discharge the list cases and shift arithmetic. The two final proofs check the four residue multipliers with `decide +kernel`. |

## Reproduction and trust

From the project root run `FC=~/lean/formal-conjectures ./lean/check.sh`. This reads the pinned Lean 4.33.1 toolchain name and prebuilt packages from `FC`. It builds every project module locally, checks the printed axiom lists, and tests an altered polynomial witness in a separate input. The two expected axiom lists are exactly `[propext, Classical.choice, Quot.sound]`. All explicit `decide` calls use `+kernel`. The large algebraic identities have proofs by simplification and ring reasoning. No external program or certificate is imported by the Lean proofs.

