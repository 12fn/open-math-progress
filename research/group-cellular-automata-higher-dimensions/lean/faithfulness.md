# What the Lean theorem says

The target is [Problem 9.10 in v2](https://arxiv.org/pdf/2612.06376v2#page=35), interpreted with the full-shift conventions of §§2 and 4. Run `python3 lean/check.py` from the result directory. The modules use Lean 4.33.1 and compiled Mathlib libraries in the specified formal-conjectures checkout.

## Interface

The shortest way to inspect the result is [Statement.lean](Statement.lean). The theorem `problem_9_10` uses ordinary types for the lattice, neighbourhood set, local rule, commuting factorization, and automaton. It unfolds all auxiliary definitions in the statement. This version takes any natural $d$ and thus includes every requested positive dimension.

The reconstruction theorem is `GCA.answer` in [Theorem.lean](Theorem.lean). Its inputs, in addition to types and instances, are a proof that $p$ is prime, a global endomorphism $F$, an injectively indexed finite neighbourhood, a locality proof, a configuration $c$ and a proof of its finite support. Its conclusion supplies a cone and an automatic shear and proves reconstruction inside and the identity value outside. `GCA.higher_dimensions` proves automaticity for *every* natural slope and intercept even without a covering hypothesis.

| Source | Formal meaning |
|---|---|
| Spatial coordinates in Definition 2.5 extended to $d$ dimensions | Take the finite type `ι := Fin d`. `Space ι` is the type of functions from it to the integers, with pointwise addition. The result also works with an arbitrary finite type of axes. |
| Definition 2.7 and (1) | `Config ι G` is the full function space. `F : Config ι G →* Config ι G` preserves products and identity. `LocalRule F v` asserts a single map on a tuple indexed by finite type $J$ works at every site with offsets $v(j)$ added to the site. The neighbourhood is a set, so take $J=N$ and $v$ the inclusion. Injectivity only distinguishes offsets. Repeated arguments in any presentation can be identified by feeding copies of one input to the local function. `localized` derives the local homomorphism by extending tuples. `separate` proves its input decomposition with elementwise commuting images. There is no assumption of surjectivity or of commutativity of $G$. |
| Finite initial configuration | `FinSupp c` means the set of sites where $c$ differs from $1$ is finite. The starting time is zero. `F^[t]` denotes function iteration. |
| §2.5 and Theorem 4.1 | `IsPart p x a` says $x=ab$, $a,b$ commute, $a$ is killed by some $p^k$, and $b$ is killed by an integer coprime to $p$. These order conditions are equivalent to those in the paper by divisibility of the killing exponent by the order. Grouping all other primes gives this $b$. `uniform` constructs a common exponent and `part_spec` identifies `part hp x` as the unique such $a$. No divisibility hypothesis on the group cardinality is present. |
| Convention 2.3 | `Option ι` indexes time by `none` and space by `some i`. `shearedPart` evaluates the prime part **after** iteration at spatial coordinate $m_i-(\rho t+r)$ in the integers. `Within` is the closed sup-norm bound. `cone` proves existence of a covering pair for the whole unprojected support. `encoded` uses integer-to-natural conversion only where nonnegativity is ensured in the reconstruction conclusion. |
| Definitions 2.1 and 2.2 | `Automatic` quantifies over a finite state type, start, transition, output and **all** finite words. Letters are functions from the coordinate index to `Fin p`. The input operation `appendDigit` acts by $x\mapsto px+a$ on every coordinate, evaluated by a left fold from zero. The state transition is also a left fold, so the reading order is most significant first. The empty word and arbitrarily many leading zero columns are included. `words` proves joint representability of every tuple for $p\ge2$. |

## Proof correspondence

| Written proof | Lean modules and key results |
|---|---|
| §1 | [Auto.lean](Auto.lean) defines the auxiliary integer-lattice predicate `Auto`, proves the carry lemma, shifts and finite support. [Theorem.lean](Theorem.lean) proves `Auto.slope` and `dfa`, converting the partition to the actual DFAO. |
| §2 | `solve` proves the finite section argument using identity past, local dependence, an intertwining equation and injectivity on the specified domain. `past_eq` proves uniqueness by time induction. `det_solve` is the ordered product case. |
| §3 | [Linear.lean](Linear.lean) defines `Pos` by zero, strict delays, addition and composition. `Pos.scale` proves the commuting power step. `lin_solve` handles the scalar equation, `system` eliminates variables, and `abelian` reduces the exponent by subtracting chosen representatives. `Raw` records sums of single shifts and automatic arrays. |
| §4 | [Part.lean](Part.lean) handles CRT and uniqueness. [Space.lean](Space.lean) proves `full_eq` and `full_auto` for the trace extended to times below zero by $1$. |
| §5 | [Group.lean](Group.lean) proves `observe` by well-founded induction on subgroup cardinality. `Obs H` consists of all endomorphisms landing in $H$. `commutative` uses the additive system, `oneTerm` isolates the unique possible full image, and `deterministic` uses a repeated observation along a finite path. |

The proof establishes existence. The state choices in the formalization are noncomputable. The finite example certificates are separate from this theorem and are never loaded by Lean.
