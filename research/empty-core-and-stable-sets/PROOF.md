# Proofs: strictly stable sets and empty cores

## 1. Definitions

They follow A. Stolwijk's thesis (pp. 9–25 and 56).

- A **game** has the players N = {1, …, n} and a *worth* v(S) for each coalition S. A coalition is a nonempty set of players.
- The game is **superadditive** if v(S ∪ T) ≥ v(S) + v(T) for disjoint S, T.
- For a vector x write x(S) for the sum of $`x_i`$ over S. An **imputation** is a vector x with $`x_i\ge v(\{i\})`$ for all i and x(N) ≤ v(N).
- x dominates y **strongly** over S if $`x_i>y_i`$ for all i in S, and x(S) ≤ v(S).
- x dominates y **weakly** over S if $`x_i\ge y_i`$ for all i in S, y(S) < x(S), and x(S) ≤ v(S).
- The **core** is the set of imputations that are not strongly dominated (Definition 4.1). For superadditive games these are the imputations with x(S) ≥ v(S) for all S (Theorem 4.2).
- A set Z of imputations is **strictly stable** if every imputation outside Z is strongly dominated by an element of Z, and no element of Z is weakly dominated by an element of Z (Theorem 7.13).

*Remarks on the source.* (1) The second line of Definition 3.10 (weak domination) prints "≥ v(S)" for x(S). It must be "≤ v(S)", as the proofs of the thesis show. (2) Definition 7.12 defines strictly stable sets with *dual* domination in the second condition. Theorem 7.13 says that weak domination gives the same sets. Our example satisfies both forms, see Section 2.

**In the usual terms.** Z is strictly stable exactly if Z is a stable set of von Neumann and Morgenstern for strong domination *and* for weak domination. (Strong domination implies weak domination. So if every outside imputation is strongly dominated by Z, it is also weakly dominated, and if there is no weak domination inside Z, there is no strong one. The other direction is clear.)

## 2. The counterexample with four players

- v({1,2}) = v({3,4}) = v({1,4}) = v({2,3}) = ½,
- v({1,3}) = v({2,4}) = 0, and v({i}) = 0 for each single player,
- v(S) = 1 for all S with three or four players.

**It is superadditive.** Two disjoint pairs have together the worth 1 or 0, a pair and a single player at most ½, a triple and a single player 1, two single players 0. The union is worth at least as much each time.

**The core is empty.** An x in the core has x(S) ≥ 1 for each of the four triples S. Every player is in three of them. Adding gives 3 · x(N) ≥ 4, but x(N) ≤ 1.

**The set.**

```math
Z=\{\,z(t)=(t,\ \tfrac12-t,\ t,\ \tfrac12-t)\ :\ 0\le t\le\tfrac12\,\}.
```

**No weak domination inside Z.** Let t ≠ t'. Going from z(t') to z(t), either 1 and 3 gain and 2 and 4 lose, or the other way round. If z(t) dominates z(t') weakly over S, then no member of S loses. So S is contained in {1,3} or in {2,4}, and v(S) = 0. But the players who gain have a positive amount in z(t), so z(t)(S) > 0 = v(S). This is not allowed.

*(The same holds for dual domination. Its extra case needs a coalition S on which both imputations agree, and a strictly larger total for the dominated one outside S. All elements of Z have total 1, so this cannot happen.)*

**Every other imputation is strongly dominated by Z.** Let y be an imputation outside Z.

1. If $`y_1+y_2<\tfrac12`$, choose t with $`y_1<t<\tfrac12-y_2`$. Then z(t) gives more to 1 and to 2, and their total is ½ = v({1,2}).
2. If $`y_3+y_4<\tfrac12`$, choose t with $`y_3<t<\tfrac12-y_4`$ and use {3,4} in the same way.
3. Otherwise $`y_1+y_2=y_3+y_4=\tfrac12`$, because y(N) ≤ 1. Write y = (s, ½ − s, u, ½ − u). As y is not in Z, s ≠ u.
   - If s < u, choose s < t < u. Then t > s and ½ − t > ½ − u, so players 1 and 4 get more, and their total is ½ = v({1,4}).
   - If s > u, choose u < t < s. Then ½ − t > ½ − s and t > u, so players 2 and 3 get more, and their total is ½ = v({2,3}). ∎

**More players.** For n > 4 add players 5, …, n who never change the worth: v(S) = v(S ∩ {1,2,3,4}). Give them 0 in Z. The game stays superadditive, and the core stays empty, since still 3(x₁ + … + x₄) ≥ 4 would be needed.

- *Outside Z.* If an added player gets a positive amount in y, then $`y_1+\dots+y_4<1`$, and case 1 or case 2 applies. Otherwise the proof is as above.
- *Inside Z.* The added players always get 0. So a coalition S that weakly dominates must contain a gaining player from 1, …, 4 and no losing one. Again z(S) > 0 = v(S).

So **for every n ≥ 4 there is a superadditive game with n players, an empty core and a strictly stable set.**

## 3. A whole family

**Proposition.** Keep v(N) = 1 and the worths of the pairs and of the single players from Section 2, and let the four triples have any worths between ½ and 1. Then the game is superadditive and Z is strictly stable. The core is empty exactly if

```math
\max(v_{123},v_{134})+\max(v_{124},v_{234})>\tfrac32 .
```

*Proof.* Superadditivity: a pair and a single player have together at most ½, and a triple and a single player at most 1. The proof that Z dominates everything outside uses only pairs. Inside Z, a coalition without a losing player is contained in {1,3} or {2,4}, so the triples play no part. Hence Z is strictly stable.

Let x be in the core. Then x(N) = 1, and x₁ + x₂, x₃ + x₄, x₁ + x₄, x₂ + x₃ are all at least ½, so all are equal to ½. This says x = z(t) for some t in [0, ½]. The triples {1,2,3} and {1,3,4} have the total ½ + t in z(t), and {1,2,4} and {2,3,4} have 1 − t. So x is in the core exactly if max(v₁₂₃, v₁₃₄) − ½ ≤ t ≤ 1 − max(v₁₂₄, v₂₃₄). Both bounds lie in [0, ½]. Such a t exists exactly if the two maxima add up to at most 3/2. ∎

For example it is enough to raise the two triples {1,2,3} and {1,2,4} to 1 and to leave the other two at ½. If all four triples have the worth ½, the core is all of Z.

## 4. Three players: the conjecture holds

**Theorem.** A superadditive game with three players and an empty core has no strictly stable set.

(A superadditive game with one or two players has a nonempty core. For two players take (v({1}), v({1,2}) − v({1})).)

*Proof.* If v(N) = v({1}) + v({2}) + v({3}), then by superadditivity v({i,j}) ≤ v({i}) + v({j}), so the vector of the single worths is in the core. So v(N) is larger than this sum. Subtract constants from the payoffs and scale, so that v({i}) = 0 and v(N) = 1. This does not change any domination. For k = 1, 2, 3 let

```math
d_k=1-v(N\setminus\{k\}),\qquad 0\le d_k\le1 .
```

For x with x(N) = 1, the condition x({i,j}) ≥ v({i,j}) says $`x_k\le d_k`$, where k is the third player. So the core consists of the x with x(N) = 1 and $`0\le x_k\le d_k`$. It is empty exactly if $`d_1+d_2+d_3<1`$.

Suppose that Z is strictly stable. Z is not empty, because there are imputations. **Each x in Z has x(N) = 1.** Otherwise there is an imputation y that is larger in all coordinates, and y dominates x strongly over N. So y is not in Z, and some w in Z dominates y strongly over some T. Then w dominates x strongly over T, a contradiction.

**(a) A test.** For x with x(N) = 1, x({i,j}) ≤ v({i,j}) holds exactly if $`x_k\ge d_k`$. So if x and z are in Z, $`z_i\ge x_i`$, $`z_j\ge x_j`$ and one of the two is strict, then $`z_k<d_k`$. (Otherwise z would dominate x weakly over {i,j}.)

**(b) A step.** Let x be in Z with $`x_3>d_3`$. Take α, β > 0 with $`\alpha+\beta\le x_3-d_3`$ and put

```math
y=(x_1+\alpha,\ x_2+\beta,\ x_3-\alpha-\beta).
```

Then $`y_3\ge d_3`$, so y dominates x strongly over {1,2}, and y is not in Z. So some z in Z dominates y strongly over some T.

- T is not N, as z(N) = y(N) = 1. T is not a single player, as v({i}) = 0 and $`z_i>y_i\ge0`$.
- T is not {1,2}. Otherwise z would dominate x too.

So T = {1,3} or T = {2,3}. Let T = {1,3}. Then $`z_1>x_1+\alpha`$, $`z_3>y_3\ge d_3`$, and $`z_2\ge d_2`$ because z({1,3}) ≤ v({1,3}).

- $`z_3<x_3`$. Otherwise z would dominate x weakly over {1,3}.
- $`z_2<x_2`$. Otherwise (a) with the pair {1,2} gives $`z_3<d_3`$, which is false.
- Now $`x_2>z_2`$ and $`x_3>z_3`$, so (a) with the pair {2,3} gives $`x_1<d_1`$. Also $`x_2>z_2\ge d_2`$ and $`x_3>d_3`$.

**(c) Types.** Say that x in Z has *type* i if $`x_i<d_i`$ and the two other coordinates are larger than their d. An x has at most one type. As $`d_1+d_2+d_3<1`$, every x in Z has some $`x_k>d_k`$, and then (b), with the players renamed, shows that x has a type. In (b) with $`x_3>d_3`$, T = {1,3} gives type 1 and T = {2,3} gives type 2.

So if x has type 1, then every step from $`x_3>d_3`$ uses T = {1,3}, and in the same way every step from $`x_2>d_2`$ uses T = {1,2}. In the first case $`z_2\ge d_2`$ and $`z_3>d_3`$, so the type of z can only be 1. The second case is the same. **So a step from an element of type 1 leads to an element of type 1 with a larger first coordinate.**

**(d) The end.** Rename the players so that Z has elements of type 1. Let m be the supremum of $`x_1`$ over all elements of type 1, so m ≤ d₁. Put $`2\eta=1-d_1-d_2-d_3>0`$. For x of type 1

```math
(x_2-d_2)+(x_3-d_3)=1-x_1-d_2-d_3>2\eta ,
```

so one of the two terms is larger than η, say $`x_3-d_3`$. Take α = η and a small β > 0 in (b). This gives an element z of Z of type 1 with $`z_1>x_1+\eta`$. For an x with $`x_1>m-\eta`$ this contradicts the choice of m. ∎

## 5. What superadditivity is needed for

Definition 2.1 of the thesis does not ask for superadditivity. Page 9 says: "For now we look at models with the property". The counterexamples above are superadditive, so they answer the conjecture in both readings. For the theorem on three players there are two cases.

**If the core means the undominated imputations** (Definition 4.1), superadditivity can be dropped, as long as the game has an imputation at all.

*Proof.* If v(N) is the sum of the single worths, there is exactly one imputation. It is not dominated, so the core is not empty. Otherwise normalise as above, so that v({i}) = 0 and v(N) = 1, and replace each v(S) by max(0, min(v(S), 1)). All imputations have 0 ≤ x(S) ≤ 1, and a dominating x has x(S) > 0. So neither strong nor weak domination between imputations changes. The new game is superadditive: a pair has a worth between 0 and 1. So the theorem applies. ∎

(If v(N) is smaller than the sum of the single worths, there are no imputations. Then the core is empty, and the empty set is strictly stable in a trivial sense.)

**If the core means the imputations with x(S) ≥ v(S) for all S,** superadditivity is needed. Let v({1,2}) = 2, v(N) = 1, and let all other worths be 0. No imputation has x₁ + x₂ ≥ 2, so this "core" is empty. But the set {(t, 1 − t, 0) : 0 ≤ t ≤ 1} is strictly stable. *(Inside it one of the players 1, 2 loses, so a dominating coalition contains only one gaining player, and perhaps player 3, and is worth 0. An imputation y outside the set has y₁ + y₂ < 1, and is dominated over {1,2}.)*
