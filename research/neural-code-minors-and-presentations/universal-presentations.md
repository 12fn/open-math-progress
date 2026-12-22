# Presentations of neural codes by simplicial complexes: proofs

This is the proof behind the second part of [the main page](README.md). It uses the conventions of Jeffs's 2020 paper throughout. They differ from those of [intervals.md](intervals.md).

## The question and the answer

R. Amzi Jeffs asks in [*Morphisms of Neural Codes*, Question 7.3, p. 22](https://arxiv.org/pdf/1806.02014#page=22)

> Can this simplicial complex be made canonical? More precisely, given an intersection complete code $`\mathcal C`$, is there a simplicial complex $`\Delta`$ and a surjective morphism $`f : \Delta \to \mathcal C`$ such that if $`\Gamma`$ is a simplicial complex and $`g : \Gamma \to \mathcal C`$ is a surjective morphism, there exists a unique morphism $`h : \Gamma \to \Delta`$ with $`g = f \circ h`$?

**No.** The three-word chain already fails. In fact, the surjections with this property are exactly the isomorphisms from simplicial complexes. If uniqueness is dropped, every intersection-complete code has such a presentation in the original paper's conventions, which allow an output neuron to be always present.

The question does not appear in Jeffs's 2021 dissertation. Question 7.2.2 there asks instead whether a unique minimal simplicial complex exists in the minor order. That question is different and is not answered here.

**Which parts hold where.** §§1 and 2 (the negative answer and the classification) are also correct in the dissertation's conventions, where every code contains $`\varnothing`$, every morphism fixes it, and no output neuron is always present. §§3 and 4 are not: they use output neurons that are always present. What happens there instead is described in [extensions.md](extensions.md).

We use the original paper's conventions throughout. A code is a family of subsets of a finite set of neurons. A simplicial complex is closed under taking subsets. A code is intersection complete if it is closed under binary intersections, equivalently all nonempty intersections in this finite setting (compare Jeffs, Lemma 3.12). For code $`D`$ and any set $`s`$ of its neurons let

```math
T_D(s)=\{x\in D:s\subseteq x\}.
```

A trunk is any such set or the empty set. A morphism is a function pulling trunks back to trunks (Definitions 1.1–1.2). It suffices to check singleton tests since preimages commute with intersection, and intersecting nonempty tests amounts to taking the union of their requirements (Proposition 2.5). The empty intersection is the whole domain. A morphism is monotone, since the preimage of $`T_C(f(x))`$ is upward closed and contains $`x`$. In a simplicial complex, a test with a nonempty trunk is itself a face by downward closure, and is the least face in that trunk.

Call a surjective morphism from a complex to $`C`$ a **presentation**. A lift means a morphism $`h`$ satisfying the equation in the question. It need not be onto.

## 1. Direct counterexample

Take $`C=\{\varnothing,\{1\},\{1,2\}\}`$. Intersections of nonempty collections are their least members. Even the empty intersection in this ambient set belongs to $`C`$. There are presentations, for example on the full simplex on two vertices, testing $`\{1\}`$ and $`\{1,2\}`$ for the respective outputs.

Consider **any** presentation $`f:\Delta\to C`$. Since both output neurons occur, there are faces $`A,B`$ such that

```math
1\in f(X)\iff A\subseteq X,\qquad
2\in f(X)\iff B\subseteq X.
```

Taking $`X=B`$ gives $`A\subseteq B`$. A preimage of $`\{1\}`$ forces strict inclusion, and a preimage of $`\varnothing`$ forces $`A\ne\varnothing`$.

Choose $`j\in B\setminus A`$. Define

```math
h(X)=
\begin{cases}
X & A\subseteq X,\\
X\setminus\{j\} & A\nsubseteq X .
\end{cases}
```

Every value is a subface. Each coordinate except $`j`$ still tests its singleton, and $`j`$ now tests $`A\cup\{j\}`$. Thus $`h`$ is a morphism. When $`A`$ is missing, neither $`X`$ nor its subface $`h(X)`$ passes either test. Otherwise $`h(X)=X`$. Hence $`fh=f`$. But $`\{j\}`$ is a face since $`j\in B`$, and $`h(\{j\})=\varnothing`$ since $`A`$ is nonempty and avoids $`j`$.

For $`\Gamma=\Delta`$ and $`g=f`$, both $`h`$ and the identity are lifts. So no presentation of this one code has the property in the question.

## 2. Classification

**Theorem.** For any presentation $`f:\Delta\to C`$ the following are equivalent.

1. Every presentation of $`C`$ lifts uniquely through $`f`$.
2. $`f(\{v\})\ne f(\varnothing)`$ for every actual vertex $`v`$ of $`\Delta`$.
3. $`f`$ is an isomorphism of codes.

**Proof.** Suppose condition 2 fails at $`v`$. Form the cone $`\Gamma`$ with a fresh vertex $`*`$, whose faces are $`X`$ and $`X\cup\{*\}`$ for $`X\in\Delta`$. Define two maps to $`\Delta`$ by

```math
\begin{array}{c|cc}
 & X & X\cup\{*\} \\ \hline
h_0 & \varnothing & X \\
h_1 & X\cap\{v\} & X
\end{array}
```

Both take values in $`\Delta`$ and are onto. In $`h_0`$ the test for any old neuron $`w`$ is $`\{*,w\}`$. In $`h_1`$ only the test for $`v`$ changes, to $`\{v\}`$. Thus both are morphisms. They differ at $`\{v\}`$, but $`fh_0=fh_1`$ by the assumed collision. Their common composite is a presentation, contradicting 1.

Now assume 2. For each vertex $`v`$, the trunk

```math
f^{-1}T_C(f(\{v\}))
```

contains $`\{v\}`$ and excludes $`\varnothing`$ by monotonicity and 2. Its least face can only be $`\{v\}`$. Consequently if $`f(X)\subseteq f(Y)`$, every vertex of $`X`$ belongs to $`Y`$. This proves order reflection, hence injectivity. Let $`r=f^{-1}`$ on words. For a face $`s`$, the preimage under $`r`$ of $`T_\Delta(s)`$ equals $`T_C(f(s))`$ by monotonicity and reflection. Nonface tests and the empty trunk pull back to the empty trunk. Thus $`r`$ is a morphism, proving 3. If 3 holds the only possible lift is $`r g`$, which is indeed a morphism. This proves 1. $`\square`$

In particular, a code has a presentation as in the question exactly when it is isomorphic to a simplicial complex. The chain cannot be one, since two vertices give incomparable singletons, and at most one vertex gives at most two faces. This gives a second proof of the negative answer. The cone argument also works if one requires the lifts themselves to be onto.

## 3. Existence with uniqueness removed

**Theorem.** Every finite intersection-complete code $`C`$ has a presentation $`F:K\to C`$ such that every presentation $`g:\Gamma\to C`$ has at least one lift through $`F`$.

Write $`x\le y`$ for inclusion of words and $`\downarrow c=\{x\in C:x\le c\}`$. Let $`P`$ consist of the subsets $`p\subseteq C`$ such that

```math
\text{for every }c\in C\text{ there is }d\in C
\text{ with } (\downarrow c)\setminus p=\downarrow d.\qquad (1)
```

Call these subsets patterns. Each is upward closed, since if $`y\notin p`$ then the whole of $`\downarrow y`$ misses $`p`$. Each $`C\setminus\downarrow y`$ is a pattern by taking $`d=c\cap y`$. Therefore

```math
E(x)=\{p\in P:x\in p\},\qquad
E(x)\subseteq E(y)\iff x\le y.
```

Indeed if $`x\nleq y`$, the pattern $`C\setminus\downarrow y`$ distinguishes them.

On the finite ground set $`P`$ define

```math
D(S)=\{x\in C:E(x)\subseteq S\},\qquad
K=\{S\subseteq P:D(S)\text{ has an upper bound in }C\}.
```

This is downward closed. For $`S\in K`$, start with $`\downarrow c`$ for any upper bound $`c`$ and remove each pattern outside $`S`$ in turn. By (1) each step leaves a principal ideal, and the final set is exactly $`D(S)`$. Define $`F(S)`$ by

```math
x\le F(S)\iff E(x)\subseteq S.\qquad (2)
```

The greatest word is unique. Since $`D(E(y))=\downarrow y`$, we have $`E(y)\in K`$ and $`F(E(y))=y`$. Every nonempty trunk in $`C`$ is $`\{y:x\le y\}`$ for its least word $`x`$, obtained by intersecting the trunk (Jeffs, Lemma 3.12). Equation (2) pulls it back to $`T_K(E(x))`$. Thus $`F`$ is a presentation.

Let $`g:\Gamma\to C`$ be any presentation. For each $`x\in C`$ there is a least face $`A_x`$ with

```math
x\le g(t)\iff A_x\subseteq t,\qquad (3)
```

by surjectivity and the trunk property. This is the least-preimage construction related to the canonical adjoint in [Geraci–Kunin–Seceleanu, Definition 5.8](https://arxiv.org/pdf/2603.10837#page=13). For each neuron $`i`$ of $`\Gamma`$ put $`p_i=\{x:i\in A_x\}`$. Given $`c`$, choose $`t`$ with $`g(t)=c`$. Then

```math
x\le c\text{ and }x\notin p_i
\iff A_x\subseteq t\setminus\{i\}
\iff x\le g(t\setminus\{i\}).
```

Thus $`p_i\in P`$. Set

```math
H(t)=\{p\in P:\{i:p_i=p\}\subseteq t\}.
```

Unused patterns pass this test vacuously, so their coordinates are always present. This is allowed because the whole code is a trunk. Now $`E(x)\subseteq H(t)`$ says precisely that all $`i`$ in $`A_x`$ lie in $`t`$. Hence $`D(H(t))=\downarrow g(t)`$ by (3). In particular $`H(t)\in K`$ and $`FH=g`$. Each coordinate of $`H`$ is a containment test, as required. $`\square`$

For the void code, with the convention that the void family is simplicial, this construction gives the void family since there is no upper bound in the code. If complexes are required to be nonvoid, use the existence theorem only for nonempty codes. Neither convention affects the counterexample.

## 4. A smallest presentation for existence alone

This section is proved on paper only, not in Lean. It uses the 2020 conventions. "Smallest" here means smallest by number of faces. Keep the notation of §3. Call a presentation **weakly terminal** if it satisfies the conclusion of §3, with no uniqueness condition.

**Theorem.** There is a weakly terminal presentation whose source embeds as a subcomplex of the source of every weakly terminal presentation, by a vertex injection. In particular the weakly terminal presentation with the fewest faces is unique up to isomorphism over $`C`$.

**Proof.** The patterns contain $`\varnothing`$ and are closed under binary unions by two successive applications of (1). Let $`J`$ be the nonempty patterns that cannot be expressed as the union of two strictly smaller patterns. Every pattern is the union of the members of $`J`$ contained in it, by induction on size. Also if a member of $`J`$ is a finite union of patterns, some summand equals it, by induction on the number of summands.

First repeat the construction of §3 with

```math
E_J(x)=\{j\in J:x\in j\}
```

in place of $`E(x)`$, obtaining $`K_J,F_J`$. Separation still holds, since a pattern distinguishing $`x`$ from $`y`$ contains a member of $`J`$ that does so. The removal argument still works, as it only uses (1) for the patterns being removed. This again gives a presentation. For a competing $`g`$, use the lift

```math
H_J(t)=\{j\in J:\{i:j\subseteq p_i\}\subseteq t\}.
```

Indeed $`E_J(x)\subseteq H_J(t)`$ requires precisely those $`i`$ with $`x\in p_i`$ to be in $`t`$, by the union decomposition of $`p_i`$. Thus $`F_J H_J=g`$ as before.

Order $`J`$ by inclusion. Define $`L`$ to consist of **all subsets of those faces of $`K_J`$ that are upper sets in $`J`$**. Each $`E_J(x)`$ is such an upper face. For a face $`S`$ of $`K_J`$ put

```math
R(S)=\{j\in J:\uparrow j\subseteq S\},
\qquad \uparrow j=\{k\in J:j\subseteq k\}.
```

This is the largest upper set contained in $`S`$, and is a face by downward closure. It defines a morphism to $`L`$ since each coordinate tests $`\uparrow j`$. As all $`E_J(x)`$ are upper sets, $`F_J(R(S))=F_J(S)`$ by (2). Hence the restriction $`F_L=F_J|_L`$ is onto and weakly terminal, with lifts $`R H_J`$.

Now let $`b:B\to C`$ be any weakly terminal presentation. Lift $`F_J`$ through it, writing $`b u=F_J`$. For each $`x`$ let $`B_x`$ be the least face in $`b^{-1}(T_C(x))`$. For a vertex $`v`$ of $`B`$ put $`p_v=\{x:v\in B_x\}`$, a pattern by §3. Ignore $`v`$ with $`p_v=\varnothing`$. Every remaining $`v`$ occurs in an image of $`u`$, since for $`x\in p_v`$ we have $`B_x\subseteq u(E_J(x))`$. Thus there is a face $`T_v`$ of $`K_J`$ such that $`v\in u(S)`$ exactly when $`T_v\subseteq S`$. For every word $`x`$ we have

```math
E_J(x)=\bigcup_{v\in B_x} T_v.\qquad (4)
```

In fact the right side lies in $`E_J(x)`$ by the preceding observation, so is a face. Both sides test the same condition $`x\le b(u(S))`$ on faces $`S`$, so they agree by leastness.

For each $`j\in J`$, (4) gives

```math
j=\bigcup_{v:\ j\in T_v}p_v.
```

Choose an index $`v_j`$ in this union with $`p_{v_j}=j`$ by irreducibility. These vertices are distinct. If $`k\in T_{v_j}`$, then $`j=p_{v_j}\subseteq k`$ by the same formula applied to $`k`$. Hence $`T_{v_j}\subseteq\uparrow j`$. For any upper face $`U`$ of $`K_J`$ we have $`v_j\in u(U)`$ whenever $`j\in U`$. Taking subfaces shows $`e(S)=\{v_j:j\in S\}`$ is a face of $`B`$ for every $`S\in L`$.

This proves the subcomplex assertion. If $`B`$ has the same number of faces as $`L`$, the injection on faces is a bijection. Every actual vertex of $`B`$ must then be some $`v_j`$. Since $`p_{v_j}=j`$, we get $`B_x=e(E_J(x))`$ for all $`x`$. Thus

```math
x\le b(e(S))\iff B_x\subseteq e(S)\iff E_J(x)\subseteq S\iff x\le F_L(S).
```

So $`b e=F_L`$ in the equality case. The bijective relabeling on actual vertices and its inverse preserve all trunk tests, including empty trunks for unused coordinates. This proves uniqueness up to isomorphism over $`C`$. $`\square`$

This minimum is among presentations with **existence of lifts for all presentations**. It does not decide [Jeffs's dissertation Question 7.2.2](https://www.math.cmu.edu/~amzij/pdf/Amzi_Jeffs_Thesis.pdf#page=175), which minimizes in the minor order among all simplicial sources. In particular a lift produced in §3 or §4 need not be a surjection.

## 5. Finite check

This check tests only the construction of §1, and only on full simplices. Each vertex is outside $`B`$, in $`B\setminus A`$, or in $`A`$. The last two classes must both occur. Inclusion-exclusion gives $`3^n-2\cdot 2^n+1`$ choices, also the shifted sequence [OEIS A028243](https://oeis.org/A028243). For $`n=2,3,4,5`$ these counts are $`2,12,50,180`$. The file `checks/presentations/lifts.json` gives the two maps in §1 for every choice. A separate program enumerates subsets directly and checks the code, both maps by all trunk preimages and binary meets, surjectivity of $`f`$, nonidentity of $`h`$, and $`fh=f`$. None of the proofs above relies on this check.
