# Proof

The [README](README.md) has the question, the credits and the checking status. Nothing here is checked in Lean and no human expert has reviewed it. **Section 4 is the new part. It has been refereed once, by a separate AI session.** Sections 2 and 3 prove known statements. They are repeated in short form, because Section 4 uses the labelling of Section 2 and the theorem needs the result of Section 3.

**Theorem.** $`\Delta_i`$ is minimally unlabellable exactly for i = 2 and for even i ≥ 6.

## 1. Definitions

$`\Delta_i`$ has the vertices v₁, …, v_N with **N = i + 2** and one more vertex w. The vertex vⱼ is adjacent to vⱼ₊₁ and vⱼ₊₂, and w is adjacent to v₁ and v_N only.

A *labelling* of a graph gives its vertices distinct sets with n elements, for some n, so that two vertices are adjacent exactly if their sets share n − 1 elements. Then we call the sets adjacent, too. We write S(v) for the set of v, S + x for a set with one more element x, and S − x for a set with x removed. Induced subgraphs of labellable graphs are labellable. So for minimality it is enough to remove one vertex.

**Lemma 1 (known, Naimi and Shaw).** Three pairwise adjacent n-sets are either of the form T + a, T + b, T + c with a set T of n − 1 elements (*type −*), or of the form U − a, U − b, U − c with a set U of n + 1 elements (*type +*), but not both.

*Proof.* Let the first two be T + a and T + b. If the third contains T, the type is −. If not, it misses some t in T. It shares n − 1 elements with T + a and with T + b. So it is T − t + a + b, and the type is + with U = T + a + b. In type − the three sets share n − 1 elements, in type + only n − 2. ∎

**Lemma 2 (known, Naimi and Shaw).** In a labelled chain the triangles vⱼvⱼ₊₁vⱼ₊₂ and vⱼ₊₁vⱼ₊₂vⱼ₊₃ have different types.

*Proof.* If both have type −, then S(vⱼ) and S(vⱼ₊₃) both contain S(vⱼ₊₁) ∩ S(vⱼ₊₂), which has n − 1 elements. So they are equal or adjacent. But vⱼ and vⱼ₊₃ are different and not adjacent. For type + use the union in place of the intersection. ∎

Replacing all sets by their complements in a large finite set keeps adjacency and exchanges the two types.

## 2. Odd i: a labelling (known, Malik and Ali 2012)

**Arcs on a circle.** Let M ≥ 5, and compute with residues modulo M. Let b be an extra symbol. Put

```math
I_l=\{l,\ l+1,\ l+2\},\qquad J_l=\{l,\ l+1,\ b\}.
```

For M ≥ 5 these sets with three elements satisfy the following rules.

- $`I_l`$ and $`I_{l'}`$ are adjacent exactly if l′ = l ± 1. The same holds for $`J_l`$ and $`J_{l'}`$.
- $`I_l`$ and $`J_{l'}`$ are adjacent exactly if l′ = l or l′ = l + 1.

Put $`I_l`$ at the place 2l and $`J_l`$ at the place 2l − 1 of a circle with 2M places. Then **two sets are adjacent exactly if their places are at distance 1 or 2.**

For i = 1 take v₁, v₂, v₃, w = 12, 13, 14, 24. For i = 3 take v₁, …, v₅, w = 12, 13, 14, 34, 45, 25. Let i ≥ 5 be odd. Take M = (i + 5)/2 ≥ 5, so the circle has i + 5 = N + 3 places. Give v₁, …, v_N the places 0, 1, …, N − 1, and give w the place N + 1. The places N and N + 2 stay empty. The place of w has distance 2 from the places of v_N and v₁, and distance at least 3 from all others. This is $`\Delta_i`$. ∎

(The program uses the same sets with all residues shifted by 1.)

## 3. Even i: there is no labelling (known, EDGE-Public 2026)

Suppose that i is even and $`\Delta_i`$ has a labelling. Then N is even and N ≥ 4. After taking complements, if necessary, the triangle v₁v₂v₃ has type −. By Lemma 2 the triangle around vⱼ, that is vⱼ₋₁vⱼvⱼ₊₁, has type − for even j and type + for odd j. Write S(v₁) = T + a, S(v₂) = T + b, S(v₃) = T + c.

**Claim.** For even j, b is in S(vⱼ), and S(vⱼ) − b is contained in S(vⱼ₋₁). For odd j, b is not in S(vⱼ).

*Proof.* This is true for j = 1, 2, 3. Let j be even, with b in S(vⱼ) and not in S(vⱼ₊₁). The triangle around vⱼ₊₁ has type +, with U = S(vⱼ) ∪ S(vⱼ₊₁). As b is in U and not in S(vⱼ₊₁), S(vⱼ₊₁) = U − b. So b is in S(vⱼ₊₂). Then S(vⱼ₊₂) − b is the common part C of S(vⱼ₊₁) and S(vⱼ₊₂). The triangle around vⱼ₊₂, if there is one, has type − with the common part C. So S(vⱼ₊₂) = C + b, and S(vⱼ₊₃) does not contain b. ∎

So b is not in S(v₁), and b is in S(v_N).

- *If b is in S(w):* w is adjacent to v₁, so S(w) = S(v₁) − x + b for some x. Also S(v₂) = S(v₁) − a + b. So S(w) and S(v₂) share at least n − 1 elements.
- *If b is not in S(w):* w is adjacent to v_N, so S(w) = S(v_N) − b + y for some y. And S(v_N) − b is contained in S(v_N₋₁). So S(w) and S(v_N₋₁) share at least n − 1 elements.

But w is different from v₂ and from v_N₋₁, and it is not adjacent to them. ∎

## 4. Even i ≥ 6: minimality (new)

Let i ≥ 6 be even, so N ≥ 8. We remove one vertex and give a labelling.

*Without w.* The chain v₁, …, v_N is an induced subgraph of $`\Delta_{i+1}`$, which has a labelling by Section 2.

*Without v₁ or v_N.* By symmetry remove v₁. A chain of N − 1 vertices is left, and w is joined to one of its ends. This is $`\Delta_{i+1}`$ without its first two chain vertices.

*Without vⱼ, 1 < j < N.* Two chains are left: v₁, …, vⱼ₋₁ with r = j − 1 vertices and vⱼ₊₁, …, v_N with s = N − j vertices. The end vⱼ₋₁ is joined to the beginning vⱼ₊₁, and w is joined to v₁ and v_N. As r + s = N − 1 is odd, one of r and s is odd. By symmetry let r be even and s be odd.

Use the sets of Section 2 with M = N/2 + 1 ≥ 5, so there are N + 2 places. Use a second extra symbol c, and put

```math
J'_l=\{l,\ l+1,\ c\}
```

at the place 2l − 1, the same as $`J_l`$. The sets $`J'`$ have the same relations to the sets $`I`$ and to each other as the sets $`J`$. Moreover $`J_l`$ and $`J'_{l'}`$ are adjacent exactly if l = l′, that is, if they have the same place. Label as follows.

| vertices | places | sets |
|---|---|---|
| v₁, …, vⱼ₋₁ | 0, 1, …, r − 1 | I at even places, J at odd places |
| vⱼ₊₁ | r + 1 | J |
| vⱼ₊₂, vⱼ₊₃, …, v_N | **r + 1**, r + 2, …, N − 2 | J′ at odd places, I at even places |
| w | N | I |

As r is even, vⱼ₋₁ has the odd place r − 1 and a set J. The place r + 1 is used twice, once with b and once with c. If s = 1, the third row is empty, and v_N = vⱼ₊₁ has the place r + 1 = N − 1.

We check all pairs.

- *Inside the first row, and inside the third row:* the places are consecutive, and only one of the symbols b and c is used. So these are chains. (Going round the circle the other way, the distance is at least 5.)
- *vⱼ₊₁, with J at the place r + 1.* In the first row it is adjacent only to the place r − 1, that is to vⱼ₋₁. (The other way round, the distance to the place 0 is s + 2 ≥ 3.) In the third row it is adjacent to the set J′ at the same place, which is vⱼ₊₂, and to the set I at the place r + 2, which is vⱼ₊₃. It is not adjacent to the other sets J′, and the other sets I are at distance 3 or more.
- *First row and third row.* The smallest distance between places is 2, between r − 1 and r + 1. There we have J and J′ at different places, which are not adjacent. All other distances are at least 3. The other way round, the distance from N − 2 to N + 2 is 4.
- *w, with I at the place N.* The place 0 of v₁ is the same as N + 2. So the distance to v₁ is 2, and w is adjacent to v₁. The place 1 has distance 3. If s ≥ 3, then v_N has the place N − 2 and a set I, so w is adjacent to v_N. All other places are at most N − 3, also the place r + 1 = N − s of vⱼ₊₁. If s = 1, then v_N has the place N − 1 and a set J, so w is adjacent to v_N. The next place is r − 1 = N − 3.

All sets are different. So this is a labelling of $`\Delta_i`$ without vⱼ. ∎

*Where i ≥ 6 is used.* The rules in Section 2 need M ≥ 5, that is N ≥ 8. On a circle with M = 4 any two sets $`I_l`$ are adjacent.

**i = 2.** Here N = 4. The chain v₁, …, v₄ without w has the labelling 12, 13, 14, 34. Without v₂, and by symmetry without v₃, a cycle v₁, v₃, v₄, w is left, with the labelling 12, 13, 34, 24. Without v₁ or v₄ a triangle with one more edge at a corner is left. Label the triangle 12, 13, 14 and the extra vertex 25. Together with Section 3 this shows that $`\Delta_2`$ is minimally unlabellable. (Known: it is graph (iii) in Theorem 3.3 of DeVos, Dyck, Jedwab and Simon.)

## 5. The exception i = 4

$`\Delta_4`$ without v₅ has the vertices v₁, v₂, v₃, v₄, v₆, w. The edges are those of the two triangles v₁v₂v₃ and v₂v₃v₄, and v₄v₆, v₆w, wv₁. **This graph is not labellable,** so $`\Delta_4`$ is not minimally unlabellable. This is known: it is graph (ii) in Claim 3.6 of DeVos, Dyck, Jedwab and Simon. Here is a short proof with the same notation.

After taking complements, if necessary, S(v₁) = T + a, S(v₂) = T + b, S(v₃) = T + c. By Lemma 2 the second triangle has type +, with U = T + b + c. So S(v₄) = T − t + b + c for some t in T.

- *The set of w.* It is S(v₁) − x + y, and it is neither equal nor adjacent to T + b and T + c. If x = a, it would contain T. So x is in T. If y were b or c, it would contain T − x + y, a set with n − 1 elements that lies in T + y. So S(w) contains neither b nor c.
- *The set of v₆.* It is S(v₄) − p + q, and it is neither equal nor adjacent to T + b and T + c. If p = b, it would contain T − t + c, a set with n − 1 elements that lies in T + c. In the same way p = c is impossible. So S(v₆) contains b and c.

So S(v₆) contains two elements that are not in S(w), and the two sets are not adjacent. But v₆ and w are adjacent. Contradiction. ∎

For odd i the graph is labellable, and for even i ≠ 4 it is minimally unlabellable by Sections 3 and 4. This completes the proof of the theorem. ∎

## 6. The complete search in the program

For a connected graph with v vertices it is enough to try sets with v − 1 elements. Take a labelling and a spanning tree that starts at the vertex u. Along each of the v − 1 edges of the tree one element is exchanged. So at most v − 1 elements of S(u) are missing in some other set, and all others are in every set. Remove these common elements from all sets. Then the sets have at most v − 1 elements, and one can add new common elements until there are exactly v − 1.
