# Proof

The [README](README.md) has the question, the credits and the checking status. **The graph is known** (Arends 2009). Nothing here is checked in Lean and no human expert has reviewed it.

H is the graph with the ten vertices u, w, x₁, …, x₈ and the 16 edges

- xᵢxᵢ₊₁ for i = 1, …, 8, where x₉ = x₁,
- ux₁, ux₂, ux₅, ux₆,
- wx₃, wx₄, wx₇, wx₈.

G is its complement. "The paper" is Cranfill, Mitchell, Narayan and Tsutsui (2012).

**Proposition.** G is connected and has no duplicate vertices, H has no 4-cycle, OS(G) = 3 and msr(G) = 4.

## 1. The conditions of the conjectures

*H has no 4-cycle.* This means that no two vertices have two common neighbours. The vertices u and w have none. The common neighbours of u and xᵢ are neighbours of xᵢ on the cycle that belong to {x₁, x₂, x₅, x₆}, and there is always exactly one: x₂ for x₁, x₁ for x₂, x₂ for x₃, x₅ for x₄, and so on by symmetry. The same holds for w. Two vertices xᵢ, xⱼ have at most one common neighbour on the cycle, because its length is 8, and at most one of u and w is a common neighbour. If they have both kinds, then j = i ± 2 and both belong to the same group {x₁, x₂, x₅, x₆} or {x₃, x₄, x₇, x₈}. But two members of a group have distance 1, 3 or 4 on the cycle.

*G is connected,* because u and w are joined in G, each of the vertices x₃, x₄, x₇, x₈ is joined to u, and each of x₁, x₂, x₅, x₆ is joined to w.

*No duplicate vertices.* Two vertices of G have the same closed neighbourhood exactly if they have the same neighbours in H. But no two vertices of H have the same neighbours, since every vertex of H has at least three neighbours and two vertices have at most one in common.

*OS(G) = 3.* By Proposition 3.7 of the paper, OS(G) ≥ 4 only if H has a 4-cycle. So OS(G) ≤ 3. In the other direction, x₃ is joined in H to x₂ and x₄, and these two are not joined in H. So x₂, x₄ and x₃ induce in G one edge and an isolated vertex. By Lemma 3.6 of the paper they form an OS-set, and OS(G) ≥ 3. (The program also computes 3 from the definition.)

## 2. msr(G) is at most 4

By p. 413 of the paper, msr(G) is the least m for which there are ten vectors in $`\mathbb C^m`$ such that two of them are orthogonal exactly if they belong to an edge of H. The ten integer vectors in the README have this property for m = 4. This is a check of 45 products.

## 3. msr(G) is more than 3

Suppose there are ten vectors in $`\mathbb C^3`$ (or in a smaller space inside it) that are orthogonal exactly for the edges of H. We write u, w, xᵢ for the vectors too. The inner product ⟨a, b⟩ is linear in b and conjugate linear in a.

**Set-up.** No vector is 0, because each vertex has a vertex to which it is not joined in H. The vectors u and w are not parallel, because x₁ is orthogonal to u and not to w. And ⟨u, w⟩ ≠ 0, because uw is not an edge.

Let p be a unit vector orthogonal to u and to w. It is unique up to a factor. Choose unit vectors q and q′ with

```math
u^\perp=\mathrm{span}(p,q),\qquad w^\perp=\mathrm{span}(p,q'),\qquad p\perp q,\quad p\perp q' .
```

The vectors u, w, q, q′ all lie in the plane orthogonal to p. In this plane q is orthogonal to u, and q′ is orthogonal to w. So

```math
|\langle q,q'\rangle|=\frac{|\langle u,w\rangle|}{|u|\,|w|} .
```

Multiply q′ by a number of absolute value 1 so that c = ⟨q, q′⟩ is real and positive. Then **0 < c < 1,** because u and w are neither orthogonal nor parallel.

**Slopes.** The vectors x₁, x₂, x₅, x₆ lie in $`u^\perp`$ and x₃, x₄, x₇, x₈ lie in $`w^\perp`$.

- No xᵢ is a multiple of p, because p is orthogonal to both u and w, and xᵢ is orthogonal to only one of them.
- No xᵢ is a multiple of q or q′. Suppose, for example, that x₁ is a multiple of q. Then x₂ is in $`u^\perp`$ and orthogonal to q, so it is a multiple of p, which is impossible. The same argument works for the other pairs x₂x₁, x₃x₄, x₅x₆, x₇x₈ inside one plane.

So after multiplication with a factor we have, with numbers tᵢ ≠ 0,

```math
x_i=p+t_iq\ \ (i=1,2,5,6),\qquad x_i=p+t_iq'\ \ (i=3,4,7,8).
```

**Going round the cycle.** Let xᵢ and xᵢ₊₁ be neighbours on the cycle.

- If they lie in the same plane, 0 = ⟨xᵢ, xᵢ₊₁⟩ = 1 + $`\overline{t_i}\,t_{i+1}`$. So $`t_{i+1}=-1/\overline{t_i}`$.
- If they lie in different planes, 0 = 1 + $`c\,\overline{t_i}\,t_{i+1}`$. So $`t_{i+1}=-1/(c\,\overline{t_i})`$.

Along the cycle the two cases take turns: x₁x₂ same, x₂x₃ different, x₃x₄ same, x₄x₅ different, x₅x₆ same, x₆x₇ different, x₇x₈ same, x₈x₁ different. One step of each kind together sends t to

```math
-\frac{1}{c\cdot\overline{(-1/\bar t)}}=\frac tc .
```

After the eight steps we are back at x₁, and so $`t_1=t_1/c^4`$. As t₁ ≠ 0, this gives $`c^4=1`$ and c = 1. This contradicts c < 1. ∎

So msr(G) = 4, while H = $`\overline G`$ has no 4-cycle and OS(G) = 3. Conjectures 3.2 and 3.9 of the paper do not hold. The same proof works for real vectors, where the result is due to Arends (2009), with a numerical proof.
