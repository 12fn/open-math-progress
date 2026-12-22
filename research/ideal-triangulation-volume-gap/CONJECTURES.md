# Conjectures

Here $`c`$ is the least number of ideal tetrahedra, $`V`$ the volume and $`v_3`$ the volume of the regular ideal tetrahedron. We call $`c\,v_3-V`$ the deficit.

## 1. The best constant (now proved)

We conjectured here that, among connected orientable finite-volume cusped hyperbolic 3-manifolds with positive deficit, the smallest deficit is attained by the manifold with signature `kLvALAQkcffegijihjjqlpqcctgwlm`. This is o10_150682 in the ten-tetrahedron census of [Li](https://arxiv.org/abs/2512.02142).

**This is now proved** in [The sharp volume gap for ideal triangulations](../sharp-ideal-triangulation-gap/README.md). The smallest positive deficit is 0.0881669881908…, and no other orientable manifold attains it. The next orientable value is 0.0892245219296…. If nonorientable manifolds are allowed, the smallest positive deficit is 0.0868450484739…, attained by a single manifold with 17 tetrahedra. The proof is computer-assisted and AI-generated. It has been read by AI referees, but not by a human.

`python example.py` still checks the deficit of the ten-tetrahedron manifold directly from its face pairing.

## 2. Two sequences of one-cusped manifolds

**Unproved.** For every $`k\ge1`$ there is a pair of one-cusped orientable complete hyperbolic manifolds, continuing the pairs in `family.json`, with minimal triangulations by $`6k`$ positively oriented ideal tetrahedra that have one edge of degree five, one of degree seven and all others of degree six. Their deficits $`a_k<b_k`$ satisfy

```math
a_k<a_{k+1}<b_{k+1}<b_k,\qquad 25(b_{k+1}-a_{k+1})<b_k-a_k .
```

In particular the two sequences would approach the same limit.

**Evidence.** The entries below are lower endpoints of open intervals of width $`10^{-12}`$. `python example.py` checks the enclosures, the edge degrees, the strict nesting and the separation up to 30 tetrahedra.

| Index k | Tetrahedra | Lower deficit | Higher deficit |
|---:|---:|---:|---:|
| 1 | 6 | 0.098597503786 | 0.103767800897 |
| 2 | 12 | 0.101205986739 | 0.101379693491 |
| 3 | 18 | 0.101290525826 | 0.101296322766 |
| 4 | 24 | 0.101293332520 | 0.101293525966 |
| 5 | 30 | 0.101293426060 | 0.101293432515 |

The signatures have visibly repeated blocks, and the widths shrink by a factor of roughly 30 at each observed step. We found the pairs by extending partial circuits of degree six up to a size limit, which is only a way of finding examples. Neither that procedure nor the local inequalities give a recurrence for the shapes or uniform control of the volumes. We have no proof that the pairs continue.

We make no conjecture about the exact number of the remaining knot minima, or about uniqueness of minimal triangulations. That our simplification runs failed to improve an upper bound is little evidence for either.
