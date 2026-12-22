# Unproved conjectures

Here $`c`$ is the least number of ideal tetrahedra, $`V`$ the volume and $`v_3`$ the volume of the regular ideal tetrahedron. We call $`c\,v_3-V`$ the deficit.

## 1. The best constant

**Unproved.** Among connected orientable finite-volume cusped hyperbolic 3-manifolds with positive deficit, the infimum of the deficit is attained by the manifold with signature `kLvALAQkcffegijihjjqlpqcctgwlm`. This is o10_150682 in the ten-tetrahedron census of [Li](https://arxiv.org/abs/2512.02142).

**Evidence.** Our theorem places the infimum between 0.078 and the deficit of this manifold, which lies in (0.088166988190, 0.088166988191). Run `python gapcheck.py` and `python example.py`. A floating-point scan of the 212,641 orientable cusped census entries through ten tetrahedra suggested this candidate. A numerical comparison with Li's public files for 11 and 12 tetrahedra found nothing smaller: the smallest positive deficits there are about 0.14115 and 0.08987. These scans are motivation only. `example.py` checks the one manifold directly from its face pairing. We have no rigorous exclusion up to this value, even for all the census entries.

**What failed.** Charging all short edges, and treating five different tetrahedra around an edge of degree five, both stop at about 0.08793, slightly below this candidate. Weights on the two exceptional edges alone leave arrangements where both defects sit on the same tetrahedra. Closing up the edge of degree seven and following the unfinished edges of degree six removes them at 0.078. In our trial runs at 0.0799 instead of 0.078, partial complexes still met the local degree conditions after 23 further facet pairings, and the inequalities we had for closed edges were too weak. Such branches are not examples. The evidence that the candidate is best possible is limited, particularly for large triangulations.

A separate search by the referee, described in [audit-opus/AUDIT.md](audit-opus/AUDIT.md), finished at a value slightly above 0.0797. It is not part of our checked proof. It suggests that 0.078 can be improved.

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
