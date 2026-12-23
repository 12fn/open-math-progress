# Details: circle partitions of the 6 × 6 grid

## 1. Words

The grid consists of the points (i, j) with 0 ≤ i, j ≤ 5, row first. A *restriction* is the set of all grid points on a proper circle (not a line). We look for six restrictions that are disjoint and together contain all 36 points.

Any single point is a restriction: take a very small circle through it. Any pair of points is a restriction too: there are infinitely many circles through two points, and only finitely many of them pass through a third grid point. A set of three or more points is a restriction only if it is the *full* set of grid points on the circle through three of them. There are 3,402 restrictions with at least three points: 2,780 with three, 547 with four, 24 with five, 36 with six and 15 with eight.

## 2. More than one partition

Letters stand for the circles, and each block is one row of the grid.

| | rows |
|---|---|
| A | abccba bdeedb ceffec ceffec bdeedb abccba |
| B | abcabc adcadc baaccb deeffd ebfebf edfedf |
| C | aabbcc aaddcc bdeedb bdffdb efddfe efbbfe |
| D | abccba bdeedb decced aeffea baeeab dbffbd |

A is the concentric partition, with centre (5/2, 5/2) and squared radii 25/2, 17/2, 13/2, 9/2, 5/2, 1/2.

**B by hand.** *Circle a* has centre (1/2, 3/2) and squared radius 5/2. In terms of (2i − 1, 2j − 3), two odd numbers, the equation is $`(2i-1)^2+(2j-3)^2=10`$. So the two squares are 1 and 9 in some order.

- 2i − 1 = ±1 and 2j − 3 = ±3: the points (0,0), (0,3), (1,0), (1,3).
- 2i − 1 = ±3 and 2j − 3 = ±1: i = 2 (i = −1 is outside), the points (2,1), (2,2).

*Circle b* has centre (2, 5/2) and squared radius 25/4, that is $`(2i-4)^2+(2j-5)^2=25`$. The first number is even and the second is odd, so the squares are 0 + 25 or 16 + 9.

- i = 2 and 2j − 5 = ±5: the points (2,0), (2,5).
- 2i − 4 = ±4 and 2j − 5 = ±3: the points (0,1), (0,4), (4,1), (4,4).

The circles c, e, f are the images of a under (i, j) → (i, 5 − j), (5 − i, j), (5 − i, 5 − j), and d is the image of b under (i, j) → (5 − i, j). The 36 points are all different. So B is a partition, and it is not A. **Hence the six-circle partition is not unique.**

For C and D the centres and radii are in [check.out](check.out) (numbers 16 and 12 in the list there).

## 3. The complete list (computer)

The number of partitions was found by two methods in [check.py](check.py). They share only the most basic helper functions.

**The circles.** *Method 1* takes every three points that are not on a line, and adds all points for which the determinant for "four points on one circle" is 0. *Method 2* computes the centre and the squared radius for every such triple as exact fractions and puts triples with the same circle together. Both give the same 3,402 sets.

**Search 1: by points.** Let R be the set of points not yet covered, and let k more sets be needed. Let t be the sum of the sizes of the k − 1 largest circles inside R (with 2 in place of a missing circle). Then no k − 1 disjoint sets inside R cover more than t points. So every one of the k sets has at least |R| − t points. The search takes one point p of R and tries all sets inside R that contain p and are large enough: circles, pairs and the single point. In every partition some set contains p, so nothing is lost. For p it takes a point that lies on the smallest number of such circles.

**Search 2: by size.** The sets of a partition can be put in a fixed order, circles with at least three points first, from the largest to the smallest, then pairs and single points. The search follows this order. If k sets are still needed, the next one is the largest of them, so it has at least |R|/k points. When no more circles are used, the rest is split into pairs and single points in all ways.

**Results.** Both searches give the same partitions.

| Grid | circles | partitions | up to symmetry | |
|---|---:|---:|---:|---|
| 5 × 5 | 4 | 0 | 0 | known (Dawson, Theorem 1.4) |
| 5 × 5 | 5 | 8 | 1 | known (Dawson, Theorem 1.1) |
| 6 × 5 | 5 | 2 | 1 | known (Dawson, Corollary 1.2) |
| 6 × 6 | 5 | 0 | 0 | known (Dawson, Corollary 1.3) |
| 6 × 6 | 6 | **45** | **18** | |

Two partitions count as the same up to symmetry if one of the 8 rotations and reflections of the square (4 for the 6 × 5 rectangle) turns one into the other.

## 4. The remark on large grids

Let S(x) be the number of positive integers up to x that are sums of two squares. Landau's theorem says $`S(x)\sim\lambda x/\sqrt{\ln x}`$. On p. 14 the paper uses S(2n²), which is about $`\sqrt2\lambda n^2/\sqrt{\ln n}`$, as an upper bound for the number of circles. The paper does not say which centre is meant. (For circles around a corner of the grid the bound is clear, since the squared distances are sums of two squares up to 2(n − 1)².) We now count circles around the centre of the n × n grid.

**n even.** A grid point has the distance (u/2, v/2) from the centre, with odd u and v between −(n − 1) and n − 1. Its squared distance is m/2 with

```math
m=\frac{u^2+v^2}2=\Bigl(\frac{u+v}2\Bigr)^2+\Bigl(\frac{u-v}2\Bigr)^2\le(n-1)^2 .
```

As $`u^2+v^2`$ leaves the remainder 2 when divided by 8, m is odd. So m is an odd sum of two squares, at most n². An integer k is a sum of two squares if and only if 2k is. So there are S(x/2) even sums of two squares up to x, and S(x) − S(x/2) odd ones, which is about S(x)/2. With x = n² the number of circles is at most about

```math
\frac12\,S(n^2)\sim\frac{\lambda n^2}{2\sqrt{2\ln n}}=\frac14\cdot\frac{\sqrt2\,\lambda n^2}{\sqrt{\ln n}} .
```

**n odd.** Now the squared distances are a² + b² with whole numbers a, b between −(n − 1)/2 and (n − 1)/2. They are 0 (the centre itself, a set with one point) or sums of two squares up to n²/2. So the number of sets is at most $`1+S(n^2/2)`$, which is again about $`\lambda n^2/(2\sqrt{2\ln n})`$. ∎

So the concentric partition itself is better by a factor of 4 than the estimate says. This is only a constant factor. It does not say whether other partitions need much fewer circles.
