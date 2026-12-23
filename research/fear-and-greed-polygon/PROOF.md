# Proofs: the polygon of fear and greed values

## 1. The translation

Let n ≥ 3. Take one player in a game with n players and two actions, *defect* (φ) and *cooperate* (ψ). For a set x of other players let f(x) be the *loss* ℓ* of the paper when exactly the players in x cooperate and the remaining others defect:

f(x) = (payoff for defecting − payoff for cooperating) / A,

where A > 0 is the difference between the greatest and the least payoff of our player.

**Lemma 1.** The pairs of fear and greed in Definition 4 of the paper are exactly the pairs (f(x), f(y)) where x is a proper subset of y. Up to a positive factor, every function f that is not zero everywhere occurs.

*Proof.* Definition 4 splits the other players into a set K with fixed actions and a non-empty set J that acts as one. Let x be the set of the members of K who cooperate. If J defects, exactly the players in x cooperate, so the fear is f(x). If J cooperates, the greed is f(x ∪ J). So put y = x ∪ J. In the other direction, x ⊊ y determines J = y∖x and K, the rest.

Now let f be given, not zero everywhere. Take the payoffs f(x)/2 for defecting and −f(x)/2 for cooperating. Then A = max |f|, and the loss is f(x)/A. ∎

A positive factor does not change the number of corners. The polygon meant in the paper is the *convex hull*, the smallest convex polygon that contains all pairs. (A larger polygon can always be a triangle.) A *corner* is a point of the set where some linear form L(a, b) = αa + βb takes its greatest value on the set, and only there. If there are at least three corners, the number of sides is the number of corners. We call it the number of corners of f, and

**M(n) = the greatest number of corners for n players.**

The conjecture says M(n) ≤ 4(n − 2) for n > 2.

## 2. Five players: 16 corners

**Proposition 2.** M(5) ≥ 16.

*Proof.* Take f as in the table of [README.md](README.md). For each set x, all pairs (f(x), f(y)) lie on the vertical line a = f(x), between the lowest one and the highest one. So the hull is the hull of the points in the table. The 16 points

(−12, 0), (−11, −6), (−10, −8), (−7, −10), (−1, −12), (6, −12), (8, −11), (11, −8), (12, −6), (12, 1), (10, 7), (8, 10), (6, 11), (0, 12), (−7, 12), (−12, 7)

are among them. The steps from each one to the next, and back to the first, are

(1, −6), (1, −2), (3, −2), (6, −2), (7, 0), (2, 1), (3, 3), (1, 2), (0, 7), (−2, 6), (−2, 3), (−2, 1), (−6, 1), (−7, 0), (−5, −5), (0, −7).

The direction turns to the left every time, and once around in total. So these points are the corners of a convex polygon. The other points of the table lie inside or on the border. For the sets with only one pair, the point is (f(x), 0) with −12 < f(x) < 12, inside. The others are

| point | border of the polygon on this vertical line |
|---|---|
| (−11, 7) | top 8, on the side from (−12, 7) to (−7, 12) |
| (−10, 0) | from −8 to 9 |
| (−1, 12) | top 12 |
| (0, −12) | bottom −12 |
| (10, −8) | bottom −9, on the side from (8, −11) to (11, −8) |
| (11, 1) | top 4, on the side from (12, 1) to (10, 7) |

∎

## 3. All n ≥ 4: the lower bound

**Theorem 3.** M(n) ≥ 2^(n−2) + 4 for n ≥ 4.

*Proof.* **The function.** Fix one other player z. Let M be the set of the remaining n − 2 others. List the 2^(n−2) subsets of M so that larger sets come first. Give them, in this order, increasing angles θ_x with θ_M = 0° and θ_∅ = 90°. All angles are different, and

(1) if x ⊊ x′ then θ_x > θ_x′.

For x ⊆ M put

f(x) = −cos θ_x and f(x ∪ z) = 1 + sin θ_x.

For each x ⊆ M there is the pair

p_x = (f(x), f(x ∪ z)) = (−cos θ_x, 1 + sin θ_x).

**Each p_x is a corner.** Fix x, write θ = θ_x, and let L(a, b) = −a cos θ + b sin θ. Then

L(p_x) = cos² θ + sin θ + sin² θ = 1 + sin θ.

We show that L is smaller at every other pair. A pair belongs to two sets, the first a proper subset of the second. There are three kinds, with u, u′ ⊆ M.

*(a) The sets u ⊊ u′.* Since u ≠ M we have θ_u > 0°, so cos θ_u < 1. So

L = cos θ cos θ_u − sin θ cos θ_u′ ≤ cos θ_u < 1 ≤ 1 + sin θ.

*(b) The sets u and u′ ∪ z with u ⊆ u′.* By (1) we have θ_u′ ≤ θ_u, so sin θ_u′ ≤ sin θ_u. So

L = cos θ cos θ_u + sin θ + sin θ sin θ_u′ ≤ sin θ + cos(θ − θ_u) ≤ sin θ + 1.

Suppose that there is equality twice. The second one gives θ_u = θ, so u = x. The first one gives sin θ = 0 or θ_u′ = θ_u. If sin θ = 0, then x = M, and u′ = M because u ⊆ u′. Otherwise u′ = u. In both cases u = u′ = x, and the pair is p_x.

*(c) The sets u ∪ z and u′ ∪ z with u ⊊ u′.* Here u′ is not empty, so θ_u′ < 90° and sin θ_u′ < 1. So

L = −cos θ (1 + sin θ_u) + sin θ (1 + sin θ_u′).

If sin θ = 0, this is −(1 + sin θ_u) < 1. If sin θ > 0, it is less than 2 sin θ ≤ 1 + sin θ.

A set that contains z is not a subset of one without z, so there are no other pairs. The points p_x are all different. This gives 2^(n−2) corners.

**Four more corners.** The least value of f is −1, and f takes it only at M. So all pairs lie on or above the line b = −1. The pairs on it are (f(u), −1) with u ⊊ M. Their first coordinates −cos θ_u are all different, and there are 2^(n−2) − 1 ≥ 3 of them. So the hull meets this line in a segment, and its two ends are corners.

The greatest value of f is 2, and f takes it only at {z}. So all pairs lie on or to the left of the line a = 2. The pairs on it are (2, f(u ∪ z)) with u ≠ ∅, again 2^(n−2) − 1 ≥ 3 different ones. This gives two corners in the same way.

The first two have b = −1, the other two have a = 2 and b ≥ 1, and all p_x have a ≤ 0 and b ≥ 1. So all these corners are different. ∎

**Corollary 4.** The conjecture is false for every n ≥ 5.

*Proof.* For n = 5 this is Proposition 2, since 16 > 12. For n = 6 Theorem 3 gives 20 > 16. From n to n + 1 the number 2^(n−2) + 4 grows by 2^(n−2) ≥ 16, and 4(n − 2) grows by 4. ∎

## 4. The upper bound

**Theorem 5.** M(n) ≤ 2ⁿ − 2 for n ≥ 3.

*Proof.* The first coordinate of each pair is f(x) for a set x of others that is not the full set. There are 2^(n−1) − 1 such sets, so all pairs lie on at most 2^(n−1) − 1 vertical lines. A line contains at most two corners. ∎

*Remark.* The bound can be lowered a little. If x lacks only one player, then only one pair belongs to x. There are n − 1 such sets. So M(n) ≤ 2ⁿ − 2 − (n − 1) = 2ⁿ − n − 1. For n = 3 this is 4.

## 5. Three and four players

**Proposition 6.** M(3) = 4.

*Proof.* The five pairs are (f(∅), f({1})), (f(∅), f({2})), (f(∅), f({1, 2})), (f({1}), f({1, 2})), (f({2}), f({1, 2})). The first three lie on one vertical line, the last three on one horizontal line. Each line has at most two corners. The sample game of the paper has 4 corners. ∎

The upper bound 4 is stated in the paper.

**Proposition 7.** M(4) = 8.

*Proof.* Theorem 3 gives M(4) ≥ 8. The other direction is a finite computation.

*Step 1: we may take the 8 values of f different.* Let f have k corners. For each corner choose a form L that has its greatest value only there. If the values of f are changed by a small enough amount, then the greatest value of this L is only taken at points close to the old corner. A new corner lies among them: tilt L a little, so that its greatest value is taken at only one point. So there are k different new corners.

*Step 2: only the order matters.* Let p be a corner. It is the only greatest point for a form L = αa + βb. This stays true if α and β are changed a little, so we may take both different from 0. Let s = ±1 be the sign of α and t = ±1 the sign of β. Then there is no other pair q with s·a(q) ≥ s·a(p) and t·b(q) ≥ t·b(p). We say that p is *undominated* for the signs (s, t). Whether a pair is undominated depends only on the order of the 8 values.

*Step 3.* So M(4) is at most the greatest number of pairs that are undominated for at least one of the four choices of signs, over all 8! = 40320 orders. The program [check.py](check.py) goes through all of them, with whole numbers. The greatest number is 8. ∎

The same count for n = 3 gives 4 again.

## 6. When only the number of cooperators matters

**Proposition 8.** Suppose that the payoffs of our player depend only on the player's own action and on how many of the others cooperate. Then there are at most 2n − 3 ≤ 4(n − 2) corners. So the conjecture is true for such payoffs.

*Proof.* Here f(x) = h(k), where k is the number of players in x, and k runs from 0 to n − 1. The pairs are (h(i), h(j)) with i < j. They lie on the n − 1 vertical lines a = h(0), …, a = h(n − 2). Each line has at most two corners, and only one pair belongs to i = n − 2. This makes at most 2(n − 2) + 1 = 2n − 3 corners. And 4(n − 2) − (2n − 3) = 2n − 5 > 0 for n ≥ 3. ∎
