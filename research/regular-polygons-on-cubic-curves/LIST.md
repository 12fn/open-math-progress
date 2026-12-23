# The complete list of cubics: proof of Theorem 2

This page belongs to [README.md](README.md) and uses its notation, the conditions (0) to (3) and Steps 1 to 4. Another AI session refereed it and found it right.

**Theorem 2.** The cubics with infinitely many regular n-gons, n ≥ 5, are exactly these:
- n ≥ 5: a circle and any line;
- n = 5 or 6: the three lines through the corners of one regular n-gon that are parallel to one of its sides;
- n = 5: an axis of a regular pentagon and two lines through the other four corners that meet on this axis: two sides (extended) or two diagonals;
- n = 6: the three long diagonals of a regular hexagon.

They do work: the polygon turns in the circle, slides along the parallel lines, or grows from the common point.

## Proof

Step 1 gives the circle with a line and the three long diagonals. For n ≥ 7 nothing else remains (Step 2). For n = 5 and 6 infinitely many centres are left. As in Steps 3 and 4 we turn the plane and scale F so that p = 1. Then those steps leave two cases: F depends on x only (end of Step 3, and Case B), or the centres lie on x = 0 and h = 0 there (Case A).

**F depends on x only.** After a shift F = (4/3)(x³ − ax + b), so q = 1 and h = F_ww = 2x. By (1), r² = 4a/3 − 4x². By (0), 5x³ − ax − b = 0 at the centre.
- n = 6: x = 0 by (2), so b = 0 and r² = 4a/3. The lines are x = 0 and x = ±r√3/2.
- n = 5: (2) gives r = 6|x|, so a = 30x² and b = −25x³ at the centre. Here x ≠ 0, because r > 0. Scale the plane, and turn it by 180° if x < 0, so that the centre is at x = 1. Then the lines are X³ − 30X − 25 = (X + 5)(X² − 5X − 5) = 0. By (2), z⁵ = −r⁵, so one corner lies on X = 1 − 6 = −5. The others have X = 1 + 6 cos 36° or X = 1 − 6 cos 72°, the roots of X² − 5X − 5.

In both cases the lines go through the corners and are parallel to a side.

**Case A.** From h = 2x we get F = x(αx² + βy² + δy + γ) with 3α + β = 4. So q = 1 − β, and on the line x = 0 we have ρ = −(βy² + δy + γ) and F_ww = −i(2βy + δ)/2.
- n = 6: F_ww = 0 gives β = δ = 0, the case before.
- n = 5: by (2), 9|F_ww|² = q²ρ at infinitely many y, hence for all y, because both sides are polynomials. Compare the coefficients. If β = 0, then δ = γ = 0 and ρ = 0, a contradiction. So β = −(1 − β)²/9, that is β² + 7β + 1 = 0. Shift y so that δ = 0; then γ = 0. So F = x(αx² + βy²), with α > 0 > β: three lines through 0. Here −β = φ^{±4}, where φ is the golden ratio. So r = φ^{±2}|y|. By (2), z⁵ = i r⁵ for y > 0, so one corner is on the axis x = 0, on the side away from 0. The other four are on the two other lines, two on each. For r = φ²|y| these are diagonals, at 54° to the axis; for r = φ^{−2}|y| they are sides, at 18°. ∎
