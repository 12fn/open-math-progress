# The Lean proof

[ConvexSlide.lean](ConvexSlide.lean) proves in Lean 4 with Mathlib the **three statements that A. G. Ramm conjectured** (`ramm`), and more: the upper bound is sharp for every b, and the fastest slides are given with their times.

No `sorry`, no `native_decide`. Axioms: `propext`, `Classical.choice`, `Quot.sound`.

## The statement

Whoever wants to know what is proved has to read the statements of the theorems below and the definitions `IsSlide`, `time`, `times`, `Θ` and `cycloid`. Everything else in the statements is from Mathlib.

| In Lean | Meaning |
|---|---|
| `IsSlide b y` | `y` is continuous and convex on [0, b], with y(0) = 1, y(b) = 0 and y ≥ 0 |
| `time b y` | The integral from 0 to b of √(1 + y′²)/√(1 − y). `deriv` is the derivative of Mathlib, which has the value 0 where there is no derivative. For a convex function there are at most countably many such places, so they do not matter |
| `times b` | The set of all times of slides with the base b |
| `Θ` | The inverse function of θ ↦ θ − sin θ |
| `cycloid θ` | The arc of the cycloid from (0, 1) to the ground with the angles 0 to θ, and then the ground |

The integral of Mathlib is 0 if a function is not integrable. This does not happen here: `IsSlide.time_aux` proves that the integral exists for every slide, and that it is the same as the integral with values in [0, ∞] (`ltime`), which has no such convention.

## The theorems

| Theorem | Statement |
|---|---|
| `ramm` | For slides with a continuous second derivative on (0, b): (1) time < 2 + b if b < 4/3; (2) the time is at most the time of the chord if b ≥ 4/3; (3) if b ≤ π/2, the arc of the cycloid is at least as fast; (4) if b > π/2, half an arch and then the ground is strictly faster |
| `IsSlide.time_le`, `isLUB_times` | The supremum of the times is max(2√(1 + b²), 2 + b), for all slides |
| `IsSlide.time_lt` | For b < 4/3 no slide reaches it |
| `isGreatest_chord` | For b ≥ 4/3 the chord reaches it, and its time is 2√(1 + b²) |
| `time_bent` | The time of the slide straight to (a, 0) and then along the ground |
| `IsSlide.lower` | Inequality (8) of the page |
| `isLeast_cycloid`, `exists_angle` | The fastest time for b = (θ − sin θ)/(1 − cos θ) is θ/sin(θ/2), and every b ≤ π/2 has such an angle |
| `isLeast_level` | For b ≥ π/2 the fastest time is b + π/2 |
| `IsSlide.lt_time_of_contDiffOn` | Part 5 of the theorem on the page |

## Where the proof differs from the page

* **It stays with the variable x.** The page changes to the depth h. In Lean `steep y x` is minus the right derivative of y at x, called p here. The places with p(x) < 1/l form an interval that ends at b (`flat_part`), and `R b y l` is the height at which it begins.
* **The average is an integral over l.** On the page the measure ν belongs to the function u = 1/p. In Lean this is the length measure of the numbers l > 0 with l < u. So no new measure is needed. The integral of `R` over all l is the length of the part of [0, b] that is not level (`lintegral_R`).
* **Jensen's inequality is a tangent line** (`G_tangent`, `pointwise`). The change of the order of integration is used two times (`lintegral_R`, `sloped_part`).
* **The inequality for the two-piece slides** is the same as on the page (`two_piece`, `G_mul_le`).
* **The fundamental theorem of calculus** is used with right derivatives (`ftc`), because a convex function may have corners.

## Not in the file

That the chord is the only slowest slide for b ≥ 4/3, that the fastest slide is unique, and that the angle θ is unique for each b. These three statements are proved by hand on the page.

## Check it yourself

```sh
FC=/path/to/project ./check.sh
```

`FC` is a Lean 4.33.1 project with a built Mathlib. The check takes less than a minute and ends with `LEAN CHECK PASSED`.
