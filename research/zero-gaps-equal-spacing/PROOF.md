# Equal spacing gives the smallest gap between the zeros of f′ − kf: the proof

This page belongs to [README.md](README.md), which has the question, the references and the status. No human expert has read it. The theorem is also proved in Lean 4, see [lean/](lean/). The program [check.py](check.py) tests the formulas.

## 1. The statement

Let f(x) = (x − a₁)⋯(x − aₙ) with real zeros a₁ < a₂ < … < aₙ, and let δ(f) be the smallest gap a_{j+1} − a_j. For real k let c_n(k) be the smallest gap between two zeros of g′ − kg, where g has the zeros 1, 2, …, n. We assume that f′ − kf has at least two zeros: n ≥ 2 if k ≠ 0, and n ≥ 3 if k = 0.

**Theorem.** Let d = δ(f). Then δ(f′ − kf) ≥ d · c_n(kd), with equality only if the zeros of f are equally spaced.

**Corollary.** c_n(k) < c_{n−1}(k) whenever both are defined.

If we replace f(x) by f(dx), then δ is divided by d and k becomes kd. So we may assume d = 1. We only use that all gaps of f are *at least* 1.

## 2. Neighbouring zeros

For x different from all a_i put G(x) = Σ 1/(x − a_i) = f′(x)/f(x). The zeros of f are simple, so no a_i is a zero of f′ − kf. Hence the zeros of f′ − kf are the solutions of G(x) = k. G decreases on every interval without a zero of f. It falls from +∞ to −∞ between two neighbouring zeros of f. So there is one solution between any two neighbouring zeros of f, and exactly one zero m of f between two neighbouring solutions b < b′. We call (b, b′) the *pair around m* and write r = b′ − b.

Write S = Σ 1/(b − a_i)² and T = Σ 1/(b − a_i)³, and S′, T′ for the same sums with b′ in place of b. (The accents of S′ and T′ do not mean derivatives.)

**Case n = 2.** Let the zeros be 0 and s, and k ≠ 0. Then f′ − kf = −kx² + (2 + ks)x − s, and r² = s² + 4/k². This grows with s, so it is smallest for s = 1, and only there. From now on n ≥ 3.

## 3. Moving one zero

**Lemma 1.** Let Z be a finite set of at least two real numbers and m in Z. Let b < m < b′, and let no other element of Z lie in [b, b′]. Form S, T, S′, T′ with the elements of Z. Then

T′/S′ − T/S < (b′ − b) √(S S′).

*Proof.* T′/S′ is a weighted mean of the numbers 1/(b′ − a) for a in Z, with the positive weights 1/(b′ − a)². The largest of these numbers is 1/(b′ − m), and it occurs only once. So T′/S′ < 1/(b′ − m). In the same way −T/S is a weighted mean of the numbers 1/(a − b), and −T/S < 1/(m − b). On the other side S > 1/(m − b)² and S′ > 1/(b′ − m)². Hence

T′/S′ − T/S < 1/(b′ − m) + 1/(m − b) = (b′ − b)/((b′ − m)(m − b)) < (b′ − b) √(S S′). ∎

Now fix k, fix m and all other zeros of f except one zero a, and let a move. It must stay outside [b, b′]. Then b, b′ and r are smooth functions of a, by the implicit function theorem, because G has the derivative −S < 0 at b.

**First derivative.** From Σ 1/(b − a_i) = k we get db/da = 1/((b − a)² S). This formula is in the proof of Walker's Lemma 1. So

dr/da = 1/((b′ − a)² S′) − 1/((b − a)² S).

Put θ(a) = ((a − b)/(a − b′))². Then dr/da is positive, zero or negative exactly as θ(a) is greater than, equal to or less than S′/S. (1)

θ is less than 1 and strictly decreasing for a < b. It is greater than 1 and strictly decreasing for a > b′. (2)

**Lemma 2.** Let n ≥ 3.

(a) If dr/da = 0 at some position of a, then the second derivative of r is negative there.

(b) Let Z be a set of at least two zeros with the pair (b, b′) around m in Z. If we add one more zero at a position a, then for a suitable sign and all large |a| the new pair around m has a smaller distance than b′ − b.

*Proof of (a).* Let S₀, T₀, S₀′, T₀′ be the sums over the other n − 1 ≥ 2 zeros. Let u = 1/(a − b) and p = db/da = u²/S. Here S = S₀ + u² and T₀ = T + u³. The derivatives with respect to a are

du/da = −u²(1 − p), dS/da = −2pT₀ − 2u³(1 − p),

so that

d²b/da² = [2u (du/da) S − u² dS/da]/S² = 2p [ −u(1 − p)² + p² T₀/u² ]. (3)

The same holds at b′ with u′ = 1/(a − b′). At a critical position p = p′. Then S₀/u² = S₀′/u′² = (1 − p)/p, so T₀/u² = ((1 − p)/p) T₀/S₀, and the same with accents. Further u′ − u = r u u′. Since u and u′ have the same sign, u u′ = (p/(1 − p)) √(S₀ S₀′). We insert this in the difference of the two formulas (3):

d²r/da² = 2p²(1 − p) [ T₀′/S₀′ − T₀/S₀ − r √(S₀ S₀′) ].

Here 0 < p < 1, and the bracket is negative by Lemma 1.

*Proof of (b).* Put w = 1/a. Then 1/(b − a) = −w/(1 − bw). The equation for the new b is G_Z(b) = k + w/(1 − bw), where G_Z is the sum over Z. This makes sense for all w near 0, and w = 0 gives the old pair. With S and T for the sums over Z, we get at w = 0

db/dw = −1/S, d²b/dw² = 2T/S³ − 2b/S,

and the same for b′. If S ≠ S′, then dr/dw = 1/S − 1/S′ is not zero, and r gets smaller for small w of one sign. If S = S′, then dr/dw = 0 and

d²r/dw² = (2/S) [ (T′ − T)/S² − r ] = (2/S²) [ T′/S′ − T/S − r √(S S′) ],

which is negative by Lemma 1. So r gets smaller for small w of both signs. ∎

In words: on the way of the zero a around the whole line, through infinity, r has no local minimum. A zero at infinity just means that the zero is missing.

## 4. A closest pair exists

Let R be the infimum of r over all f with n zeros, all gaps at least 1, and all pairs of neighbouring zeros of f′ − kf. Take a sequence of such f with pairs whose distances tend to R. We shift each f so that the zero between b and b′ is m = 0. For the other zeros a_i we have |a_i| ≥ 1, so the numbers 1/a_i lie in [−1, 1]. The numbers b and b′ stay bounded, because b < 0 < b′ and b′ − b tends to R. Going to a subsequence, we may assume that all 1/a_i, b and b′ converge. So each a_i tends to a finite limit, or |a_i| tends to infinity. Let Z be the set of the finite limits, together with 0.

The gaps in Z are at least 1. The limit of b is not in Z. Otherwise exactly one term of the sum G(b) = k would be unbounded, and the others stay bounded, because the gaps are at least 1. The same holds for b′. The terms of the zeros that go to infinity tend to 0. So the limits form the pair around 0 for the polynomial with the zeros Z, with the same k, and its distance is R. In particular Z has at least two elements, because 1/x = k does not have two solutions.

**No zero has gone to infinity.** Suppose Z has fewer than n elements. By Lemma 2(b) we can add a zero far away and get a pair with a distance below R. If zeros are still missing, we add them one by one, so far away that the distance changes as little as we like. The result has n zeros, all gaps at least 1, and a pair with a distance below R. This contradicts the choice of R. So Z has n elements, and R is attained.

## 5. At a closest pair all gaps are 1

Take any f with n zeros and gaps at least 1, and a pair (b, b′) around m with r = R. The reflection x → −x changes k to −k, exchanges b and b′, and exchanges S and S′. So we may assume S′/S ≥ 1. We use that no allowed move of one zero can make r smaller.

*Zeros to the left of b.* By (1) and (2) θ(a) < 1 ≤ S′/S, so r gets strictly smaller when such a zero moves to the right. The nearest one could move to the right if its distance to m were greater than 1. So it is m − 1. Then the next one is m − 2, and so on.

*Zeros to the right of b′.* Suppose there are any, and let a be the largest zero of f. It may always move to the right. If θ(a) < S′/S, then r gets smaller on this move. If θ(a) = S′/S, then dr/da = 0, and by Lemma 2(a) r has a strict local maximum, so it gets smaller again. Both are impossible. So θ(a) > S′/S. By (2) this holds for all zeros to the right of b′. So r gets strictly smaller when such a zero moves to the left. As before, the nearest one is m + 1, the next one m + 2, and so on.

Hence the zeros of f are equally spaced with gap 1. Up to a shift f is the polynomial g of Section 1, and R = c_n(k). This proves the theorem. ∎

**Proof of the corollary.** Take n − 1 equally spaced zeros and a closest pair, with the distance c_{n−1}(k). By Lemma 2(b) we can add a zero far away and get a smaller distance. By the theorem this distance is at least c_n(k). ∎

## 6. Remarks

**What was there already.** Walker's Lemma 1 has formula (1) and the use of the signs. It moves whole blocks of zeros and reaches this point: for a fixed number j of the pair, the smallest value belongs to equally spaced zeros, or to equally spaced zeros with one exception at the end of the row, and some zeros may be at infinity. The conjecture is the statement that the exceptions are not needed. This is what Lemma 2 gives, with Lemma 1 as the reason. The proof above does not use Walker's Lemma 1. It derives formula (1) again and moves one zero at a time.

**For a fixed pair the statement is false.** The theorem is about the smallest gap over all pairs. For the pair with a fixed number, equal spacing need not be the best. Walker gives the example with the zeros 1, 2, 3, 4 + t and k = −1: the first gap gets smaller when t grows. It is 3.296 for t = 0 and 2.803 for t = 50. In the proof above, a zero that goes to infinity on one side may come back on the other side, and then the number of the pair changes.

**Infinitely many zeros.** For entire functions of order 1 with real zeros, D. W. Farmer and R. C. Rhoades proved that the gaps of f′ + af lie between the smallest and the largest gap of f, with equality for A e^{Bz} cos(Cz + D) (their Theorem 2.3.1). So with infinitely many equally spaced zeros the factor is 1. For n zeros and k = 0, Walker states c_n(0) ≈ 1 + 4/(π²n) for large n.
