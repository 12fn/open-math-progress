SOUND WITH FIXES

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*

# Audit: unique equilibrium of the decentralized control game (first draft of the proof)

Source read in full where relevant: arXiv 2305.09002, pp. 2-8. Status of the result: **proved**. The author's proof is correct, but it rests on a theorem cited from memory. A shorter self-contained proof exists (below) and should replace it.

## 1. Fidelity: matches the paper

- Dynamics x' = Ax + u, u_i = -k_i x_i; k_i in the closed interval [0, Kbar_i], Kbar_i > 0 (p. 3). Assumption 1: A symmetric negative definite, so every gain profile in the box is stabilizing.
- Cost (4): J_i = E int (x_i^2 + rho_i u_i^2) dt, rho_i >= 0, E[x(0)x(0)^T] = I. No cross terms. Lemma 1 gives J_i = (1 + rho_i k_i^2)/2 * [(K-A)^{-1}]_ii. I re-derived it and compared it with the Lyapunov equation on 300 random games (relative error 3e-15).
- Nash equilibrium (p. 4): pure, each k_i* minimises J_i over its own closed interval. Same notion as in the proof. Players choose constant gains only; the theorem says nothing about dynamic or nonlinear feedback.
- Conjecture 1 (p. 7) quantifies over symmetric strictly diagonally dominant A with negative diagonal. That is contained in "symmetric negative definite". It covers all n and all rho_i >= 0. The paper proves n = 2 with rho = 0.

## 2. The author's proof, step by step

- Step 1 (rho_i = 0): correct. Fixing those players and passing to a principal block is legitimate.
- Step 2 (best response): correct. s_i > 0 because M stays positive definite at k_i = 0. J_i is strictly convex (their Lemma 2), so on a closed interval "satisfies the first-order (KKT) condition" and "best response" are the same thing, boundary included.
- Step 3 (Jacobian): correct. The diagonal is 1, the off-diagonal entry is D_i (M^{-1}_ij / M^{-1}_ii)^2, 0 < D_i < 1, and D E (E^{-1}D^{-1}(I-D) + H) has all principal minors positive.
- Step 4: the boundary argument is correct. The theorem "Jacobian a P-matrix on a rectangle implies P-function" is the right one (it needs a rectangle, and the box is one), but it was cited from memory and I did not look it up. **The replacement proof does not need it.**

## 3. Replacement proof (complete, elementary)

> **Theorem.** Let A be symmetric negative definite, rho_i >= 0, Kbar_i > 0. The game has exactly one pure Nash equilibrium. It is the unique minimiser of
> Phi(k) = sum_i log(1 + rho_i k_i^2) - log det(K - A)
> over the box B' = prod_i [0, b_i], where b_i = min(Kbar_i, rho_i^{-1/2}) and b_i = Kbar_i if rho_i = 0.
>
> **Proof.** By Cramer's rule [(K-A)^{-1}]_ii = det((K-A)_{-i}) / det(K-A), where (K-A)_{-i} drops row and column i and does not involve k_i. Hence
> log(2 J_i(k)) = Phi(k) + (a term that does not depend on k_i).
> So for fixed k_{-i}, minimising J_i over k_i is the same as minimising Phi over k_i.
>
> *Best responses lie in [0, b_i].* Write det(K-A) = det((K-A)_{-i}) (k_i + s_i). Here s_i does not depend on k_i, and s_i > 0 since K-A is positive definite also at k_i = 0. Then
> dPhi/dk_i = 2 rho_i k_i/(1 + rho_i k_i^2) - 1/(k_i + s_i),
> which has the sign of rho_i k_i^2 + 2 rho_i s_i k_i - 1. For rho_i > 0 this is positive when k_i >= rho_i^{-1/2}. So no best response exceeds rho_i^{-1/2}, and every Nash equilibrium lies in B'.
>
> *Phi is strictly convex on B'.* The map k -> K - A is affine and injective into the positive definite matrices, where -log det is strictly convex. And log(1 + rho t^2) has second derivative 2 rho (1 - rho t^2)/(1 + rho t^2)^2 >= 0 for rho t^2 <= 1.
>
> *Conclusion.* If k* is a Nash equilibrium, it lies in B' and minimises Phi in each coordinate separately. For a differentiable convex function on a box, the coordinatewise first-order conditions are the full first-order conditions, so k* is the global minimiser of Phi on B', which is unique. Conversely, let k* be that minimiser. Each k_i* minimises Phi(., k*_{-i}) over [0, b_i], and all best responses lie in [0, b_i], so k* is a Nash equilibrium. This proves existence as well. QED

This also shows that the game is an exact potential game after taking logarithms of the costs.

## 4. Required fixes

1. Replace steps 1-4 by the proof above, or look up and quote the P-function theorem with its exact hypotheses. Delete the "To check in review" paragraph.
2. The Scope paragraph is misleading. Rosen's condition (15) is **false** under strict diagonal dominance once penalties are allowed, although the paper says it "always holds". Replace the paragraph by:

> **Scope.** The paper reports from numerical tests that Rosen's condition (15), G(k) + G(k)^T positive definite, always holds when A is symmetric strictly diagonally dominant with negative diagonal. With nonzero penalties this is not so. Take n = 2, A = [[-2, 1], [1, -2]], (rho_1, rho_2) = (1000, 0), k = (5, 0). Then G = [[18008/2197, -14998/2197], [7/2197, 343/2197]] and det(G + G^T) = -200023105/4826809 < 0. By continuity the same holds for small rho_2 > 0 and k_2 > 0. The uniqueness conjecture is nevertheless true, but not by the route the paper suggests.

(Computed exactly from J_1, J_2 by symbolic differentiation; needs Kbar_1 >= 5.)

3. Title/wording: say "constant decentralized gains" so nobody reads this as uniqueness among all feedback laws.

## 5. Numerical tests (own code)

- 600 games, n = 2 to 5, half with an eigenvalue of A between -1e-4 and -1e-9, rho over six decades with some zeros, 12 starts each including both corners: one limit every time, spread at most 1.3e-14 of the box. 538 games had a player on the upper boundary. In the 300 well-conditioned games the limit was checked against the cost definition on a grid.
- 150 games, n = 2 to 4: solved the first-order system on every face pattern (this would also find unstable equilibria). Never more than one equilibrium. In two nearly singular games the root finder found none from its random starts; the equilibrium from the other method exists there.
- Log-potential identity: error 4e-15.

## 6. What the hypothesis does

Negative definiteness is used only for s_i > 0. For indefinite A, the paper's Remark 2 setting, uniqueness can fail on the full stabilizing set: A = [[-1, sqrt 2], [sqrt 2, -1]], rho = (10, 10) has numerically two equilibria, near (0.1812, 1.4552) and (1.4552, 0.1812). The set of stabilizing gains is not a box there. I found no such example when a full box is stabilizing (4000 random games), and I did not prove anything about that case.

## 7. Strength

Settles the conjecture in full and in greater generality. With the potential-function proof a specialist would call it **short and easy once the potential is seen**; the paper's authors evidently did not see it. Not deep. The false numerical claim about (15) is a second, independent point worth stating politely.

## Not checked

The P-function theorem in Gale-Nikaido / More-Rheinboldt (no longer needed); the PMLR version of the text; prior work beyond the novelty audit. A search for "potential game" together with this model should be added to that audit.
