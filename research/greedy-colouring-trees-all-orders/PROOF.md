# The first two colour classes of trees: the proof

This page belongs to [README.md](README.md), which has the question, the references and the status. It proves E₂(T) ≥ (1 − e⁻²)n + 6e⁻² − 13/24 for all trees. The proof is computer-assisted. Sections 1 to 8 are the part by hand. Section 9 says exactly what the programs verify, and describes the data files. Section 10 is about rounding errors. The computed part rests on the programs in [rigorous/](rigorous/), which use interval arithmetic. [check.py](check.py) is a second, independent check in double precision.

Formulas are in plain text: `int_0^t` is an integral, `prod` a product, `e^-2` is 1/e², and D+ and D- (or I^+ and I^-) are the positive and the negative part.

## 1. Statement

The vertices of a tree T with n vertices arrive in a uniformly random order. Each takes the smallest colour that no earlier neighbour has. Q(T) is the expected number of vertices with colour 3 or more, E2(T) = n - Q(T), and

f(T) = e^-2 n - Q(T).

**Theorem.** For every tree T with n >= 2 vertices f(T) >= v0, where v0 = 6 e^-2 - 13/24 = 0.2703450... . So E2(T) >= (1 - e^-2) n + v0. Equality holds only for the spider with legs 1, 2, 2 (n = 6, Q = 13/24). There is no condition on the degrees.

For a single vertex f = e^-2 < v0; this tree is not included.

Idea. Cut off a lowest part S of T and replace it by smaller parts S'. We find weights p(S') >= 0 with sum 1 such that f(T) > sum p(S') f(T') for **every** possible rest of the tree. Then induction works. The rest R enters only through the law of two random times, and through its deeper levels, whose influence is bounded in Sections 4 and 5 for all degrees at once.

## 2. Messages and influence functions

Give each vertex an independent uniform arrival time in [0,1]. Let w be a neighbour of v and look only at the part of the tree on the side of w (the *branch* of w). a(t), b(t) are the probabilities that w arrives before t and gets colour 1, colour 2, in this branch alone. (a,b) is the *message* of the branch.

Let a vertex have the branches 1, ..., m with messages (a\_i,b\_i). They are independent. Write

X = prod(1-a\_i), Y = prod(1-b\_i), Z = prod(1-a\_i-b\_i), W = Y - Z, U = X - Z, V = 1 - X - Y + Z,

and X\_{-i}, W\_{-i}, ... for the same products without the branch i. At time t the probability is X that colour 1 is absent among the branches, W that 1 is present and 2 is absent, U that 2 is present and 1 is absent, V that both are present, Z that both are absent. A vertex that arrives at time t gets colour 1, 2, at least 3 with probability X, W, V. So the message of the vertex to its parent satisfies a' = X, b' = W (all other branches in the products), a(0) = b(0) = 0.

**Influence functions.** For a branch B with root w and child branches 1, ..., m define functions on [0,1], from the leaves upwards, by

I\_B(t) = int\_t^1 [ W - sum\_j W\_{-j} I\_B^j ] ds,
I\_A(t) = int\_t^1 [ U - sum\_j X\_{-j} I\_A^j + sum\_j Z\_{-j} I\_B^j ] ds.

(For a leaf both are 0.)

**Lemma 1.** Let the parent of w arrive with colour 1 at rate alpha(t) and with colour 2 at rate beta(t), as seen from w. Then e^-2 |B| minus the expected number of vertices of B with colour at least 3 equals f(B) - int\_0^1 (I\_A alpha + I\_B beta) dt. Here f(B) is the value of the branch as a tree of its own.

*Proof.* Put A = int\_0 alpha and D = int\_0 beta. At w the products become (1-A)X, (1-D)Y, (1-A-D)Z, so the probability of colour >= 3 at w grows by int (A U + D W). The rates that w sends to its child j change from X\_{-j} and W\_{-j} = Y\_{-j} - Z\_{-j} by -A X\_{-j} and by -D Y\_{-j} + (A+D) Z\_{-j} = -D W\_{-j} + A Z\_{-j}. By induction the value of the child branch j changes by int ( I\_A^j A X\_{-j} + I\_B^j (D W\_{-j} - A Z\_{-j}) ). The sum of all changes is -int (A d\_A + D d\_B), where d\_A and d\_B are the two integrands in the definition of I\_A and I\_B. Integration by parts gives the claim. ∎

## 3. The value of a tree seen from one vertex

Let u be a vertex. Split its branches into a known multiset K and the *rest* O (branches of any size and in any number, perhaps none). For the rest let tau1, tau2 be the first times at which colour 1, colour 2 is present among the branches of O (infinite if never; only the values up to 1 matter). Then X\_O(t) = P(tau1 > t), Y\_O(t) = P(tau2 > t), Z\_O(t) = P(min(tau1,tau2) > t), exactly.

**Lemma 2.** f(T) = e^-2 + sum\_{i in O} f(i) + E v\_K(tau1, tau2) - int\_0^1 ( X\_K P\_X + Y\_K P\_Y + W\_K P\_W ) dt, where

v\_K(x,y) = -1 + sum\_{a in K} f(a) + int\_0^x (X\_K - sum\_a I\_A^a X\_{K-a}) + int\_0^y (Y\_K - sum\_a I\_B^a Y\_{K-a}) - int\_0^{min(x,y)} (Z\_K - sum\_a I\_B^a Z\_{K-a}),

P\_X = sum\_{i in O} X\_{O-i} I\_A^i, P\_Y = sum\_{i in O} W\_{O-i} I\_B^i, P\_W = sum\_{i in O} Z\_{O-i} I\_B^i.

*Proof.* f(T) = e^-2 - int V + the values of all branches in the sense of Lemma 1. For a branch a in K the rates are X\_{K-a} X\_O and Y\_{K-a} Y\_O - Z\_{K-a} Z\_O. For i in O they are X\_K X\_{O-i} and Y\_K Y\_{O-i} - Z\_K Z\_{O-i} = Y\_K W\_{O-i} + W\_K Z\_{O-i}. Insert X\_O = P(tau1 > t) and so on. ∎

**Consequence.** Let K be replaced by multisets K' with weights p(K') (sum 1), the rest unchanged, and call the new trees T'. Put D\_X = X\_K - sum p X\_{K'}, and in the same way D\_Y, D\_W. Then

(1) f(T) - sum p f(T') = E[ (v\_K - sum p v\_{K'})(tau1,tau2) ] - int\_0^1 ( D\_X P\_X + D\_Y P\_Y + D\_W P\_W ) dt.

The bracket is an explicit function of two numbers x, y in [0,1]. It remains to bound P\_X, P\_Y, P\_W by functions of the state of the rest.

## 4. One inequality for many branches

For theta > 0 and eta > 0 let g = log(1+eta)/eta (so g <= 1) and

psi(theta,eta) = max( 0, sup over x >= 0 of x - theta((1+eta)^(x/eta) - 1) ) = (log(1/(theta g)) - 1)/g + theta if theta g < 1, and 0 otherwise. Put lambda = psi - theta.

psi decreases in theta and increases in eta, because (1+eta)^(1/eta) decreases in eta.

**Lemma 3.** Let 0 <= r < s < 1, eta = (s-r)/(1-s), theta > 0. For any finite set of independent branches with first times tau1, tau2:

(a) sum\_i (a\_i(s) - a\_i(r)) X\_{-i}(s) <= theta P(tau1 > r) + lambda P(tau1 > s).
(b) sum\_i (T\_i(s) - T\_i(r)) Z\_{-i}(s) <= theta P(min > r) + lambda P(min > s), where T\_i = a\_i + b\_i; the same holds with b\_i in place of T\_i on the left.
(c) sum\_i (b\_i(s) - b\_i(r)) W\_{-i}(s) <= theta P(tau1 <= s, tau2 > r) + lambda P(tau1 <= s, tau2 > s).

*Proof.* (a) Put y\_i = (a\_i(s)-a\_i(r))/(1-a\_i(s)). As a\_i' <= 1 and a\_i(s) <= s, 0 <= y\_i <= eta. The left side is X(s) sum y\_i, and P(tau1 > r) = X(r) = X(s) prod(1+y\_i). As log(1+y)/y decreases, prod(1+y\_i) >= (1+eta)^(x/eta) with x = sum y\_i. So the left side is at most X(s)[ theta (prod(1+y\_i) - 1) + psi ]. (b) is the same with 1 - T\_i; here T\_i' = 1 - V\_i <= 1, where V\_i belongs to the root of branch i, and T\_i(s) <= s. (c) The left side is the probability of the event: exactly one branch gets colour 2 in (r,s], no other branch has colour 2 at time s, and some other branch has colour 1 at time s. Condition on the set M of the branches with colour 1 at time s; M is not empty. The other branches stay independent. For branch l outside M let y\_l be the conditional probability of colour 2 in (r,s] divided by that of 'neither colour until s'. Then y\_l = (b\_l(s)-b\_l(r))/(1-T\_l(s)) <= eta. The conditional probabilities of the event, of 'no 2 until s' and of 'no 2 until r' are in the ratio sum y\_l : 1 : prod(1+y\_l). Use the same inequality and sum over M. ∎

**Lemma 4.** W(t)/t does not increase, and P(tau1 <= s, tau2 > r) <= (s/r) W(r) for r < s.

*Proof.* a\_i' = X\_i does not increase, so a\_i is concave and a\_i(r) >= (r/s) a\_i(s). The function h(q) = prod(1-b\_i(r)) - prod(1-b\_i(r)-q a\_i(s)) is concave for q in [0,1] (a product of nonnegative decreasing affine functions is convex) and h(0) = 0. So W(r) >= h(r/s) >= (r/s) h(1), and h(1) = P(no colour 2 until r, colour 1 at s). This is the second claim. As P(tau1 <= s, tau2 > r) >= W(s), the first follows. ∎

## 5. Bounds for the influence functions, for all degrees

Write I^+ = max(I,0), I^- = max(-I,0). All kernels below are averages: int\_0^t (x/t)^k h'(x) dx = int\_0^t (k r^{k-1}/t^k)(h(t)-h(r)) dr.

**Proposition 5.** Let c+-\_k, d+-\_k, e+-\_k be positive continuous functions on (0,1) (k in finite sets) that are differentiable except at finitely many points and satisfy the differential inequalities (C), (D), (E) below at all other points. Then for every branch, with W, X, V formed from the branches at its root, and all t in (0,1)

I\_B^{+-}(t) <= c+-\_k(t) int\_0^t (x/t)^k W dx, I\_A^{+-}(t) <= d+-\_k(t) int\_0^t (x/t)^k X dx, I\_B^{+-}(t) <= e+-\_k(t) int\_0^t (x/t)^k (1-V) dx.

Notation: q' is the derivative, w = -t c'(t) (or -t d', -t e'), Psi\_{k,p}(v,t) = int\_0^1 k z^{k-1} psi( v z^p, t(1-z)/(1-t) ) dz. The upper sign goes with +1 and with the opposite sign on the right.

(C) for some m <= k+2: (w - 2 c+-\_k)/(k+2) >= +-1 + c-+\_m Psi\_{m,k+2-m}( (k c+-\_k + w)/(m c-+\_m), t ).

(E) w >= e+-\_k, and for some m <= k+1: (w - e+-\_k)/(k+1) >= +-1 + c-+\_m Psi\_{m,k+1-m}( (k e+-\_k + w)/(m c-+\_m), t ).

(D) for some m <= k+1, some z in (0,1) and some function E = e+-\_l or c+-\_l with l <= k+1, with S = k d+-\_k + w, P1 = d-+\_m Psi\_{m,k+1-m}( z S/(m d-+\_m), t ), P2 = E Psi\_{l,k+1-l}( (1-z) S/(l E), t ):
(w - d+-\_k)/(k+1) >= P1 + P2 and (w - d+-\_k)/(k+1) >= +-1 + P1 + (1-z) S/(k+1).

*Proof.* Induction on the height of the branch. For a leaf the influence functions are 0. Let the child branches satisfy the bounds. Consider (C) with the sign +. Put beta(t) = int\_0^t (x/t)^k W dx. We show -(c beta)' >= -(I\_B)' on (0,1). Then c beta - I\_B decreases. As c beta >= 0 and I\_B(1) = 0, its limit at t = 1 is at least 0. So it is >= 0 before.

As beta' = W - k beta/t, the left side is -(c beta)' = (w + k c) beta/t - c W. The right side is W - sum\_j W\_{-j} I\_B^j <= W + c^-\_m(t) sum\_j W\_{-j}(t) int\_0^t (m r^{m-1}/t^m)(b\_j(t)-b\_j(r)) dr. Put r = z t and p = k+2-m, and use Lemma 3 (c) with theta = v z^p. By Lemma 4, P(tau1 <= t, tau2 > z t) <= W(z t)/z. So the sum is at most

int\_0^1 m z^{m-1} [ v z^{p-1} W(z t) + (psi - v z^p) W(t) ] dz = m v beta/t + ( Psi\_{m,p}(v,t) - m v/(k+2) ) W(t).

Take v = (k c + w)/(m c^-\_m). Then the terms with beta cancel exactly. What is left is -c >= 1 + c^-\_m Psi - (k c + w)/(k+2), times W(t). This is (C). For the sign - replace W by -W in the first term.

(E) Here the weight function is 1 - V(x) = P(x < max(tau1,tau2)). All terms are linear in the law of (tau1,tau2), so it is enough to look at fixed values of tau1 and tau2. For tau1 > t the right side is 0 and w >= e suffices. For tau1 <= t the right side of Lemma 3 (c) depends on tau2 only; tau2 <= t gives the choice of v, tau2 > t gives (E).

(D) is done in the same way, with X(x) = P(x < tau1). Lemma 3 (a) for the terms with I\_A^j and (b) for those with I\_B^j (in the form with T\_j or with b\_j). For tau1 <= t the shares z and 1-z of S = k d + w bound the two sums. For tau1 > t: if tau2 > t, then U = 0 and both averages of psi occur; if tau2 <= t, then U = 1 and the second sum is at most (1-z) S/(k+1). ∎

**The functions used.** k in {2,3,5,8,14} for c, {1,2} for d, {1,2,4,7} for e. They are given in [constants.json](constants.json): kappa(1-t) for t > 0.9999, power functions C (t\_n/t)^g on 183 cells down to t = 0.002, and a common exponent gamma = 2.3201 for t < 0.002. All of them decrease in t: the smallest exponent g is 1.96. This is used below, and the programs test it. On a cell every quotient of two of the functions is a power function, so its extreme values are at the ends; Psi increases in t and decreases in v; 1/c is monotone. So each inequality is reduced to one comparison per cell (part 1 of the programs). For t < 0.002 all quotients are constant, Psi increases with t, and the terms +-1 divided by c only lose weight, so the comparison at t = 0.002 (without the helpful -1) covers all smaller t. For t = 1 - eps > 0.9999 one uses psi(theta z^p, .) <= p log(z*/z)/g for z < z* = (theta g)^{-1/p}, which gives Psi <= (p/(m g)) (v g)^{-m/p} if v g >= 1; with g >= eps log(1/eps)/(1-eps) every term is monotone in eps, and the comparison at eps = 10^-4 covers all of them.

As an example, at t = 1/2: c+\_3 = 7.9, c-\_3 = 4.5, d+\_1 = 3.2, d-\_1 = 1.8, e+\_1 = 2.1, e-\_1 = 1.2.

**Corollary 6.** Let theta > 0 and define A\_{k,theta}(q,s) = theta (q/s)^k for q <= s, and = int\_0^1 k z^{k-1} psi(theta, s(1-z)/(1-s)) dz for q > s. Then, with the state (tau1,tau2) of the rest,

P\_X^{+-}(s) <= d+-\_k(s) E A(tau1,s), P\_Y^{+-}(s) <= c+-\_k(s) E[ A(tau2,s) 1(tau1 <= s) ], P\_W^{+-}(s) <= e+-\_k(s) E A(min(tau1,tau2),s), and the last one also with c+-\_k in place of e+-\_k,

for every k and theta, and for every convex combination of these choices, which may depend on s. (The programs use only theta <= 1.)

*Proof.* Proposition 5 for each branch of the rest, the average form of the kernel, and Lemma 3 with constant theta. ∎

So by (1): **a rule K -> (K',p) holds with margin mu for every rest, if for all x, y in [0,1]**

(2) (v\_K - sum p v\_{K'})(x,y) - int\_0^1 [ D\_X^+ d^+ A(x,s) + D\_X^- d^- A(x,s) + (D\_Y^+ c^+ + D\_Y^- c^-) A(y,s) 1(x <= s) + (D\_W^+ e^+ + D\_W^- e^-) A(min(x,y),s) ] ds >= mu,

with the chosen k, theta in each term. (Times tau > 1 count as 1.) If D\_X, D\_Y or D\_W changes its sign, the positive part goes with the '+' functions and the negative part with the '-' functions. Neither family is everywhere the larger one. So if only a bound for |D| is known, the larger of the two weights must be taken at every point s, and not the larger one of the two integrals. The integral converges at 0 if D\_X, D\_Y, D\_W = O(s^2), because gamma < 3. As a\_i'(0) = 1 and b\_i'(0) = 0, this holds if sum p |K'| = |K|. All rules below have this property.

## 6. The induction

Trees are rooted when this is convenient. p\_j is the path with j vertices, hanging at one end; (j,e) is the branch that starts with j vertices of degree 2 and then has the rooted tree e. [x y ...] is a root with the branches x, y, ... .

**Exceptional trees.** The set E consists of 15 rooted trees:

[1 1], [1 2], [2 2], [1 1 2], [1 2 2], [2 2 2], [1 2 2 2], [1 1 2 2], [1 1 2 2 2], [1 2 2 2 2], [2 2 2 2], [1 1 2 2 2 2] (numbers are paths), and [[1 2] 1], [(2,[1 2]) 2], [(2,[1 2]) 1].

E is closed: the part below any vertex with at least two children in a member of E is in E.

An **arm** is p\_j (j >= 1) or (j,e) (j >= 0, e in E). A **standard arm** has j <= 8 for paths and j <= 7 for (j,e). There are 8 + 15 · 8 = 128 standard arms.

**Order.** Fix a leaf rho of T as the root. rank(T) = (number of leaves, number of vertices w with at least two children such that the part below w is not in E, number of vertices), ordered lexicographically.

**Lemma 7 (where a rule applies).** Let T not be a path and not a path attached to the root of a member of E. Then there is a vertex w with at least two children such that the part S below w is not in E and all branches of S at w are arms.

*Proof.* Let w0 be the vertex with at least two children that is nearest to rho. If the part below w0 were in E, then T would be a path attached to a member of E. So some such part is not in E; take a lowest one. ∎

Three kinds of rules are used at such a w. Each replaces a part of S, does not touch the rest of the tree, gives trees T' with at least 2 vertices and smaller rank, and has a margin mu >= 0.0002 in the sense of (2).

* **Pair rule.** K = {a,b} are two arms at w; the rest consists of all other branches at w, including the one towards rho. K' are multisets of arms with sum p |K'| = 2. Either K' has fewer leaves than K, or the same number of leaves and fewer vertices.
* **Root rule.** K = {S} at the parent u of w (the rest may be empty; then tau1, tau2 are infinite, the point x = y = 1 of (2)). K' = {S'}. Either S' has fewer leaves, or the same number and S' is an arm (j,e), or the same number, and S' has fewer vertices and exactly one vertex with at least two children such that the part below it is not in E.
* **Deletion rule.** The root rule with one S', namely S without one of its arms, weight 1.

In all cases rank(T') < rank(T): the vertices between w and rho were counted in the second entry of the rank before (E is closed), so this entry cannot grow. The three entries are natural numbers, so the order has no infinite descent.

**Proposition 8.** For every S not in E whose branches at the root are arms, one of the rules applies with margin at least 0.0002, up to the change for non-standard arms described in Section 8.

*Proof of the theorem from Proposition 8.* Induction on the rank. For paths and for paths attached to a member of E see Section 8; there f >= v0, with equality only for the spider 1, 2, 2. For any other T there are weights p with f(T) > sum p(T') f(T'), and f(T') >= v0 by induction. So f(T) > v0. ∎

## 7. Proof of Proposition 8 for standard arms

**Pairs.** There are 128 · 129/2 = 8256 pairs of standard arms. For 8176 of them a pair rule is listed in [certificate.json](certificate.json); it works for any rest, so also for any number of further arms. The other 80 pairs are called *open*. So let from now on every two branches of S at its root form an open pair. The open pairs contain 23 types of arms; no open pair consists of two arms with j >= J-1 (the two longest standard lengths).

**Many leaves.** Let S have at least 11 leaves p\_1 at its root, and let S' be S without one leaf. Let X' , Y', Z' be the products over the arms of S'. The value changes as follows when the leaf is added to S' (w is the root of S, u its parent).
 - the new leaf itself: + e^-2;
 - loss at w: at most int s X' ds;
 - the other arms i at w: their rates change by -s X'\_{-i} (colour 1) and by + s Z'\_{-i} (colour 2), so by Lemma 1 the loss is at most int s sum\_i (I\_A^{i,-} X'\_{-i} + I\_B^{i,+} Z'\_{-i}) ds;
 - loss at u: the probability of colour 1 at w goes down, which can only help; that of colour 2 goes up by at most int s Z', so the loss is at most int (1-s) s X' ds;
 - the rest at u: the penalties of (2) with |D\_X|, |D\_Y|, |D\_W| <= int\_0^s x X' dx. Here D\_X >= 0 and D\_W <= 0, because D\_X = -D\_W is the decrease of the probability that w has colour 1. The sign of D\_Y is not used, so the larger constant is taken at every point.
Here X' <= (1-s)^10 prod(1-a\_i) over the other arms, and sum\_i J\_i prod\_{l != i}(1-a\_l) <= max\_i( J\_i/(a\_i(1-a\_i)) ) max\_{x>=0} x e^{-x} with J\_i = I\_A^{i,-} + I\_B^{i,+}. So the estimate holds for every number of other arms. The margin is at least 0.043 (rigorous/) and at least 0.0070 with the cruder bounds of check.py.

**Many other arms.** Let S have n arms that are not leaves, all from a set Sigma of types, and any number of leaves. Delete one arm c in Sigma that is not a leaf. In the same way the gain is at least
f(c) - int (I\_A^{c,+} X' + I\_B^{c,+} Y') - int (a\_c X' + b\_c Y') - int (1-s) a\_c X' - int [ a\_c sum\_i J\_i X'\_{-i} + b\_c sum\_i I\_B^{i,-} Y'\_{-i} ] - penalties,
with the same signs of D\_X and D\_W as before, X' <= (1 - min a\_i)^{n-1}, Y' <= (1 - min b\_i)^{n-1}, |D\_X|, |D\_W| <= int a\_c X', |D\_Y| <= int max(a\_c X', b\_c Y'), and the sums bounded by max(J\_i/(a\_i(1-a\_i))) sup{ x e^{-x} : x >= (n-1) min a\_i } and the same with b. All these bounds decrease in n. For each of the possible sets Sigma (sets of types that pairwise form open pairs) the program finds a number n(Sigma) such that some c gives a margin >= 0.0002 for n = n(Sigma), and so for all larger n. (A type that does not form an open pair with itself occurs at most once.) There are 195 sets Sigma. The programs in rigorous/ find n(Sigma) between 2 and 16 and write the table to nsigma.txt. check.py has cruder bounds and finds numbers between 6 and 18; they are in [thresholds.txt](thresholds.txt).

**The finite list.** There remain the S with at most 10 leaves and with fewer than n(Sigma) other arms at the root, all pairs open. The programs go through all of them. These are 189,279 multisets with the numbers n(Sigma) of rigorous/ and 373,141 with those of check.py. For each of them one of the deletion rules, or a root rule from the certificate, has margin >= 0.0002. The certificate has 660 root rules. check.py uses all of them; rigorous/ needs only 184, because it finds a deletion rule for the others.

## 8. Long arms, and the base trees

**Long arms.** Let x\_j be the branch p\_j or (j,e), and let (a,b), I\_A, I\_B, f be its functions. Let i, i+1 be the two longest standard lengths: 7, 8 for paths, and 6, 7 for (j,e). We compare the trees T\_j, T\_i, T\_{i+1} that have x\_j, x\_i, x\_{i+1} at the same place and are equal otherwise.

Claim: for every j > i+1 there is a q **in [0,1]** with f(T\_j) >= q f(T\_i) + (1-q) f(T\_{i+1}) - eps, where 2 eps < 0.0002.

For j <= 30 this is checked by computer as a rule of the form (2) with K = {x\_j}, K' = {x\_i} or {x\_{i+1}}, and the margin -eps. The programs in rigorous/ find eps = 0.0000122. (check.py does this for the first seven values of j, with q in [0,0.3] and cruder bounds: eps <= 0.0000675. For the larger j it uses the next estimate from m = 14 on; the program computes at most 1.1 * 10^-7 for it, penalties included.)

*The remaining j.* With one child, X = 1 - a, W = a, U = b and V = 0. So one more vertex on the thread changes the functions by

a\_new = t - int\_0^t a, b\_new = int\_0^t a, I\_B,new = int\_t^1 a, I\_A,new = int\_t^1 (b - I\_A + I\_B), f\_new = e^-2 + f - int\_0^1 I\_A dt.

These maps have the fixed point a = 1 - e^-t, b = t - 1 + e^-t, I\_B = 1 - t + e^-1 - e^-t. There b + I\_B = e^-1, so I\_A' = I\_A - e^-1 with I\_A(1) = 0, that is I\_A = e^-1 (1 - e^(t-1)), and int\_0^1 I\_A = e^-2. So at the fixed point f\_new = f.
Let A\_m, B\_m, G\_m, H\_m be the differences of a, b, I\_A, I\_B from the fixed point after m steps. Then |A\_0| <= 1, and by induction |A\_m| <= t^m/m!, |B\_m| <= t^m/m! and |H\_m| <= 1/m! for m >= 1. Next, G\_{m+1} = int\_t^1 (B\_m + H\_m - G\_m), and B\_m + H\_m = int\_0^1 A\_{m-1} is a constant of size at most 1/m!. A constant that enters at step i+1 gives at step m a term of size at most (1-t)^(m-i)/(i! (m-i)!). So |G\_m| <= (2^m + C)/m! with C = max|G\_0| + max|B\_0 + H\_0| < 10. (I\_A is integrated from the right and a from the left. This is the reason for 2^m.)
The step from m to m+1 changes f by -int G\_m. So all changes of f after step m together are at most the sum of (2^(i+1) + C)/(i+1)! over i >= m. Hence |delta f| + int (|delta I\_A| + |delta I\_B| + |delta a| + |delta b|) is less than 10^-7 for all changes after m = 14, and less than 10^-20 after m = 30. (The penalties belong to delta a and delta b only. These are at most 2 t^m/m!, so the penalties are far smaller.) So the claim holds for all j.

If S has one long arm, replace it by x\_i and x\_{i+1}. If S has two or more, take two of them as the pair K of a pair rule and replace both; the others stay in the rest, which may be anything. By the remark on open pairs, a pair of the two longest standard arms always has a pair rule. The at most four shorter trees have rules with margin 0.0002, and 0.0002 > 2 eps. The shorter trees have smaller rank than T, and so have their T'.

**Base trees.** Paths: f(p\_2) = 2e^-2 = v0 + 0.000325..., and f(p\_n) > v0 + 0.0209 for 3 <= n <= 30. Path with j >= 1 vertices attached to the root of e in E, j <= 30: two of these trees, j = 1 with [2 2] and j = 2 with [1 2], are the spider 1, 2, 2. It has f = v0 exactly, because Q = 13/24: over all 720 orders, 390 vertices get a colour >= 3. All others are at least v0 + 0.0074. For larger lengths use the claim on long arms with an empty rest: f(T\_j) is at least the smaller one of f(T\_i) and f(T\_{i+1}), minus eps, and this is larger than v0.

**Compared with the path.** Write P\_n for the path with n vertices. For every tree T with n vertices, E2(P\_n) - E2(T) = f(P\_n) - f(T) <= f(P\_n) - v0.

*Upper bound.* For n <= 5 no tree is below the path ([sister page](../greedy-colouring-trees/README.md)). The exact values of f(P\_n) - v0 are 1/18 = 0.0556 for n = 6 and e^-2 - 3/40 = 0.06034 for n = 7. For 8 <= n <= 15 the largest one is 0.05945 (n = 9), and for n = 15 it is 0.0594080. After that, all changes together are less than 10^-7, by the estimate above with m = 14. So no tree is below the path by more than 0.0604, and for n >= 8 by no more than 0.0595.

*The limit.* The path p\_i has the message (a\_i,b\_i) with b\_i = t - a\_i for i >= 1; put a\_0 = b\_0 = 0. A vertex of a path with i vertices on one side and j on the other has a colour >= 3 with probability int\_0^1 (a\_i b\_j + b\_i a\_j) dt. Let a = 1 - e^-t and b = t - a be the limits. As a\_i is the sum of the first i terms of the series of a, the sum of a - a\_i over all i >= 0 is t e^-t, and the sum of b - b\_i is t - t e^-t. Each of the two ends adds the same amount, so f(P\_n) tends to

2 int\_0^1 [ b t e^-t + a (t - t e^-t) ] dt = 2/e - 3/e^2,

and f(P\_n) - v0 tends to 2/e - 9/e^2 + 13/24 = 0.0594080. (All these sums converge like the sum of 1/i!.)

*Lower bound.* Let D\_n be the path with n - 8 vertices that has two more legs of 2 vertices at each of its two ends. For large n the thread between the ends has the data of the fixed point, up to an error that tends to 0. So the two ends act independently, and each one changes f by the same number. This number is the value of a vertex with the branches p\_2, p\_2 and a branch with the data of the fixed point, minus the value of a vertex with the second branch only. Lemmas 1 and 2 give an integral of polynomials times powers of e^-t. It is 441/40 - 497/(20e) - 14/e^2 = -0.0114981. So E2(P\_n) - E2(D\_n) tends to 28/e^2 + 497/(10e) - 441/20 = 0.0229962. For large n the best tree is therefore below the path by at least 0.0229 and at most 0.0595.

## 9. What the programs check, and the data

**The claims.** The part by hand leaves these finitely many claims:

1. the inequalities (C), (D), (E) for the 22 functions: on 183 cells, for t < 0.002 and for t > 0.9999;
2. the 8176 pair rules: sum of the weights 1, mean number of arms 2, order, margin (2) at least 0.0002;
3. the 660 root rules: form, order, margin;
4. the estimate for at least 11 leaves, and the numbers n(Sigma) for the 195 sets Sigma;
5. the complete finite list of Section 7;
6. long arms, base trees, E is closed, and no open pair consists of two longest arms.

**The proof: [rigorous/](rigorous/).** These C++ programs were written by a referee session from the text and the data files, before it had seen check.py. They prove all claims 1 to 6. They use interval arithmetic with outward rounding and their own functions log, exp and pow. Every function on [0,1] is a polynomial of degree 5 on each of 216 to 364 cells, with a proved error bound. The options k and theta of Corollary 6 are chosen anew on every cell, so the programs do not need the options of the certificate. They assume that processor and compiler follow the standard IEEE 754 for + - * /. The last additions of a margin are explained in Section 10. `sh rigorous/run_all.sh .` runs everything.

One estimate was changed after the referee's report, when this page was written. In claim 4, for the numbers n(Sigma), D\_Y can change its sign inside a cell. There the programs used the larger one of the two mean weights of the cell. Correct is the mean of the larger weight (see the remark after (2)). `maxMean` in margin.hpp now bounds it. The estimate for 11 leaves went from 0.0476 to 0.0431, and the finite list from 170,940 to 189,279 multisets. All claims were proved again after this change. Later the referee session found that its program did not test the first part of (E), w >= e, for the functions e-. This test was added to constants.cpp, and the data pass it: all exponents g of the functions e are at least 1.96.

**The second check: [check.py](check.py)**, by the session that found the proof, in Python with numpy and double precision. It checks the claims 1 to 6 in another way, with wider bounds, and its margins are smaller: 0.00047 for the pair rules, 0.00024 for the root rules, 0.00038 for the deletion rules, 0.0070 for the leaves, 0.00050 for the numbers n(Sigma). The interval [0,1] is cut into 142 cells, and a function is stored by its values at 12 Gauss points of each cell. Bounds on a cell come from the Bernstein coefficients of the interpolating polynomial. The first bracket of (2) is separable on each side of the diagonal, so its minimum over a pair of cells is a sum of two minima. For the penalties, c(s) A(x,s) is replaced by an upper bound on (cell of x) times (cell of s). The integral of D+ over a cell is taken exactly if D has one sign there, and as length times maximum otherwise. On the last cell it is always length times maximum, times the mean of an upper bound of c(s) A(x,s).

**Tests that are not part of the proof.**
- Part 0 of check.py is a self-test. It compares every kind of bound with a plain evaluation on another grid and fails if a bound is too small. [plants.py](plants.py) makes 17 wrong copies of the program or its data, for example with halved penalties or with a loss left out. All 17 are refused.
- [verify2.py](verify2.py) has no common code with check.py. It evaluates (2) for all 8836 rules at points, with exact integer polynomials: the smallest value is 0.0009.
- [test\_rules.py](test_rules.py) compares f(T) with sum p f(T') on whole random trees with exact rational Q: in 4726 tests the smallest difference was 0.0024.

**The data files.**
- constants.json: `t` are the 184 nodes from 0.9999 down to 0.002. A row of `C` has the values of the 22 functions at a node, in the order c+\_2, c+\_3, c+\_5, c+\_8, c+\_14, c-\_2, c-\_3, c-\_5, c-\_8, c-\_14, d+\_1, d+\_2, d-\_1, d-\_2, e+\_1, e+\_2, e+\_4, e+\_7, e-\_1, e-\_2, e-\_4, e-\_7. A row of `g` has the exponents between two nodes; so the functions are linear between the nodes in doubly logarithmic scale. `kappa` is for t > 0.9999 and `gamma` for t < 0.002.
- certificate.json: a tree is a string of brackets, `()` is a single vertex. `exceptional` is the set E, `J` = 7 the longest thread (j,e), and `nu0` = 11 the number of leaves in the first estimate of Section 7. An entry of `pairs` is [a, b, rule, w, o] and an entry of `roots` is [S, rule, w, o]. A rule is a list of [K', m]; its weight is p = m/2^20.
- The rest of that file is used by check.py only. `options` has two lists of allowed pairs (k,theta) in Corollary 6: X for d in P\_X, W for c in P\_Y, Z for e or c in P\_W. The number o chooses the list. `groups` gives for each of the 142 cells of s one of 31 groups. w has, for each of the six penalties X+, X-, Y+, Y-, W+, W-, a matrix of integers: line = option, column = group, entry/1024 = weight of the option in the convex combination. If w is null, one option is used for all s.
- thresholds.txt: the numbers n(Sigma) of check.py. A line has n(Sigma), 1 if all types of Sigma form open pairs with the leaf and 0 otherwise, the size of Sigma, and the numbers of the types. The types are listed at the end.

## 10. Rounding errors

In rigorous/ every function, constant and weight is an interval or has a proved error term. Only the last step of a margin, the sum over the cells and the minimum over the pairs of cells, is in ordinary double precision. For it the penalties are multiplied by 1 + 10^-9, and 10^-9 is subtracted from the result. This is enough: in the margins that count, all numbers in these sums are below 1, and each one comes from fewer than 5000 operations, so the rounding error is below 10^-12.

check.py is not needed for the proof. It counts its errors as follows. The functions are polynomials. For complex points at distance at most 0.06 from [0,1], the program computes a bound M for each function, by |1-a(z)| <= 1 + 0.06 M\_X and similar recursions. By Cauchy's estimate the interpolation error on a cell of length h is at most M (12!)^2 2^12/24! (h/2)^12/0.06^12. An error at the nodes of a function also passes into every tree that contains the branch, through products, integrals and a second interpolation. The program carries a bound for this along with every tree, together with a bound for the rounding errors. An earlier version did not count this propagation. The largest total error of a margin is 3.8 * 10^-6. The reserve 2 * 10^-5 is subtracted from every margin before it is compared with 0.0002. In the first cell the second derivatives of D are needed; there the products are computed without cancellation, the error is at most 3.7 * 10^-5, and the reserve is 10^-4. These bounds are themselves computed in double precision, and this is not interval arithmetic.
