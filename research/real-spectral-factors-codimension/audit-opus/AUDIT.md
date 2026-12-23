SOUND WITH FIXES

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*

# Audit: real polynomial Gram matrices without real spectral factors (first draft of the proof)

Source read: arXiv 1903.04085, whole paper. Also read: Hanselka-Sinn, arXiv 1707.08261, section 2 and section 4. Status: the dimension theorem in G is **proved**. The transfer to the paper's parameter space H is **not proved as written: it rests on a false statement in the source paper**. I closed that gap (section 3).

## 1. Fidelity

- G: real N x N matrices G(t) of degree at most 2P, positive semidefinite for all real t, max rank G(t) = rank G(0) = d. The write-up copies this correctly.
- A factor is d x N with G = X^H X, t real, conjugating coefficients only. **The size matters.** With d + 1 rows a real factor always exists (Hanselka-Sinn Cor. 2.8). A factor of higher degree than P cannot occur: if A is the leading coefficient of X, then A^H A is a nonzero leading coefficient of G. State both.
- Conjecture 1 is quoted correctly. The paper names no measure. It says only that "it is possible to define a measure on H" and pulls it back through its map phi : G -> H.

## 2. The worst problem: the paper's bijection is false, and the write-up uses it

The write-up says "The paper's map phi is a semialgebraic bijection, so it preserves dimension, and the image is null in H as well". The paper's Fact 3 (all d x N factors differ by a constant unitary), and with it the uniqueness in Fact 4 and Theorem 1, the bijection, and Lemma 2, fail on the real line.

- d = N = 1: 1 + t^2 = (1 - it)(1 + it), with factors 1 + it and 1 - it. Both have real part 1 at t = 0. They are two points of H (W_1 = +1 and -1) over one G.
- (1 + t^2)^2 has the real factor 1 + t^2 and also the factor (1 + it)^2. So W != 0 does not mean "no real factor".
- Multiplying by v v^T with a constant vector v gives the same for every N > d = 1.

Hanselka-Sinn section 4 describes the true picture: classes of factors correspond to factorizations of a scalar polynomial, usually several. So the natural map goes from H **onto** G and is not injective. Delete the sentence and state the source's error politely.

## 3. Required fixes

**Fix 1.** Replace the paragraph "What 'measure zero' means" by:

> The source names no measure. G is semialgebraic of dimension top = Nd(P+1) - d(d-1)/2. We prove that the set G_C of matrices without a real d x N factor has dimension exactly top - (N-d-1) for all N >= d+1, P >= 1. So for N > d+1 it is null for top-dimensional Hausdorff measure on G, and for any measure absolutely continuous with respect to it. The choice matters: G_C is relatively **open** in G and nonempty, so a measure that charges every nonempty open subset of G gives it positive measure. (Real factors of a convergent sequence of G's have bounded coefficients, so the set with a real factor is closed.) The set is small in dimension, not topologically.
>
> The source works through a map between G and a parameter space H, which it states to be a bijection. It is not: 1 + t^2 has the two factors 1 + it and 1 - it. The parametrization is a surjection H -> G. We therefore prove the statement in H separately.

**Fix 2.** Change the title. "Typical" is wrong topologically. Suggested: "Real polynomial Gram matrices without real spectral factors have positive codimension".

**Fix 3.** Add the H version:

> **Proposition.** Let H be the set of X in C[t]^{d x N} of degree at most P with X^H X real, X(0) real of rank d, and the rows of X(0) orthogonal (signs normalised). The part of H where X is not real has dimension at most top - (N-d-1). Hence it is null in H if N > d+1. Every G in G has a factor in H, so G_C is contained in the image of this part, and it is also null for the image of such a measure under H -> G.
>
> *Proof.* Write X* for X with conjugated coefficients. X and X* have the same real Gram matrix and full row rank, so X* = Theta X with Theta a d x d rational matrix, unitary on R. Since X^T X* = X^H X (the Gram matrix is real), Theta is symmetric. Also Theta(0) = I. Let n be its McMillan degree; n = 0 iff Theta = I iff X is real.
>
> *Theta.* K = i(I - Theta)(I + Theta)^{-1} is a real symmetric rational matrix with K(0) = 0 and the same McMillan degree. In the variable 1/t it is strictly proper, so it has a minimal realization K = B^T J (sI - A)^{-1} B, where s = 1/t, J is a signature matrix and JA is symmetric. It is unique up to the group O(J). Such K form a set of dimension n(n+1)/2 + nd - n(n-1)/2 = n(d+1).
>
> *X for given Theta.* {y in C[t]^d : y* = Theta y} is a free R[t]-module of rank d. Let the columns of Y be a basis with column-reduced [Re Y; Im Y] and column degrees c_j. This 2d x d matrix has rank d at every complex t: a kernel vector at t_0 would give a module element divisible by t - t_0, or by the real quadratic with root t_0, whose quotient is not a combination of the basis. So Theta = Y* Y^{-1} is a coprime fraction. Theta is bounded on R, hence proper, so n = deg det Y = sum c_j. Now X = YZ with Z real, and by the predictable-degree property row j of Z has degree at most P - c_j. This leaves N(d(P+1) - n) parameters. Orthogonality of the rows of X(0) removes d(d-1)/2 (X(0) has rank d).
>
> Total: Nd(P+1) - d(d-1)/2 + n(d+1) - nN = top - n(N-d-1), and n >= 1 if X is not real. QED

**Fix 4.** "Codimension at least N-d-1" can be "exactly N-d-1": the stratum e = (P, ..., P, P-1) in step 4 attains the bound for every N >= d+1, and its open subset with S positive definite and det S not a square has no real factor.

**Fix 5.** In (b) say "positive top-dimensional measure". The set of G with a real factor also has full dimension there, so for N = d+1 neither set is null.

**Fix 6.** State the criterion and credit it:

> With G = V^T S V as in step 1, G has a real d x N factor iff det S is a square in R[t]. This is the full-rank criterion of Hanselka-Sinn (Cor. 2.7) applied to S.

## 4. Proof in G, checked step by step

- Step 1: the minimal basis has a polynomial right inverse, so S is polynomial; the row space of X is right; X = YV; deg Y_ij <= P - e_j; every e_j <= P; deg S_ij <= 2P - e_i - e_j. Correct.
- Step 2: a constant S has rank d, hence is positive definite, and has a real square root factor. Correct.
- Step 3: parameters N(d(P+1) - m) + (d+1)m + d(d+1)/2; two minimal bases of the same row space differ by a unimodular U with deg U_ij <= e_i - e_j; the action is free; the group has dimension at least d^2. Total top - m(N-d-1). Correct. Only G with a complex factor is counted, which is all of G by the matrix Fejer-Riesz theorem.
- Step 4: a real X gives a real Y, so det S must be a square; the two conditions are open. Correct.
- Novelty audit's claims: Cor. 2.7 (full rank: square real factor iff det is a square) is as stated. The rank-d criterion is **not** printed there; it follows from the congruence in the proof of Cor. 2.8, as the novelty audit says.

**Edge cases.** Rank below d is excluded by the definition of G. P = 0: a real factor always exists, G_C is empty. P = 1 is covered: d = 1, N = 3, (1+t^2) v v^T lies in a stratum of dimension 5 against top = 6. d = N is not covered.

## 5. Tests (own code, exact arithmetic modulo 2^31 - 1)

- Jacobian rank of (V, S) -> V^T S V on all 42 strata for 12 triples (d, N, P) with d <= 3, N <= 5, P <= 2: always equal to parameters minus group dimension and never above top - m(N-d-1). All 12 strata with m = 1 attain it.
- Tangent space of {X : X^H X real, X(0) real} at 14 points with d <= 2 and n between 1 and 4: dimension always top + d(d-1)/2 - n(N-d-1), as the Proposition predicts.
- (1 + it)(1 - it) = 1 + t^2 and |(1 + it)^2|^2 = (1 + t^2)^2 checked symbolically.

## 6. Strength

It settles the conjecture in the natural reading. A specialist in matrix polynomials or real algebraic geometry would call it **routine**: Forney bases, a parameter count, and a known determinant criterion. Useful extras are the exact codimension, sharpness at N = d+1, and the correction to the source. It is a short note.

## Not checked

Forney's paper itself (the results are textbook facts, and I checked their use, not the source); the realization theory in the Proposition is quoted, and tested only by the tangent computations; whether the authors have corrected Fact 3 in a later version.
