# Referee report 3: sections 11 and 13 (Theorems 7 and 9)

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*

*Edited before publication: local paths, names of working files and process details were removed or replaced, and the layout was adapted. The findings were not changed. The referee is an AI agent (Claude), "the author" is the AI agent that wrote the proofs. Programs in `code/` that the referee wrote are not published. Programs of the author that the report places in `code/` are now in [`checks/`](../checks), and the `.pkl` data files are now JSON files in [`data/`](../data).*

*Note: the later version of the proof gives an explicit value, $`N_0=3\cdot10^{15}`$. It was read by the referee of [report 4](report-4.md).*

**Verdict: SOUND WITH FIXES** (sections 11 and 13 of proof.md: Theorems 7 and 9, gamma = 0)

Theorem 7 is proved as written; one sentence should be made more exact. Theorem 9 has one real gap in its written proof (Fix 1). I closed it with a short argument that holds for all parameters.
The statement of Theorem 9 is not changed by it. The rough size of N0 given in several places is too small by a factor of about 2,000 (Fix 2).
Both theorems also rest on parts read by other referees: Theorems 1, 3 and 8, and for the counting step sections 1 and 9.5.

## Item by item

"proved again" = I re-derived it by hand from the statements, constants included. "computation" = only tested numerically.

| item | result |
|---|---|
| (11.1) and T = -hbar (f2)dot/f2 | proved again, and checked numerically |
| 11.2 Proposition | proved again |
| 11.3 limit problem, (11.2) | proved again |
| 11.4 transfer, Theorem 7 | proved again; wording Fix 3. Numbers agree on 4 parameter sets: m times the distance to the limit settles for m = 1e2, 1e3, 1e4 |
| 12.2 for Q >= k, m >= 2, any r, s (used by 13.2, 13.4) | proved again |
| 12.7 z >= 0 for Q > k, h\* &lt;= k/2 (used by 13.4) | proved again |
| 12.1 crossing lemma (used by 13.4) | read, found no error; belongs to the other part |
| 13.1 shape, (13.1), h\* &lt;= 1.25H | proved again |
| 13.2 size of sup h, constants independent of all rates | proved again |
| 13.3 barrier, (13.3), (13.4) | proved again |
| 13.4, T > 0 at points with m hbar = k | proved again |
| 13.4, last step "9.5 gives at most one solution" | NOT proved as written; proved with Fix 1 |
| 9.5 counting, as used in 13.4 | proved again with Fix 1 |
| size of N0 ("order 10^12") | wrong for the constants as written; see Fix 2 |
| counts r > s, n = 3..201 (RESULT.md, item 9) | computation: my own program, n = 3..50, agrees (750 sets, plus 20 in 113-bit) |

## Fixes

### Fix 1 (required for Theorem 9)

The gap: 9.5 needs p, x0, eta to decrease along a ray at every point, or {f1 = 1} is not known to be one curve. For Q &lt; k, r > s, 13.3 gives the signs only where h\* &lt;= k/26, and 13.2 gives that
only where m hbar = k. Nothing is proved at the other points of the curve.

(a) proof.md, 9.5, line 163.  
OLD: On a ray k/Y = C the functions p, x0, eta, omega decrease strictly (9.2), so f1 does,  
NEW: On a ray k/Y = C the functions p, x0, eta, omega decrease strictly (9.5a, all parameters), so f1 does,

(b) proof.md, 9.5, line 164.  
OLD: At fixed Y, f1 increases with k (x0, p decrease).  
NEW: At fixed Y, f1 increases with k (x0, p decrease, 9.5a).

(c) proof.md, new paragraph directly after 9.5.  
OLD: (nothing)  
NEW: 9.5a Lemma (gamma = 0; all r, s, b, k > 0, 0 &lt; Q &lt; r). For a > 0, p, x0 and eta decrease strictly in k at fixed Y, and strictly along every ray k/Y = C; so does omega.  
Proof. Let W(t) be the probability that a partnership of duration t has not transmitted: W(t) = (R/r)B(t)+(Q/r)e^{-bt}, B(t) = e^{-kt}+int\_0^t k e^{-ky}e^{-b(t-y)}dy > e^{-bt}.
Put w(t) = e^{-st}W(t). Variation of constants in the site system gives x1+x2 = r w\*x0, x0 = e^{-r.}+s e^{-r.}\*(x1+x2), hence  
  x0 = sum\_{j>=0} (rs)^j (e^{-r.}\*w)^{\*j}\*e^{-r.},   p = x0+r w\*x0,   eta = e^{-(s+k).}\*x0
(the j = 0 term is e^{-r.}; the series converges locally uniformly). R+Q = r is fixed. B(t) decreases strictly in k for t > 0, because the partner becomes infected earlier.
W decreases strictly in Q at fixed k, because B(t) > e^{-bt}. On a ray, and at fixed Y with k growing, Q does not decrease and k increases, so w decreases strictly. All kernels are positive,
so x0, p and eta decrease strictly. omega is increasing in p and x0. QED

(d) proof.md, section 12, line 265.  
OLD: 9.5 uses only that p, x0, eta decrease on rays, i.e. vdot, u0dot >= 0.  
NEW: 9.5 uses only that p, x0, eta decrease on rays and in k, which holds for all parameters by 9.5a. The signs vdot, u0dot >= 0 are needed only at solutions, for T > 0.

(e) proof.md, 13.4, line 391.  
OLD: So T > 0 for al = 1 and al = 0, and 9.5 gives at most one solution. QED  
NEW: So T > 0 for al = 1 and al = 0 at every solution. By 9.5a the set {f1 = 1} is one curve as in 9.5, also at points where h\* > k/26, and 9.5 gives at most one solution. QED

Check: code/renewal.py. The formula agrees with the matrix exponential (error 3.8e-4, then 9.4e-5 at half the step, second order). At 3,000 random points no violation of the three monotonicities
(points where a function underflows to 0 are left out).

### Fix 2 (required: a wrong number)

With the constants as written, the case kq = r of 13.2 asks for (h\*/k)^3 &lt;= 12.5/(c10 m) with c10 about 1.1e-10, so h\* &lt;= k/26 needs m >= about 1.9e15. The case kq = s+k needs about 1.8e12,
the others less (code/n0.py).  
proof.md, line 338. OLD: estimate of them gives a value of the order 10^12, certainly far from optimal, and I have not computed it.)  
 NEW: estimate of them gives a value of the order 10^15, certainly far from optimal, and I have not computed it.)  
RESULT.md, line 19. OLD: a rough estimate of the constants in the proof gives about 10^12,<br>NEW: a rough estimate of the constants in the proof gives about 10^15,

### Fix 3 (wording, 11.4, line 254)

OLD: extend to C^1 functions of (eps,Y,k,rho,sigma,kap) up to eps = 0 on K: for bounded a,  
NEW: extend to C^1 functions of (eps,Y,k,rho,sigma,kap) up to eps = 0, A(E) on all of K and (f1,f2) on the part Y, k > 0 of K (f1 contains k/Y; limit points with exactly one zero
coordinate are excluded because the entries of A are positive): for bounded a,

### Fix 4 (say what the programs test)

RESULT.md, after the sentence on check\_thm9 programs in item 9, ADD: check\_thm9.py does not test z >= 0, hbar &lt;= H or T > 0 for Q >= k, r > s, and it tests only points with m hbar = k.
In the random sets h almost never overshoots, so (13.4) is hardly tested there (check\_thm9\_alg.py tests its closed form); the hand proof carries it.

## The author's programs

All six pass unmodified in a scratch copy (check\_thm8 and check\_thm9: 200 sets, and check\_thm9 with 2,000; the count programs: 12 sets; check\_limit: 4 sets). Then I planted 30 errors, one at a time.  
Runs with errors were small (200 sets, 10 count sets, 2 limit sets), so "missed" means missed at that size.  
Caught (16):

- check\_thm9: sign in (13.3); source in N1' doubled; 0.96 -> 1.3 in P1; sign in the M1^2 formula; right side of (13.4) set to -1.
- check\_thm9\_alg: K >= 25H weakened to 0.5H.
- check\_thm9\_count: m+1 for m in T; weight p^n for p^{n-1}.
- check\_thm8: Phi weakened; source constant 1.2; wrong factor th.   check\_thm8\_count: weight p^n for p^{n-1}.
- check\_limit: n/m -> 1 in f1 at finite m; limit exponent off by 2%; kap off by 1%; sign of G in T.  
Missed (14):

- check\_thm9: wrong factor th; eta decaying at s+1+k; sign of lam; overshoot bound 1.25 -> 1.0001; right side of (13.4) set to 0; for Q >= k, z negated and h replaced by a constant (that branch
  returns before testing them).
- check\_thm9\_alg: constant 0.7 -> 1e-6; decay factor dropped. The margin in its range is 2e20, so this program says little about the constants.
- check\_thm9\_count: n -> n-1 in f1; wrong F; every second slope dropped silently.   check\_thm8\_count: n -> n-1 in f1.   check\_thm8: (12.2) with a smaller right side (that error only weakens the claim).
- check\_limit: the curve scan returning nothing (it then falls back to Newton and prints ALL PASS).  
Silent skips: both count programs turn a ray with no root, or with k > 1e6, into nan and drop it without a message, and skip |R0-1| &lt; .003; check\_limit skips R outside .5 to 60 and |R-1| &lt; .02 without
a message. The skips in check\_thm8 and check\_thm9 are counted and printed, but no limit on them is asserted (in one run of check\_thm9 with 200 sets, 205 aimed sets were rejected and 36 used).
So the count programs do not protect f1 itself. My own program computes f1 independently, checks (0.1) to 2e-24, and finds the same counts.

## What I would publish

As theorems today: Theorem 7. Theorem 9 after Fix 1 and Fix 2, with "N0 absolute, not computed". Both only if the referees of Theorems 1, 3 and 8 agree.
Only as "claimed, not verified": any explicit value of N0. As numerical evidence only: uniqueness for 3 &lt;= n &lt; N0 with rho F > sigma+mu.

## What I did not check

Sections 6, 7, 8, 10; the certificates of Theorem 3; sections 0 to 5 beyond their statements; Theorem 8 as a whole (12.3 to 12.6); 9.7 and 9.8 beyond what 13 uses; gamma > 0; the source paper and
whether the model is taken from it correctly; novelty; stability. My numerical work is floating point (double, 80-bit and 113-bit), not interval arithmetic. Fix 1 is my own text and nobody else has read it.

## Notes made during the work

## Section 11 (Theorem 7) - read and re-derived by hand, line by line

- 11.1: M1' , (N M1)', L', lam', the three expectations and (11.1): all re-derived. OK.
- T = -hbar (f2)dot/f2: re-derived. OK. Uses only f2=1 (not f1=1).
- 11.2: OK. q crosses Lam once since at q=Lam q'/q &lt;= k+s-Lam = -1-k. Chebyshev with weight Nq has mean zero. OK.
- 11.3: limit site system, u1=R e^{-c.}\*u0, vdot', z', explicit v' for Q>k, f1 formula, monotonicity, sign matrix: all re-derived. OK.
- 11.4: OK. log(p)/eps = -kap int v, and v\_eps solves a damped linear equation once eps kap &lt; s, so the parameter derivatives do have polynomial growth.
  Escape excluded: Y &lt;= F(1+r+kap), k &lt;= kap; limit 0 would give A\_inf(0) eigenvalue 1; limits with one zero coordinate are excluded by positivity of A.
  Wording: (f1,f2) extends in C^1 only on the part Y,k>0 of K (f1 contains k/Y); A(E) on all of K. Small fix.

## Own count of solutions (own program, written before opening any of the author's programs)

3x3 linear system solved by nonnegative matrix exponentials with squaring on an octave grid; dual numbers for the two dots. Self test (200 random sets, double against 113-bit): (0.1) to 2e-24,
the formula T = -hbar (f2)dot/f2 against finite differences to 5e-10 (it holds at every (Y,k), not only at solutions), RK4 to 3e-7.
Counts along f1=1 (n = 3..50): 750 sets (r/s in [0.01,1]: 150; [0.5,5]: 200; [1,100]: 200; [100,1e5]: 100; [1,1e4] with rates to 1e5: 100): 682 with R0>1 all have exactly one sign change
of f2-1, 68 with R0&lt;1 none. 20 more sets in 113-bit arithmetic agree. One very stiff set hit a rounding edge in double (s = 4e4, b = 4.6e6). At all solutions found:
T > 0 (min T/hbar 0.0037), z > 0, vdot > 0, u0dot > 0, hbar &lt;= H (within rounding), for both dots.

## Section 13 (Theorem 9) - re-derived by hand, every constant recomputed

- 13.1 OK (M1^2 factorisation, y1&lt;min(P,K), A^2>=3om^2, p>=e^{-Ha}, h\*&lt;=1.25H, h>=0.99H, (13.1)).
- 13.2 OK. Every constant is absolute; I found no hidden dependence on r,s,b,k. (iv) kq=r uses H&lt;=r. For Q>=k it needs 12.2 (m>=2), which I also re-derived.
- 13.3 OK: tau', N1', P1', the end value w(P-y1)/b, (13.3) exact, barrier, both cases of (13.4), Nu>60 estimates.
- 13.4 OK: numbers 0.59, 1.25, 0.001, 0.0057, 11.1, 0.064, 2.16, 0.28 all re-computed (I get loss 0.0633, gain factor 0.38 / 0.291 before the 0.96).
- GAP (repairable, two lines): the last step "9.5 gives at most one solution". 9.5 needs p, x0, eta to decrease along rays at EVERY point of {f1=1}, otherwise {f1=1} is not known to be one
  curve Y(C). For Q&lt;k and r>s section 13.3 proves vdot,u0dot>=0 only when h\*&lt;=k/26, and 13.2 gives that only at points with m hbar=k. Off solutions nothing is proved. Section 12 says so itself
  ("9.5 uses only that p,x0,eta decrease on rays, i.e. vdot,u0dot>=0"; 12.7(b) lists it as missing for r>s).
  REPAIR: monotonicity of p, x0, eta (not of h) holds for all parameters, by a renewal formula; see Fix 1.

## Numbers for sections 9, 12, 13 (own programs ineq.cpp, targ.cpp, 113-bit)

ineq.cpp: 3,000 random (Y,k) (not solutions) + 900 points with m hbar=k (m = 2..200 and 1e3..1e8): -pdot, -x0dot, -etadot >= 0 never fail; (13.1), h\*&lt;=1.25H, P>y1, (13.4), 13.3, 12.2,
 12.7 (h\*&lt;=k/2) never fail; T>0 at every point with m hbar=k. z>=0 fails at 49 non-solutions with Q>k, r>s, h\*>k/2 (not claimed there). k/(h\* m^(1/3)) >= 0.72, k/(m h\*) >= 0.34 (Q>=k).
targ.cpp: 2,400 points chosen so that h overshoots (random rates practically never do), about 1,300 with h\*&lt;=k/26: every inequality of 13.1, 13.3, 13.4 holds, mostly with a huge margin.
 vdot&lt;0 or u0dot&lt;0 was never seen, also not off solutions: the gap in 9.5/13.4 is a gap in the proof, not an error in the statement.
