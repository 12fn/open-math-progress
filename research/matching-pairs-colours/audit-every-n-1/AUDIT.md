# SOUND WITH FIXES

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*

*First report on the shoe part. "proof.md" in it is now [shoes-every-n.md](../shoes-every-n.md), "checks/" is [checks-every-n](../checks-every-n), and the "base" page is the older part of this page, with [its proofs](../proof.md).*

Referee: Claude (an AI agent), working independently and trying to break the claim. Date 2026-12-23.
Object: proof.md, its checks/ and results/.
There are no Lean files, so nothing here is formally verified. No human has checked it.

I found no error that breaks any claim and no counterexample. Every fix below is a change of wording or a missing short proof in proof.md. No inequality, program or number changes.

## 1. Verdict for each claim

| Claim | Verdict |
|---|---|
| Theorem 1 | Proved with gaps I closed (fixes a, b, c, d, e). Computer-assisted: for n<=3000 it depends on interval runs that I reran only in part (Section 4) |
| Corollary 2 | Proved, given Theorem 1. No gap of its own |
| Theorem 3 | Proved, given Theorem 1 and base Theorem B. The digits of kappa' rest on the constants of Section 8, which I recomputed |
| Theorem 4 | Proved. Independent of Sections 3-9. Computer part: Lemma D, rerun in full with both programs |

**Definitions against the source.** I read arXiv:1211.6486v2 (one request). Its Section 9.1 draws left shoes at times 1, 3, 5, ... and right shoes at 2, 4, 6, ..., and takes Y to be the colour of the shoe that completes the first left-right match. Section 9.2 sets p = q. This is the setting of proof.md. The paper's Conjecture 2 (socks): "among all probability distributions on n + 1 colors, the maximum value of D(p) is achieved by a distribution of the form p(n, x_n)". Theorem 1 is its analogue for shoes, plus "only by such distributions". The paper states no such conjecture for shoes. It says "we do not have evidence for the analog of Conjecture 2". So the opening line of proof.md ("the analogue for shoes of Conjecture 2") is right, but any summary must not say that Conjecture 2 itself (socks) is settled.

**Other readings.** The claim is for alternating draws, one per side in turn, with p = q. It is not proved for simultaneous pairs of draws, for p different from q, or for socks. Theorem 1 does not say that x_n is unique (the paper's Conjecture 3); proof.md says so correctly.

## 2. Required changes (all in proof.md)

**(a) Section 5b, "Neighbours nearly cancel".** The step is true but does not follow from the reason given: Lambda bounding Q and R separately gives only P_i <= (2x+sigma-y) Lambda.

Old: "$`P_i=(x+\sigma-y)Q+xR`$, $`N_i=yQ`$ (at the index of $`q_{i+1}`$), and"
New: "$`P_i=(x+\sigma-y)Q+xR`$, $`N_i=yQ`$, with $`Q,R`$ at the index $`(J,K)=(j-i-1,\,k-4+i)`$, so that $`q_i=Q_{J+1,K}`$ and $`q_{i+1}=Q_{J,K+1}`$, and"

Old: "Also $`P_i\le(x+\sigma-y)\Lambda`$ and $`N_i\le y\Lambda`$."
New: "Also $`Q_{JK}+R_{JK}=M^KE_K(1-W)^J\le\Lambda`$ and $`\sigma-y\ge0`$, so $`P_i\le(x+\sigma-y)(Q+R)\le(x+\sigma-y)\Lambda`$ and $`N_i\le y\Lambda`$."

**(b) Section 5a, "Tails".** Both tail bounds are stated without proof. They are true. The condition q+sigma<=1 is also missing.

Old: "*Tails.* The terms with $`k>K`$ add at most $`3x(k+1)^4q^{k-4}`$ each. If the sums over $`a,b'`$ are cut at $`M'`$, the rest is at most $`2.1(k+1)^4(1+\sigma)^{k+1}(q+\sigma)^{k-4}2^{-(M'-2)}`$ for each $`k`$."
New: "*Tails.* As $`w\le\sigma^2/4`$, the bound for $`\partial_w^2N`$ is at most $`\sigma^{a+b'-4}h`$ with $`h=m(m-1)4^{2-m}(1+1_{i=0})+i(i-3)^+4^{-m}`$, and $`h=0`$ if $`m=1`$, $`i\le6`$. For $`m\ge2`$, $`h\le a(a-1)b'(b'-1)`$. For $`m=1`$, $`i\ge7`$, $`h\le\frac1{48}l(l-1)(l-2)`$ with $`l=\max(a,b')`$. Also $`\omega(j-a,k-b')\le A'^{j-a}g^{k-b'}`$, $`A'+\sigma=1`$ and $`g+\sigma=q`$. So the binomial theorem gives for $`j\in\{k,k+1\}`$ at most $`j(j-1)k(k-1)q^{k-2}+\frac1{48}[j\,(k)_3q^{k-3}+(j)_3k\,q^{k-1}]`$. The two values of $`j`$ together give at most $`2.1(k+1)^4q^{k-4}`$, so the terms with $`k>K`$ add at most $`3x(k+1)^4q^{k-4}`$ each. If the sums over $`a,b'`$ are cut at $`M'`$, a dropped pair has $`a+b'\ge M'+2`$, so $`\sigma^{a+b'-4}\le2^{-(M'-2)}(2\sigma)^{a+b'-4}`$. The same sums with $`2\sigma`$ in place of $`\sigma`$ give at most $`2.1(k+1)^4(1+\sigma)^{k+1}(q+\sigma)^{k-4}2^{-(M'-2)}`$ for each $`k`$, provided $`q+\sigma\le1`$. The programs cut only for $`n\ge16`$, where this holds. Indeed $`q+\sigma\le1`$ means $`\sigma/q\le x/q`$. Here $`\sigma/q\le\frac2n+\sqrt{2(\theta-1)/n}`$ and $`x/q\ge c/\sqrt n`$, so $`c\ge\frac2{\sqrt n}+\sqrt{2(\theta-1)}`$ is enough. For $`n\ge61`$ the certified $`\theta`$ is at most $`1.0477`$ and the right side is at most $`0.566`$. But $`c\ge0.6`$: if $`c\le0.44`$ then $`D\le X(0.44)<0.1623`$, and if $`0.44\le c\le0.6`$ then by Theorem 4 $`D\le X(0.6)-\tilde Y(0.44)<0.152`$, both less than $`d_{61}=0.1659`$. For $`16\le n\le60`$ it is checked by program."

Remark: certC.cpp does not test q+sigma<=1. For 16<=n<=60 I certified it with a small program built on the author's interval class and window ([cutcond.cpp](../checks-every-n/cutcond.cpp), source in Section 6): the ratio (x/q)/(sigma/q) is at least 1.524. That program, or an assertion in checks/certC.cpp, should be added to checks/.

**(c) Section 3, after (3.2), and "Threshold".** Blanking lowers Y_a only when colour a itself is blanked. Blanking the other large colour raises Y_a. So the sentence is not literally justified for a single term, and the threshold cells need the whole x-range. The programs are right.

Old: "By Blanking, on a box we may use the smallest $`x`$, the smallest $`h`$ and the largest $`B`$ in the two terms $`Y^1`$."
New: "On a box we use the smallest $`x`$, the smallest $`h`$ and the largest $`B`$ in the two terms $`Y^1`$. This is allowed for their sum: by Blanking applied to both colours of $`S`$, $`Y(S)`$ does not increase when both are lowered. In a bound for a single $`Y_a`$ (Threshold), only $`a`$ is lowered in this way, and the whole range of the other weight $`x`$ in the box is used."

**(d) Section 4, "How" (tail in certM).** The tail bound "every component of a term is at most 100 k^4 q^k" is used in the program and not proved anywhere. Add at the end of "How":

New: "The terms with $`k\ge K`$, $`K\ge70/x`$, are bounded as follows. In the variables $`(\log\varepsilon,\log c)`$ the first derivatives of $`a_k,u_k`$ are at most $`2.25`$ and the second at most $`5.5`$ in absolute value, because $`k\beta(1-\beta)^{k-1}\le1`$. With $`h\le2`$, $`h'\le2k+1`$, $`h''\le2k^2`$, and factors at most $`k`$ and $`k^2+k/4`$ from the derivatives of $`q^k`$, every component of a term is at most $`83k^2q^k\le100k^4q^k`$, and $`\sum_{k\ge K}k^4q^k\le2K^4q^K/x`$."

**(e) Section 3, "Computation 3".** Both programs use a constraint that the text does not state. Without it the tests as described fail at large b.

Add before the list: "Since the colours outside $`S`$ have total weight at least $`b`$ and those of $`S`$ at least $`x+h`$, only boxes with $`x+h+b\le1`$ matter."

**(f) Optional.** The status line "read by its author only" should be updated to say what this and any other referee did.

## 3. What I checked by hand

All of proof.md, line by line: attainment of M_n; Merge, One and Far as quoted; (2.1); (3.1), (3.2), threshold, weight count, split, range of b; the localisation logic for n<=3000 and n>=3000; the second-variation argument and (5.1); the bounds for N, L_i and omega; (5.2)-(5.4) with the bracket identities and the cases k<=3; Section 6 (no zero weights); the bounds of Section 7; Lemma 5 and the proof of Theorem 3; all of Section 10, including Lemmas A, B and D and the convex-order step. The ranges join: b>=.0102 for n<=200 and b>=.0052 for n<=2000 under the stated c_max, the b=.001 join, eps_1<.01833 against .0184, and s=1/50 in Lemma D.

## 4. Computations

**My own programs** (floating point unless marked; evidence, not proof).
- Exact chain from the definition and a search for counterexamples: n = 1, 2, 3, 4, 5, 6 with 50, 200, 200, 150, 60, 25 starts. Every start ended at some p(n,x). Largest excess over that family: 5e-23. Family maxima: .0386560, .0669805, .0832111, .0942996, .1025300, .1089720.
- (2.1), (One), the divided threshold bound: 150 random cases each; (3.1) and the two-sided box form of (3.2): 1768 each; (3.2) for merges: 86; the formula for Z against a derivative: 20. No violation.
- (5.2): 400 cases at 50 digits. (5.3): 5400. Neighbour bounds, Q+R<=Lambda and P_i<=(x+sigma-y)Lambda: 19200 each. Lambda bound: 2700. No violation. (5.4) by direct sums at b = .0184, .01, .003, .0005: largest ratio .196 (it must be below 1).
- Lemma 4: derivative formula against differences at 3000 points; it stayed positive.
- Section 3: grid of points, no unresolved point for n = 2, 3, 4, 5, 8, 12, 30, 200, for "all n>=200" and for "all n>=2000" (b down to .0002).
- Section 6: Z sqrt(m) > 0 at 13 values of m from 2 to 40000. Section 7: no violation.
- Section 8: c* = 1.56223944091472, l* = .199808674053132, R(c*) = .290127165636778; sqrt(n)(l*-M_n) = .26969, .28321, .28789, .28941 for n = 10^2..10^5.
- Section 10: Theorem 4 at 6000 random points; Lemma D at 8 values of s.
- My own interval certificate for the Section 4 window with the 5a inequality (own code, rigorous up to libm accuracy): n=2 (58 boxes, worst ratio .572) and n=3 (two window choices, 2706 and 2383 boxes, worst .9994 and .9973) are certified. For n = 5, 12, 50, 200, 700, 3000 it is too slow. n=5 and n=3000 did not finish in the time I gave them (last try 280 s each), n=200 was stopped after about 4 minutes, and the others were not reached. This is no evidence for or against those n.

**Author's programs rerun in a scratch copy** (all finished runs ended OK):
- certU, certM (both boxes of Lemma 4), const.py, certD.py: complete.
- certS: n = 2..12 and 20, 65, 110, 155, 200; the row "all n>=200, b>=.005"; the row "all n>=2000, b>=.001".
- certC: n = 2..40 and 50, 225, 400, ..., 2850 (step 175). certZ: m = 2..60 and 97, 764, ..., 9435 (step 667).
- ref_cert: "one", M, U complete; S n = 2..5; S0 200 .005; L n = 2..30. S0 2000 .001 (633045 boxes).
- second_D: complete.
- Not finished: ref_cert L 1151 3000 (I stopped it to free the machine).

**Read only.** The rest of results/: certS n=2..200, certC n=2..3000, certZ m=2..10100 and the second_* files are complete, with no failure line. I did not rerun them in full.

## 5. Accepted without a full check
- The full n-ranges of certS, certC, certZ and of ref_cert S, L, Z. I reran samples only. Theorem 1 for a given n<=3000 outside the samples rests on the author's stored outputs.
- That libm exp/log/pow stay within the error the interval classes assume. The compiler and rounding-mode behaviour on this machine.
- Negative association of the "colour seen" indicators (Joag-Dev and Proschan 1983; Dubhashi and Ranjan 1998): a standard result, cited, sources not opened.
- Base S1-S4, B2 and Theorem B: accepted from the base page and its earlier referees; S1-S4 consequences tested numerically only.
- Novelty was not checked.
- For n in 2..3000 outside the samples, 5a (n<=1150) rests on two programs by the same author, plus stored outputs. My own certificate covers only n=2 and 3.

## 6. Notes
- Departure from the brief: for part of the session two of my small test programs (each a few MB, one core) ran next to the capped rerun queue, and without the memory cap. From 12:57 on, my programs ran under the cap. No refusals by safety checks. One tool call was blocked for a long wait; I did not retry it.
- Web: one request, arXiv:1211.6486v2.
- cutcond.cpp (compile next to checks/lemC.h with the flags of the first programs; run `cutcond 16 60`):

```cpp
// q+sigma<=1 <=> x/q >= sigma/q ; worst case x=xl, sigma/q=2/n+sm. rigorous via the author's interval class
#include "lemC.h"
int main(int c,char**v){ Up up; int a=atoi(v[1]),b=atoi(v[2]); D w=9; int bad=0,wn=0; for(int n=a;n<=b;n++){ Loc L=localise(n,.01);
 D sm=(isqrt(I(2.0)*I((D)(n-2))/I((D)n)*(I(L.th)-I(1.0))/I((D)n))).hi(); D z=(I(L.xl)/(I(1.0)-I(L.xl))).lo(); D s=(I(2.0)/I((D)n)+I(sm)).hi();
 if(!(z>=s)){bad++;printf("BAD %d\n",n);} if(z/s<w){w=z/s;wn=n;} } printf("n=%d..%d bad=%d min (x/q)/(sigma/q)=%.4f at n=%d\n",a,b,bad,w,wn);}
```
