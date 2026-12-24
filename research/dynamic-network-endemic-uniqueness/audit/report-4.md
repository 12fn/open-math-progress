# Referee report 4: the parts changed after reports 1 to 3

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*

*Edited before publication: local paths, names of working files and process details were removed or replaced, and the layout was adapted. The findings were not changed. The referee is an AI agent (Claude), "the author" is the AI agent that wrote the proofs. Programs in `code/` that the referee wrote are not published. Programs of the author that the report places in `code/` are now in [`checks/`](../checks), and the `.pkl` data files are now JSON files in [`data/`](../data).*

*Note: in item 6 the numbers of two theorems follow a separate summary and not the proof text. In [proof.md](../proof.md) the case $`n=2`$ (`check_uniq2.py`) is Theorem 4, and the forward bifurcation (`check_bifcert.py`) is Theorem 5. "Size of the range not estimated" belongs to the Corollary in section 5.*

**Verdict: SOUND WITH FIXES**

Item 1 (9.5, Lemma 9.5a): SOUND. Derived independently; 2,800 evaluations at 200 random points and 60 traced curves, no violation.  
Item 2 (13.2, N0, end of 13.4, 13.5): SOUND. N0 = 3\*10^15 is enough uniformly in all rates; the largest need is 1.9465\*10^15.  
Item 3 (other changed places): correct, except 12.7(b), which implies a proved range whose proof is not in the text (short proof given in F1), and line 2 (F2).  
Item 4 (RESULT.md, CONJECTURES.md): "PARTLY" is right; the open range is misstated in three places (real 2 &lt; n &lt; 3; small gamma) (F3-F6). No disease claim. One sentence about Leung and Diekmann to add (F7).  
Item 5 (earlier fixes, plants): the required fixes are applied. check\_mono.py caught my plant; check\_n0.py MISSED one of mine (F8).  
Item 6 (public page): Theorems 1-9 can go out after F1-F7, with the programs listed below.
No theorem is wrong and no theorem loses its proof. F1 concerns a remark, F3-F6 the description of what is open.

## Item 1 (decided before opening report 3): section 9.5 and Lemma 9.5a hold

By hand: site equations at gamma = 0 (x3 = 0, sum = -b x2), (9.5.1), (9.5.2), B in (0,1], d\_k B &lt; 0, d\_Q W &lt; 0, Qdot = QR/r, series argument, etadot: all correct, no condition s >= 1 or solution used.
Use in 9.5: f1 = (F-&lt;x0 p^m>)/F+ = a11+a12 k/Y off solutions too (0.1 is an identity). Ray derivative &lt; 0 and d\_k f1 > 0 at EVERY point, so dY/dC = -(d\_C f1)/(d\_Y f1) > 0.
Ray start a11(0)+C a12(0), a12(0) > 0; ray end &lt;= 1-&lt;x0 p^m>/F &lt; 1 (x0, p >= e^{-ra}). So f1 = 1 is reached exactly on the slopes C > C0 = max(0,(1-a11(0))/a12(0)): an open, nonempty, unbounded interval.
A ray that does not reach 1 has no solution on it. Down-crossings of f2 = 1 only => at most one. -hbar f2dot/f2 = T checked.
Numerics (own code, code/mono2.py): 200 random points, rates down to 1e-6 and up to 1e6, sigma = 0 every fifth, 2,800 evaluations at 60+ digits: d p, d x0, d eta &lt; 0 on rays and in k, 0 violations.
code/f1curve.py: 60 parameter sets, 2,929 points of {f1 = 1}: f1 = G1/F+ to 6e-13, reached slopes always an upper interval (671 rays do not reach 1), no ray limit >= 1, Y increasing in C without exception, f2 = 1 crossed 25 times, only downward, at most once per set.  
Item 1 verdict: SOUND. (Optional wording fix in the end list.)

## Item 2: 13.2 constants, N0, 13.4 end, 13.5

Every line of 13.2 derived again by hand, both cases, including (13.2) (true constant e^{-1.5}/(1+e^{-1.5}) = 0.182, 0.11 is safe), (i)-(iv), the passage to H &lt;= 2b kk/(s+b+kk) for k &lt;= r and k > r. All constants are absolute;
rates enter only through kq >= 1, r > s >= 1. Own intervals (code/iv2.py): c2 = 0.0030135, c4 = 0.039508, c5 = 0.00153041, c6 = 6.1217e-4, c3 = 2.07119e-5, c8 = 0.0253804, c10 = 1.12874e-10;
needs m >= 10,618.9; 4.565e7; 2.835e11; 1.843e12; 1.9465e15. So N0 = 3\*10^15 is enough, uniformly in all rates. Case checks m >= 2 (12.2) and c2 m >= 8 hold.
Sampling the inequalities themselves (code/samp132.py, 2,565 points with m hbar = k, r > s): none fails; the constants are very generous (smallest ratio 1e4 for (iii)).
12.7 / 12.3 for h\* &lt;= k/2 derived again: F1'+(D-h)F1 >= u0 h, z'+... >= (h\*-h)v. End of 13.4: correct with 9.5a. 13.5: correct for integer n (see fixes for real n between 2 and 3).

## Item 3: other changed places

- Section 0 (names G1, G2, G3), section 5 statement, first lines of the proof of Theorem 5: correct.
- End of section 4: own computation beta = 14.29454831, spectral radius 1.00213968, so 1.00214 is right.
- 9.8(d) last line: correct (1.65e-5 for ee &lt;= 0, 1.56e-4 for ee > 0). 9.8(g): correct (true factor 3.211 &lt;= 3.25; it uses W1 &lt;= 2e-4; 0.107 &lt; 0.180).
- 11.4: correct. 12 introduction, 12.0(d): correct; E\_N[q] = Lam needs only (0.2) and m hbar = k. 12.0(e): correct. 12.1 with the monotonicity of chi: derived again in full, correct.
- 12.4(vii): 1.58 is right (1/0.63 = 1.587); the a2 formula was compared with the integral at 200 points (code/sr2.py).
- 12.7(b): says that vdot, u0dot >= 0 is missing for Q &lt; k "when k > r > s". So the reader is told that Q &lt; k &lt;= r, r > s is proved. No proof of that is in proof.md (9.2 needs r &lt;= s, 13.3 needs h\* &lt;= k/26).
  The claim is true: proof in F1; own test code/negs.py, 8,400 evaluations with Q &lt; k &lt;= r, r > s, none negative. No theorem uses it.
- Line 2: out of date after this reading, and points to a working file.

## Item 4: RESULT.md, CONJECTURES.md

Run counts: all counts quoted in RESULT.md 8 and 9 agree with the author's logs (check\_thm8, thm8\_count, thm9, thm9\_count): 7,500/10,332/4,668; 190/185; 5,500/7,672/3,328; 3,970/750; 2,236/2,076; 210/209.
No log was found for the evidence counts 9,202, 20,000, and 9,000/7,779/1,221, nor for "80 hill climbs" and "1,000 + 1,337 wide solutions": not confirmed by me.
Open range, exactly. gamma = 0: uniqueness for R0 > 1, integer 3 &lt;= n &lt; N0, rho F > sigma+mu. (Real 2 &lt; n &lt; 3: only rho F &lt;= (sigma+mu)/10, Theorem 6. RESULT.md and C1 do not say this.)
gamma > 0, n >= 2: uniqueness for R0 > 1 and nonexistence for R0 &lt;= 1, except: R0(gamma=0) &lt; 1 with small gamma; R0(gamma=0) > 1 with small gamma AND (n = 2, or rho F &lt;= sigma+mu, or n >= N0). R0(gamma=0) = 1 is not covered.
No claim about real diseases and no medical advice was found. Nothing says that Leung and Diekmann were wrong, but item 7 of RESULT.md and the FALSE line, read alone, could suggest it; F7.

## Item 5: earlier fixes and planted errors

The required text fixes of report 1 (1-7), report 2 (1-4) and report 3 (1-4) are applied and correct. B1 fix 5 (branch counters, dropped rays counted, identity (0.1) for G1) is present in check\_thm8.py,
check\_thm8\_count.py, check\_thm9\_count.py, check\_limit.py.
Plants (scratch copy, one at a time):

- check\_mono.py, 6 plants: Q-dependence of B replaced; sign of dQ; size of dQ; sign of the k term in etadot; F; exponent of p in f1. All 6 caught.
- check\_n0.py, 7 plants: c6, c3, c8, c10, the 1/18, N0 = 1.9e15: 6 caught. MISSED: the factor 1.25^2 dropped in the case kq = r. The need falls to 1.246e15 and the program still prints ALL PASS, because its last
  assertion only asks for > 10^15. So an error that makes this need smaller by a factor up to 1.9 is not seen. The value in the file is right (own intervals, item 2). With F8 the same plant is caught (tested).
- check\_n0.py checks the arithmetic only, as its header says. The inequalities of 13.2 rest on the hand proof (read twice now) and on sampling.  
Checkers run unmodified in the scratch copy with new seeds: check\_nonexist, uniq2, bifcert, g2, remark, n0, mono, matrix, bif, bif\_conv, range, range2, thm8, thm8\_count, thm9, thm9\_alg, thm9\_count, limit: all pass.
check\_thm9\_alg.py stops with an IndexError when no seed is given (F9). check\_matrix.py takes about 5.5 minutes on 4 cores.

## Item 6: public page

Theorems 1-9 can go out after F1-F7. Suggested label: "read by AI referees, not peer reviewed". Theorem 9 only together with the sentence that no realistic n is covered. Theorem 4 with "size of the range not estimated".
Must go with the proofs (a proof depends on them): code/check\_nonexist.py + data/lamk0.pkl, lamk1.pkl, critk.pkl (Theorem 3); code/check\_uniq2.py + data/uniq2.pkl (Theorem 5; it imports check\_nonexist.py);
 code/check\_bifcert.py + data/crit.pkl, lamx.pkl, bifw.pkl (forward bifurcation, Theorem 4); code/check\_g2.py (item 7); code/check\_remark.py (remark in 4); code/check\_n0.py (N0).
Should go (cited as tests): check\_mono.py; check\_matrix.py + sim.py; check\_bif.py, check\_bif\_conv.py + bifg.py; check\_range.py, check\_range2.py; check\_thm8.py, check\_thm8\_count.py; check\_thm9.py, check\_thm9\_alg.py,
 check\_thm9\_count.py; check\_limit.py; planted.sh with a plain replacement for run.sh.
Leave out: search programs and working files. Better convert the .pkl files to JSON or
text: loading a pickle from a stranger can execute code. Evidence counts without a program or log (item 4) should be left out or shipped with their program.

## Fixes, exact text

F1 proof.md 12.7(b). OLD: "(b) vdot, u0dot >= 0 for Q &lt; k when k > r > s, which by 9.5a is needed only at solutions."  
 NEW: "(b) vdot, u0dot >= 0 for Q &lt; k when k > r > s, which by 9.5a is needed only at solutions. (For Q &lt; k &lt;= r and r > s they hold at every age: in the notation of 13.3, as long as tau >= 0 one has z >= 0, so b u0 tau &lt;= h
 and (k-Q)b u0 tau &lt;= (k-Q)h &lt; (k-Q)k &lt;= kR, while S1 = sg th Q+k(R+(r-k)rr) >= kR. So N1' > -sg N1 and N1(0) = th Q >= 0, hence N1 > 0 for a > 0 and tau stays > 0.)"  
F2 proof.md line 2 to 3. OLD: from "Three referees have read this text" to "read by the author only." NEW: "This text was read by AI referees, each section by at least one, and the parts changed after the first
 reports by a further one. It has not been peer reviewed." (Only once F1-F9 are in.) Same replacement for the first paragraph of RESULT.md after the title.  
F3 RESULT.md, status. OLD: "NOT settled: uniqueness for gamma = 0, 3 &lt;= n &lt; 3\*10^15, rho F > sigma+mu;" NEW: "NOT settled: uniqueness for gamma = 0, integer 3 &lt;= n &lt; 3\*10^15, rho F > sigma+mu (for non-integer
 2 &lt; n &lt; 3 only rho F &lt;= (sigma+mu)/10 is covered);"  
F4 RESULT.md, status. OLD: "(except for unquantified small gamma)" NEW: "(except for unquantified small gamma in the cases of item 10)"  
F5 RESULT.md, Open. OLD: "when 3 &lt;= n &lt; 3\*10^15" NEW: "when n is an integer, 3 &lt;= n &lt; 3\*10^15,"; OLD: "except for unquantified small gamma (item 10)" NEW: "except for unquantified small gamma in the cases of item 10".  
 proof.md 13.5. OLD: "3 &lt;= n &lt; N0 = 3\*10^15" NEW: "integer 3 &lt;= n &lt; N0 = 3\*10^15".  
F6 CONJECTURES.md C1. OLD: "(proved: n = 2; rho F &lt;= sigma+mu; n >= N0 = 3\*10^15)" NEW: "(proved: n = 2; n >= 3 with rho F &lt;= sigma+mu; 2 &lt; n &lt; 3 only with rho F &lt;= (sigma+mu)/10; n >= N0 = 3\*10^15)".
 As it stands C1 claims real 2 &lt; n &lt; 3 with (sigma+mu)/10 &lt; rho F &lt;= sigma+mu as proved, which it is not.  
F7 RESULT.md item 7. OLD: "So Krasnoselskii's conditions fail for G2." NEW: "So Krasnoselskii's conditions fail for G2. This does not contradict Leung and Diekmann: they described the attempt in their Appendix 2 as
 unsuccessful and stated the result as a conjecture."  
F8 check\_n0.py last line. OLD: "assert lo(case['kq = r'])>10\*\*15;" NEW: "assert lo(case['kq = r'])>I('1.9e15').b;"  
F9 check\_thm9\_alg.py line 4. OLD: "default\_rng(int(sys.argv[1]))" NEW: "default\_rng(int(sys.argv[1]) if len(sys.argv)>1 else 1)"  
Optional: 9.5. OLD: "over an interval of slopes, and f2" NEW: "over an interval of slopes (all C > max(0,(1-a11(0))/a12(0)); on the other rays f1 &lt; 1 and there is no solution), and f2"  
Optional: CONJECTURES C3, after F1. OLD: "for all rho F+ when rho F &lt;= sigma+mu;" NEW: "for all rho F+ when rho F &lt;= sigma+mu; for rho F+ &lt; k &lt;= rho F;"

## Not checked

Sections outside items 1 to 5 (left to the earlier referees); the quotation of the paper's text beyond what was quoted to me; novelty; the evidence counts named in item 4.
F1's new text was written by this referee and has had no second reading.
