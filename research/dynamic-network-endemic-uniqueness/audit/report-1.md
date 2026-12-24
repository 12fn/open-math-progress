# Referee report 1: sections 0 to 8 and 10

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*

*Edited before publication: local paths, names of working files and process details were removed or replaced, and the layout was adapted. The findings were not changed. The referee is an AI agent (Claude), "the author" is the AI agent that wrote the proofs. Programs in `code/` that the referee wrote are not published. Programs of the author that the report places in `code/` are now in [`checks/`](../checks), and the `.pkl` data files are now JSON files in [`data/`](../data).*

**Verdict: SOUND WITH FIXES** (sections 0-8 and 10 of proof.md; sections 9, 11, 12, 13 were NOT read by this referee)

No mathematical error found in this part. The fixes are to text only.

## One line per item

| Item | Verdict | How |
|---|---|---|
| Section 0, fixed point problem = (4.35) | correct | derived by hand from the arXiv text (4.1)-(4.35); 9 full host-type simulations |
| R0 = spectral radius of DG(0) | it IS their R0 (4.30), not only on the same side of 1 | by hand; also the integral of their kernel (4.34) numerically, 12 sets, relative difference 2e-16 |
| (0.1), (0.2) | correct | proved again by hand |
| Matrix form, section 1 | correct | proved again by hand; DG(0) by finite differences, 12 sets, 7e-11 |
| Theorem 1 (existence) | correct | proved again by hand |
| Theorem 2 (n = 1) | correct | proved again by hand |
| Theorem 3 (none for R0 &lt;= 1, gamma = 0) | correct | argument by hand; T\_0..T\_5, C, N1 derived symbolically by own program |
| Certificate of Theorem 3 | correct | own exact check with my polynomials |
| Remarks after Theorem 3 | one number too low (fix 1) | computation only |
| Corollary, section 5 | correct | proved again by hand |
| Theorem 4 (n = 2, gamma = 0) | correct | argument by hand; a, d, E, J derived symbolically |
| Certificate of Theorem 4 (3887 coefficients) | correct | own exact check |
| Formula of section 7, gamma >= 0 | correct | derived again by hand; 42 sets against small solutions, worst relative difference 3.3e-5 |
| Theorem 5 (forward, gamma = 0, real n > 1) | correct | own symbolic derivation; both identities proved, not sampled |
| Certificate of Theorem 5 (5522 coefficients) | correct | own exact check |
| Section 8, two counterexamples | correct | own exact fractions, plus integration of the equations |
| Section 10 | n = 2 and R0 &lt; 1 parts correct; n >= 3 with R0 > 1 depends on sections 9, 12, 13 | by hand |

Publish as theorems today: 1, 2, 3, the Corollary, 4, 5, the two counterexamples, and section 10 for (R0 &lt; 1, n >= 2) and (R0 > 1, n = 2).
Only "claimed, not verified" as far as this audit goes: section 10 for n >= 3 with R0 > 1, and everything in sections 9, 11, 12, 13.
Only "numerical evidence": every statement on uniqueness or on the sign of h for gamma > 0 that is not "gamma small".

## 1. The model

- (4.35) has unknowns (F+, F\*, Lambda-), as in section 0. n and n-1 stand in the same places. The inner time integral is (s/D)(1/(1+gamma) - 1/(1+gamma+D)) = s/((1+gamma)(1+gamma+D)), as used.
- The paper defines G2 as F - &lt;x0 p^{n-1}> - G1; section 0 defines it by the weight 1-e^{-gamma t}. By (0.1) these are equal.
- One harmless difference: at F- = 0 the paper's G3 is 0/0; section 0 cancels F-. Every fixed point has F- > 0, so no solution is gained or lost.
- gamma = 0 is their Appendix B problem (B.3): F\* = 0, two unknowns.
- Admissible set: theirs, F+, F\* >= 0, F+ + F\* &lt;= F, 0 &lt;= Lambda- &lt;= n-1.
- Full system of host types (own program full.py; states (d; k0..k3), rates from the description, F not imposed): n = 2 with 2 sets gamma = 0 and 2 sets gamma > 0, n = 3 with 2 and 3. The steady state satisfies E = G(E) to 5.2e-11 or better, F agrees to 9 digits, and S-I partnerships counted from both sides agree.

## 2. Sections 1-3

- Theorem 1: E\_t is positive because of the term t e; B is continuous at 0 with positive entries, so u.z\_t >= (1-t)(1-d\_t) R0 u.z\_t excludes the limit 0; C is compact and G continuous also at F- = 0 (eta = E x0 > 0). For gamma = 0 the face F\* = 0 is mapped into itself. Complete.
- Theorem 2: the solution of N(F+) = 1 is automatically admissible: F+ + F\* = F - &lt;x0> &lt; F.

## 3. Theorem 3

- A &lt; A\~ needs p^{n-2} &lt;= 1, hence n >= 2; x0 &lt;= xf from x0' &lt;= -D x0 + s. The step to m\* uses that all entries are nondecreasing in m and a22 is proportional to m. From det >= 0 and trace &lt; 2 both (real) eigenvalues are &lt;= 1.
- C (94 terms), N1 (23), T\_j (470, 537, 465, 368, 263, 165 terms) come out of my symbolic derivation identical to theirs up to the sign of C. All denominators have positive coefficients.
- "6 random points": numerators and denominators are drawn from 1..2^61 and the degrees are far below 2^10, so a false identity would pass with negligible probability; but that is not a proof. My derivation is one, so the question is closed.

## 4. Theorem 4

- (c) follows because a 7 x 7 minor with the solved moment rows equals a combination of the residuals e1, e2. (d) needs no more than what is written: solutions at R0 > 1 cannot reach 0 (R0 would be 1), cannot reach the rest of the boundary (v > 0, F- = &lt;x0p^{n-1}> > 0, Lambda- &lt; 1), are nondegenerate, so N(beta) is locally constant; R0 - 1 has at most one zero in beta and it is simple.
- B0, B1, B2 agree with my own; the argument "B2 >= 0 implies B1 > 0" checked by hand and the 14 positive coefficients by their program.

## 5. Sections 5, 7, 8, 10

- Theorem 5: H - G/(Dn W V^2) has numerator divisible by C, and identity (i) holds exactly, so both sampled identities are proved.
- Section 10 if sections 9, 12, 13 fall: what stays is R0 &lt; 1 for every real n >= 2, and R0 > 1 for n = 2. Nothing on R0 > 1 stays for n >= 3, except existence (Theorem 1).

## 6. Search for a counterexample (evidence only)

- Bifurcation number h at 90,465 random critical points with gamma > 0 (rates e^-9..e^12, n up to about 8,000) and 12 climbs: h &lt; 0 always. Its positive part never exceeded 0.500000 of its negative part.
- 7,667 solution branches with gamma > 0 followed by arclength from R0 = 1 up to beta = e^7 times its critical value: beta increased along every one (no turning back).
- 2,845 parameter sets with gamma > 0, 10 Newton starts each: 1,352 with R0 &lt; 1, no solution; 1,493 with R0 > 1, one solution in 1,490 and none found in 3. A solution exists there by Theorem 1, so those 3 are failures of my solver.
- A first version of the branch follower lost most branches early; its output was discarded.
- This misses solutions on separate branches that no start reached.

## 7. Planted errors

17 single errors in scratch copies (5 in check\_nonexist.py, 5 in check\_uniq2.py, 4 in check\_bifcert.py, 3 in check\_g2.py: changed coefficients, changed multipliers, wrong rates in the model part). All 17 were caught. The unchanged programs all pass.
check\_uniq2.py imports check\_nonexist.py, which prints "ALL OK" on import; that line appears even when check\_uniq2.py then fails.

## 8. Required fixes (old -> new)

1. proof.md section 4, last line.  
   OLD: For gamma > 0 the inequality rho(A\~(k)) &lt;= 1 is FALSE (up to 1.0017 at R0 = 1), so this proof does not extend.  
   NEW: For gamma > 0 the inequality rho(A\~(k)) &lt;= 1 is FALSE (for example 1.00213 at R0 = 1 for n = 2, sigma = 0.0025, gamma = 3.874, rho F = 9100, beta = 14.2945, k = beta/100), so this proof does not extend.  
   CONJECTURES.md, OLD: (value 1.00165 at R0 = 1)<br>NEW: (value 1.00213 at R0 = 1)
2. proof.md section 7, proof of Theorem 5 (two different polynomials are both called C).  
   OLD: Write v = (c,1), z = sigma, m = n-1. As in section 4, A(0)v = v means C(r,z,b,c) = 0 and  
   NEW: Write v = (c,1), z = sigma, m = n-1 (in section 4 the vector was (1,c), so the polynomial C below is not the C of section 4). Then A(0)v = v means C(r,z,b,c) = 0 and
3. proof.md section 0.  
   OLD: The fixed point problem (4.35) is E = G(E) with (inner time integral done)  
   NEW: The fixed point problem (4.35) is E = G(E), G = (G1, G2, G3) for (F+, F\*, L), with (inner time integral done; section 8 uses the paper's Appendix B name G2 for the L component)
4. proof.md section 5.  
   OLD: For small t > 0 there is exactly one nontrivial solution. Proof.  
   NEW: If R0(q(t)) > 1 for t > 0, there is exactly one nontrivial solution for small t > 0. Proof.
5. RESULT.md item 4.  
   OLD: exactly one nontrivial solution for R0 slightly above 1 (size of the range not estimated).  
   NEW: exactly one nontrivial solution just above R0 = 1 on every analytic parameter path that crosses R0 = 1 with nonzero speed (size of the range not estimated, and it depends on the path).
6. RESULT.md item 10.  
   OLD: 10. Small gamma > 0 (size not estimated): R0 &lt; 1 gives  
   NEW: 10. Small gamma > 0 (how small depends on rho, sigma, beta, n and is not estimated; R0 is the value at gamma = 0): R0 &lt; 1 gives
7. RESULT.md header.  
   OLD: All proofs are hand proofs by one author; the programs test them at sampled points and do not replace a reader.  
   NEW: Theorems 3, 4 and 5 rest on computer algebra certificates that are checked in full with exact arithmetic; the other proofs are by hand, and for them the programs only test sampled points.  
Optional: in check\_nonexist.py put the closing prints under if \_\_name\_\_=='\_\_main\_\_'.
No statement about real diseases found in RESULT.md or in my sections. RESULT.md items 1-7 claim no more than is proved once fix 5 is made.

## Not checked

Sections 9, 11, 12, 13 and RESULT items 8, 9; novelty; the published journal version (only arXiv 1601.05249 was read); stability; the search programs in code/ other than the four named, check\_bif.py and sim.py (both rerun, pass).
check\_matrix.py was also rerun: passes on 25 fixed points, worst relative error 6.5e-10.
