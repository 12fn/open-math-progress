# Referee report: Rosenberg's revised adaptive-walk bound

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*

**Verdict: SOUND WITH FIXES.** The mathematics is correct. I found no fatal issue and no error in any step of proof.md. The Lean compiles and says what it is claimed to say. The fixes concern credit and framing in README.md, plus two sentences in proof.md.

## 1. Source and fairness

Read from the Stanford PDF, with p. 22 also checked as a rendered image.

| Question | Finding |
|---|---|
| Quotation | Exact, up to typography. It is on p. 22, PDF page 6, in section 5. |
| (i) | "The limit as N → ∞ of the proportion of points in A^N that are local optima, or lim p0(N) equals zero." Paraphrased correctly. |
| (ii) | "The fitnesses of all points in A^N are identically distributed." Paraphrased correctly. It asks for equal marginals only, not independence. |
| (iii) | "The correlation coefficient for the fitnesses of two randomly chosen adjacent points is nonnegative." Paraphrased correctly. |
| Local optimum | Strictly fitter than every neighbor, with adjacent fitnesses assumed unequal and fitness in [0, ∞). The construction meets all of this. |
| Steps | Length is L in Y(0), ..., Y(L), so a start at a peak has length 0. Rosenberg's Lemma 2 counts it that way. |
| Mean | L(S, ~, f, Q) is defined for a fixed f with a random start. A "class of landscapes" is a random field (p. 17). The main construction has the same mean in every realization, so both readings are covered. |
| Adaptive algorithm | Any rule that moves to neighbors and stops at the first local optimum. **It need not be greedy, short-sighted or even uphill.** See 1b. |

### 1a. Is it a fair counterexample?

**Yes. It satisfies the conjecture as stated, using the greedy algorithm the paper is about.** It does use a real weakness in the conditions, which the write-up should name.

*Condition (ii) has almost no force.* Take any fixed landscape f and a uniform random word Z. The field f(x+Z) has identical marginals, and its walk length from a uniform start has the same law as for f. The pooled adjacent covariance becomes the within-landscape covariance of f. So (ii) can be met by hiding where the pattern sits. Each realized landscape still has a planted, perfectly regular set of peaks. The positive correlation in the main example comes from one site of large effect, and that site has no influence on walk length.

*Would Rosenberg reject it?* They could say it is not the kind of landscape they had in mind. Their abstract calls the conditions "characteristic of more commonly studied fitness landscapes", and they mention NK landscapes. They could not fairly say it breaks their conditions. Their own refutation of Orr (Proposition 5) uses the same sort of planted pattern, a sum of letters modulo A. Section 5 of proof.md also answers most of the complaint, because there adjacent fitnesses are independent and, at lengths 2^k−1, every single closed neighborhood is i.i.d.

*Honest framing.* Conditions (i)–(iii) are too weak to force e−1. The result says nothing against e−1 for NK or other standard models, and does not suggest that natural landscapes behave this way.

### 1b. The literal wording fails more cheaply

Rosenberg's definition allows an algorithm that sees the whole landscape. On the ordinary **i.i.d.** landscape, which satisfies (i)–(iii), walking straight to the nearest peak has limiting mean **1+1/e ≈ 1.368 < e−1**. Proof for the binary cube, with D the distance from the start to the nearest peak:

* P(D=0) = 1/(n+1) → 0.
* Let W count the peaks among the n neighbors of the start. Any j of these neighbors share only O(j²) vertices of their neighborhoods. Dropping shared vertices gives the upper bound (n−O(j²))^(−j) for the chance that all j are peaks. Conditional on each beating its private neighbors, a shared vertex wins with chance O(1/n), which gives the matching lower bound. So every factorial moment of W tends to 1, W tends to Poisson(1), and P(D≥2) → 1/e.
* The sphere of radius 2 has about n/2 peaks in expectation with variance O(n), so P(D≥3) = O(1/n). The sphere of radius 4 has order n³ expected peaks with variance O(n⁴), so P(D≥5) = O(1/n²). Both use the fact that peak events at distance 3 or more are independent, and at distance 2 have joint probability at most 1/(n−1)².
* Since D ≤ n, E D = P(D≥1) + P(D≥2) + o(1) → 1+1/e.

Simulation agrees (iid_lookahead.log). At n=23, greedy gives 1.60 and nearest peak 1.30, both still rising toward 1.718 and 1.368. Requiring every step to be uphill gives 1.31 at n=23; I did not prove a limit for that version.

This does not harm the claimed result. It makes the greedy example more important, since that is the reading on which the conjecture was not already false. A knowledgeable reader will notice the point, so the write-up should say it first.

## 2. The proof, step by step

| Step | Result |
|---|---|
| §1 fibers, independence, domination | Correct for every n≥7, including repeated columns. All m−1 nonzero columns occur because m−1≤n. |
| §1 bit balance in each fiber | Correct. The positions i, j, l are distinct, and k≥2 suffices. |
| §2 identical marginals | Correct. x+Z is uniform and independent of the fair bit T(x), for each x. |
| §2 no ties, peak set, one step | Correct. Peaks score at least 2 and all others below 1.01. |
| §3 fixed-edge covariance | Correct. It is at least 5/28 − 0.26² > 0. |
| §3 within-landscape covariance | Correct. The raw value is (1−2/n)/4 − 4p², at least 13/112, and offsets cost less than 0.0152. |
| §4 permutation, translation and jitter | Correct. |
| §5 lemma | Correct. The stopping depth is a stopping time, so the refreshed digits preserve the joint law. |
| §5 general alphabet | Correct, including composite q via the Chinese remainder theorem. |
| General lower bound of 1 | Correct and complete, but it is Rosenberg's Lemma 2 and is not credited. |
| Sharpness | Correct. Means are below 1 at every finite n; 1 is the limit and the smallest possible liminf. |
| Appendix offset formula | Correct. |

Extra observation: in the main construction the adjacent correlation coefficient (before offsets) tends to 1 as n grows, from 0.169 at n=7 to 0.968 at n=1000. Requiring strong positive correlation would therefore not rescue the bound either.

## 3. Issues

### Fatal

None.

### Must fix

**M1. Credit Rosenberg for the lower bound and the shape of the example.** The step "at least one from every nonpeak, so the mean is at least 1−r" is Rosenberg's Lemma 2 (p. 20). Rosenberg's Proposition 5 example already colors words by a sum modulo A, makes one color the peak set and has every other word one step away. The new part is using many checks so that the peak fraction vanishes, plus the correlation and marginal repairs.

In README.md, replace "Conversely, no algorithm can finish in zero steps from a nonpeak, so condition (i) alone forces a liminf of at least 1." with:

> Conversely, Rosenberg's Lemma 2 says that the mean is at least one minus the peak fraction, for any algorithm. Condition (i) therefore forces a liminf of at least 1.

In README.md, replace "Rosenberg already disposed of Orr's original formulation." with:

> Rosenberg already disproved Orr's original formulation. Our example extends the one in Rosenberg's Proposition 5, which colors words by the sum of their letters modulo the alphabet size and makes one color the peaks. The peak fraction there stays constant. We use several such sums at once so that it tends to zero, then add a term that makes adjacent fitnesses positively correlated.

In proof.md, replace "Every adaptive algorithm must take at least one step from every nonpeak. Consequently its conditional mean in a landscape with peak fraction \(r\) is at least \(1-r\)." with:

> By Rosenberg's Lemma 2, every adaptive algorithm has conditional mean at least \(1-r\) in a landscape with peak fraction \(r\), since it must take at least one step from every nonpeak.

**M2. Say how condition (ii) is met and what that means.** In README.md, replace "There is no claim that the entire random field is i.i.d., or that a specific biological model such as an NK landscape violates the bound." with:

> **What this does and does not show.** The example meets the three conditions as written, but it is artificial. Every realized landscape contains a regular planted pattern of peaks. The fitnesses are identically distributed only because the position of that pattern is random. This trick works for any landscape without changing its walk lengths, so condition (ii) is a weak requirement. The lesson is that conditions (i)–(iii) are too weak to force \(e-1\). We do not show that NK landscapes, or any other standard model, violate the bound, and the whole random field is not i.i.d.

**M3. State the role of the algorithm.** After "otherwise chooses the highest-fitness one-letter neighbor." add:

> Rosenberg's definition of an adaptive algorithm is broader. It allows a rule that sees the whole landscape and need not move uphill at each step. With that freedom the bound already fails for independent fitnesses, where walking to the nearest peak takes \(1+1/e\approx1.37\) steps on average in the limit. Our example does not use this freedom. It uses the greedy rule, for which independent fitnesses give exactly \(e-1\) in the limit.

If this is added, include the short proof from 1b above in proof.md.

**M4. The second construction does not meet (iii) within a single landscape.** Its adjacent fitnesses are independent across the random field. The expected within-landscape covariance equals minus the variance of the landscape average, so it is strictly negative (all 55 sampled landscapes were negative). proof.md only says it "does not assert a spatial sign". The strong reading is thus proved for the binary alphabet only.

In README.md, replace "The proof also gives a separate construction with independent adjacent fitnesses for every fixed alphabet size." with:

> The proof also gives a separate construction, for every fixed alphabet size, in which adjacent fitnesses are independent over the random field. Within one realized landscape of that second kind the correlation is slightly negative on average, so it covers only the random-field reading of (iii). The main binary construction covers both readings.

In proof.md §5, replace "It does not assert a spatial sign for individual realizations." with:

> Within a single realization the expected edge covariance is minus the variance of the landscape average, hence negative, so this construction does not satisfy the within-landscape reading of (iii).

**M5. The title states something known since 2005.** Rosenberg's own example averages 1/2 on the binary alphabet. Replace the title with:

> # Rosenberg's conditions do not force adaptive walks to average \(e-1\) steps

**M6. Remove internal references and disclose the AI origin.** An outside reader cannot know what "the supplied scout proposal", "its NOVELTY audit" or "the supplied jitter construction" are, and nothing says an AI produced the work.

In README.md, replace "The binary idea and probe cases here came from the supplied scout proposal. The verification builds on its NOVELTY audit." with:

> This work was produced by AI systems. One proposed the binary construction and the test lengths and made a first literature search. Another wrote the proof, the Lean formalization and the checks.

In README.md, replace "verifies the supplied jitter construction and treats" with "also checks a version with continuous random offsets, and treats". In proof.md, replace the heading "The original randomization in the question" with "A version with continuous offsets", delete "For completeness, " and capitalize the next word, and replace "Thus the supplied continuous construction also works." with "Thus the continuous version also works." In PRIOR_WORK.md, replace "The supplied scout proposal already contains" with "An earlier AI-generated proposal in this project already contains", and replace the other uses of "supplied NOVELTY audit" and "supplied audit" with "earlier AI literature search".

### Optional

**O1.** Quote the three conditions verbatim, since everything turns on them. Replace the sentence starting "The conditions require (i)" with:

> The conditions are: "(i) The limit as \(N\to\infty\) of the proportion of points in \(\mathbb A^N\) that are local optima, or \(\lim_{N\to\infty}p_0(N)\) equals zero. (ii) The fitnesses of all points in \(\mathbb A^N\) are identically distributed. (iii) The correlation coefficient for the fitnesses of two randomly chosen adjacent points is nonnegative."

**O2.** Complete the general-alphabet family at small lengths. At the end of proof.md §5 add: "For \(n<q-1\) use independent continuous uniforms, as in §3."

**O3.** Add to README.md: "In the main construction the correlation between adjacent fitnesses tends to 1 as the length grows, so asking for strong positive correlation would not restore the bound."

**O4.** The Lean `steps` is a 0/1 candidate certified afterwards by `greedyLength`. This is correct and disclosed, but indirect. AuditWalk.lean beside this report defines walks of arbitrary length inductively and proves that any greedy length function has mean 1 − 1/2^⌊log₂(n+1)⌋. It can be adopted if wanted.

**O5.** The eleven corruption tests alter only the length-7 record or the number of records. That is adequate, because the checker recomputes everything.

## 4. Independent checks

* **audit_check.py, log audit_check.log, all passed.** It shares no code with the author. Walks are simulated by a generic greedy routine that knows nothing of the code. Column order and offsets are random.
  * Lengths 7, 8, 9, 10 and 11 (four of them non-Hamming): the **entire** probability space, up to 45,056 landscapes. Peak set, mean, no ties, equality of the full marginal law at every word, covariance of every fixed edge, and within-landscape covariance in every realization. Exact integer and rational arithmetic.
  * Lengths 12, 13, 14, 15, 16 and 18: 12 random landscapes each, exact, without the marginal and fixed-edge checks.
  * Every raw covariance in the RESULT table, and the appendix formula, exactly.
  * Section 4 at n=7: all 5040·128 transformations. Marginals agree and every fixed edge has raw covariance exactly 13/112.
  * Section 5: exact joint digit law for small cases, and coloring plus walks for q = 2, 3, 4, 6.
* **First run:** audit_check-run1-own-overflow-bug.log stops at n=16 because of an integer overflow in my script. It was not a failure of the claim. The fixed script passes with warnings treated as errors.
* **iid_lookahead.py**, log iid_lookahead.log: Monte Carlo support for 1b.
* **Lean:** compiled in lean-copy with Lean 4.33.1 (lean-build.log). No sorry, admit, native_decide or added axiom. Both reported theorems use only propext, Classical.choice and Quot.sound. The statement matches the text: tail n≥7, equality of all test-function averages, strict covariance inequalities on both readings, uniform mean 1−p(n), and the gap at ε=1/2. It does not state the negation of the conjecture, Pearson correlation, the general lower bound, or section 5. faithfulness.md says so.
* **AuditWalk.lean**, log lean-audit-extra.log: my addition, same three axioms. It also proves that any adaptive walk from a nonpeak has length at least 1.
* **Author's package:** the full check.sh passes in a scratch copy with exit code 0 (author-check-replay.log).
* **Citations:** Park, Neidhart and Krug p. 11 and the 2026 review p. 21 say what PRIOR_WORK.md reports. The 2003 Orr reference is correct.

## 5. Not checked

* Orr (2003) itself. I confirmed its bibliographic record only and relied on Rosenberg's quotation.
* Complete novelty. Two web searches and the Semantic Scholar citation titles showed no earlier settlement. OpenAlex refused with a rate limit and Europe PMC returned 403; I did not retry. I did not repeat the author's search of AI-math sites.
* The full text of the other citing papers.
* The marginal law and fixed-edge covariance by computation beyond n=11. The proof and Lean cover these.
* The follow-up claims in ESCALATION.md, beyond a quick read of the radius-two bound, which looks right.
* Whether the 1+1/e observation in 1b is already in the literature. Do not claim it as new.
