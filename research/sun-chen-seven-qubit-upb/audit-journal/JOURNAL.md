# Journal check: Sun & Wang, QIP 23(5):191 (2024), Theorem 11(ii) vs. our 5→2 one-way protocol

**Date:** 20 December 2026. **Sources read:** the open supplement only, cited by its printed page numbers (PDF page + 10).
**Verdict: (b), provisional.** The property the journal *names* in its Theorem 11(ii) claim is weak local indistinguishability. From the way the supplement uses that term, it is a disjoint-split ("one side orthogonal") property. Our realization satisfies that property, and our protocol does not contradict it. Two things in the same text *are* contradicted by our protocol: Appendix G's own proof sentences, which are written at the ordinary-LOCC level, and its closing "7-qubit nonlocal" conclusion, if the main text's Definition 8 uses standard local irreducibility. The verdict stays provisional because Definitions 8 and 10 and the statement of Theorem 11 are in the paywalled main text, which I could not read.

## Sources

- Journal article: Yize Sun, Baoshan Wang, "The construction and weakly local indistinguishability of multiqubit unextendible product bases", *Quantum Inf. Process.* 23, 191 (2024), [doi:10.1007/s11128-024-04379-w](https://doi.org/10.1007/s11128-024-04379-w). Crossref gives the publication date as 2024-05-14.
- The main text was **not accessible**. Springer served a JS "Client Challenge" page, and ResearchGate returned 403. Semantic Scholar marks the paper CLOSED with the abstract elided by the publisher. OpenAlex reports `is_oa: false`. Further attempts on paywalled mirrors were stopped by the session's permission policy, so I made none.
- Abstract: I have only a search-engine paraphrase, not a verbatim copy: "The UPB is weakly locally indistinguishable in the bipartite systems of two (three) qubits and five (four) qubits, respectively", applied to secret sharing. **This is not a verified quote.**
- Supplement (open): [ESM PDF](https://static-content.springer.com/esm/art%3A10.1007%2Fs11128-024-04379-w/MediaObjects/11128_2024_4379_MOESM1_ESM.pdf), 21 PDF pages, printed pp. 11–31. Appendix F (proof of Theorem 9) is on pp. 21–23. Appendix G (proof of Theorem 11) is on pp. 22–29. Appendix H (proof of Theorem 12, the graph-theoretic version) is on pp. 29–31.
- Transcription note: the text was extracted with `pdftotext`, which drops overbars. Where the paper writes S and S̄ (complement), the extract shows both as `S`. I have written S̄ only where the bar is forced by the text: "S or S̄-orthogonal", and C_S̄ as the complement system. No copy of either paper is saved here.

**Same set of states.** Journal (G2), p. 23, lists the 11 vectors |φ1⟩…|φ11⟩. I compared them entry by entry with the (B1) transcription in `../audit-adjudication/adjudicate.py`, and they are **identical**. The journal's Φ is therefore the preprint's 11×7 UOM, and our integer realization is a faithful instance of it.

## 1. Verbatim quotes

### 1a. Definitions present in the supplement (Appendix G(ii), p. 23)

> "(ii) We introduce some definitions of distinguishability. A set of orthogonal states is locally distinguishable if there exists a sequence of LOCC distinguishing the states. A measurement performed to distinguish a set of orthogonal states is called an orthogonality-preserving measurement if the states remain orthogonal after the measurement. Local distinguishability sufficiently ensures local reducibility [38]."

These are the only definitions in the supplement. "Locally distinguishable" means **ordinary LOCC**. The supplement never defines **"weakly locally (in)distinguishable"**, "locally reducible" or "multiqubit nonlocal". It cites "Definition 8" and "Definition 10" from the main text, which I could not read.

### 1b. How the supplement uses "weakly locally (in)distinguishable" (indirect evidence for Definition 10)

- App. F, p. 21: "The ”only if ” part holds by the definition of weakly local distinguishability."
- App. F, p. 21: "If W is weakly locally distinguishable, then it is locally reducible and can be split into two disjoint subsets A and B, where W = A ∪ B, A ∩ B = ∅, |A|, |B| ≠ 0. (F4)"
- App. F, p. 21: "Using Definition 10 and the fact that W is locally reducible, we may assume that A and B are G or Ḡ-orthogonal."
- App. F, p. 21: "Because |0⟩ ⊗ U and |1⟩ ⊗ V are not locally reducible, they are weakly locally indistinguishable."
- App. F (ii.a.i), p. 22: "In U1 or U2 , there exist at least two product vectors and they are not G or Ḡ-orthogonal. Otherwise, |0⟩ ⊗ U is weakly locally distinguishable."
- App. H, p. 29: "We may assume that the product vectors of K are weakly locally distinguishable on system ⊗j∈{6,7} Cj . Then we obtain that K can be split into two disjoint subsets P and Q and the elements of P are orthogonal to that of Q."

Every use ties "weakly locally distinguishable" to a split of the set into two **disjoint**, nonempty subsets that are mutually orthogonal on one named side (G- or Ḡ-orthogonal), possibly iterated. No use admits general POVMs.

### 1c. The theorem replacing preprint Theorem 3

I could not read the statement of Theorem 11 itself, because it is in the main text. The supplement shows what (ii) asserts:

- App. G, p. 22, heading: "Appendix G: The proof of Theorem 11". Part (i) is the 4-qubit CUPB of size six. Part (ii) covers the 11-state 7-qubit set Φ.
- p. 23: "First, we show that the set Φ is weakly locally indistinguishable in two qubits and five qubits."
- p. 26: "Thus, we obtain that the set Φ is weakly locally indistinguishable on systems CS and CS̄ when S = {m, n}." and "The following is shown Φ is weakly locally indistinguishable in three qubits and four qubits."
- p. 29 (closing; quoted in §3).
- App. H, p. 31: "From Definition 8 and (i), (ii), we obtain 7-qubit CUPB of size 11 is 7-qubit nonlocal. Thus the result is the same as that in Theorem 11 by using a graph-theoretic proof."

Theorem 11(ii) therefore claims, for Φ, weak local indistinguishability on every 2|5 and 3|4 cut and, via Definition 8, "7-qubit nonlocality". The preprint's Theorem 3 claimed plain local indistinguishability, and only on 2|5 cuts. The 3|4 claim is new in the journal.

### 1d. The key step of Appendix G (p. 23, then p. 24)

> "If the set Φ is locally reducible, then the set Φ can be splited into two disjoint subsets P and Q such that the elements of P are orthogonal to that of Q on system CS , where P ∪ Q = Φ." (p. 23)

> "We assume that the set Φ is locally distinguishable on systems CS and CS̄ . Then it is locally reducible. We obtain that the set Φ can be split into two disjoint subsets P and Q on system CS or CS̄ ." (p. 24)

Cases (a) and (b.i)–(b.v) then rule out every such split. The 3|4 part repeats the step on p. 26: "We assume that the set Φ is locally distinguishable on systems CS and CS̄ . Then it is locally reducible. … by using Definition 10, we explore two cases (i) and (ii) in terms of the split of Φ". The same step appears in part (i) for the 4-qubit set, p. 22: "If the 4-qubit CUPB of size six is not 4-qubit nonlocal, then there exists a bipartition such that it is locally reducible. So the 4-qubit CUPB can be split into two adjoint subsets P and Q, where |P|, |Q| > 0, and P, Q are S or S̄-orthogonal."

This is word for word the step our adjudication flagged in preprint Appendix B after (B1). The journal does not repair it.

## 2. Decision

**Our protocol.** It is in README.md and in VERDICT.md §2–3. The five-qubit sender applies one rank-1 POVM with 23–32 outcomes. The first measurement is orthogonality-preserving. Each outcome keeps at most 2 labels, and those 2 are orthogonal on the receiver's two qubits. Each label stays active in **several** outcomes, so the outcome supports overlap and do not partition the label set.

**Is that first measurement of the restricted kind?** No. Moreover, **no** measurement of that kind exists on either side. A disjoint split P|Q that is orthogonal on side X requires the nonorthogonality graph of Φ on side X to be disconnected. I re-ran `../audit-adjudication/split_check.py` today. On all 21 2|5 cuts, that graph is **connected on the 5-qubit side and on the 2-qubit side**, and the POVM rebuild residual is 3.8e-16. The README reports the same connectivity on all 35 3|4 cuts. I did not re-run that check.

Taking each candidate meaning in turn:

| Reading of the journal's claim | Does our result contradict it? |
|---|---|
| **"Weakly locally indistinguishable" = no disjoint one-side-orthogonal split, possibly iterated.** This is the Definition 10 reading the supplement supports in §1b. | **No.** That property holds for our realization on every 2\|5 cut, since both graphs are connected. It is a combinatorial fact about the array, and the journal's case analysis plausibly proves it. It is **strictly weaker** than LOCC indistinguishability, and our protocol witnesses the strictness: the set is weakly locally indistinguishable and yet perfectly one-way LOCC distinguishable. |
| **The sentences in App. G's proof, read literally.** These say "assume Φ is locally distinguishable [ordinary LOCC, as defined on p. 23] … contradiction". The 3\|4 part says "Φ is locally indistinguishable on system CS or CS̄" (p. 29). | **Yes.** Our 5→2 protocols on all 21 cuts and 4→3 protocols on all 35 cuts are LOCC. The inference "locally reducible ⇒ disjoint split" (p. 23–24) is false, and our protocol is an explicit counterexample to it. |
| **"7-qubit nonlocal" (Definition 8)**, if it means locally irreducible on every bipartition with the standard reducibility notion. Reference [38] is cited for "distinguishability ⇒ reducibility", which suggests the Halder et al. notion. | **Yes, conditionally.** The sender's first measurement is a nontrivial OP measurement: it cannot be trivial, because the receiver's C⁴ cannot hold 11 orthogonal states. So Φ is locally reducible on every 2\|5 and 3\|4 cut. That holds generically too (`../audit-opus/triv_reduce.py`). If Definition 8 instead builds on Definition 10's split notion, there is no contradiction. **I cannot tell which, because Definition 8 is paywalled.** |

**Why (b) and not (a).** The property the theorem names is "weakly" locally indistinguishable. The title switched from the preprint's "local distinguishability" to "weakly local indistinguishability". Every operational use in the supplement is a disjoint split. Together these say the authors retreated to the restricted, split-based property. Our protocol does not touch it.

**Why only provisional.** I have not read Definition 10, Definition 8 or the statement of Theorem 11. The proof text in Appendix G is written as an ordinary-LOCC argument: it assumes local distinguishability and concludes local indistinguishability on p. 29. Two findings would flip the verdict to **(a)**:
1. the main-text Definition 10 equates weak local indistinguishability with LOCC indistinguishability; or
2. Theorem 11(ii) asserts "7-qubit nonlocal" under a Definition 8 built on standard local irreducibility.

To settle it, one person needs to read Definitions 8 and 10 and Theorem 11 in the published PDF.

**Implication for our write-up.** "Contradicts preprint Theorem 3" stands. For the journal, say: *"The journal's weak-indistinguishability claim concerns disjoint orthogonal splits and is consistent with our results. Its proof, however, repeats the preprint's step 'locally distinguishable ⇒ reducible ⇒ disjoint split', which our protocol refutes, and its 3|4 sentence 'Φ is locally indistinguishable' is false for our realization."* Do not say the journal theorem is false until Definitions 8 and 10 have been read.

## 3. Internal inconsistencies in the journal supplement

1. **Double "not" in the closing of Appendix G (p. 29). Confirmed verbatim:**
   > "Hence the set Φ is locally indistinguishable on system CS or CS̄ . So we obtain that the set Φ is not weakly locally indistinguishable in three qubits and four qubits. Hence, since the set Φ is not weakly locally indistinguishable in two (three) qubits and five (four) qubits, we obtain that Φ is 7-qubit nonlocal."

   Both "not"s contradict the sentence before them, p. 26 ("Φ is weakly locally indistinguishable") and the abstract. This is evidently a typo, but as printed the conclusion literally asserts the opposite. Within this paragraph the paper also says "locally indistinguishable" (the LOCC notion) and "weakly locally indistinguishable" as if they were interchangeable. That sloppiness about which notion is meant is the crux of §2.
2. **Case labels do not match (p. 24).** "We consider the number of the elements of the set P in the five following cases (ii.a) - (ii.e)", but the cases are labelled (b.i)–(b.v). (b.ii) also says "it is equivalent to the case of (ii.a)". These labels are left over from the preprint's numbering.
3. **Forward or wrong equation reference (pp. 23–24).** The 2|5 argument writes the states as (G3), |φi⟩ := |ai⟩CS ⊗ |bi, ci⟩CS̄, yet it repeatedly cites "(G11)", which is the 3|4 decomposition |bi, ci, di⟩CS ⊗ |ai⟩CS̄ defined on p. 26.
4. **Non sequitur in case (a) (p. 24).** "it implies max{|P|, |Q|} ≤ 5. We obtain that |P| + |Q| = 10." Neither the bound nor the sum follows as written.
5. **Inconsistent WLOG.** "|P| < |Q|" (p. 24) is followed in (b) by "|P| ≤ |Q|". With 11 elements this is harmless.
6. **Wording slip.** "two adjoint subsets P and Q" (p. 22) is meant as *disjoint*.
7. **Definition gap.** The supplement uses "locally reducible" throughout and gives an equivalence-like rule for it ("If … locally reducible, then … can be splited into two disjoint subsets", p. 23), but never defines it. Under the standard definition (a nontrivial orthogonality-preserving local measurement), that rule is false. Our protocol is a counterexample.
