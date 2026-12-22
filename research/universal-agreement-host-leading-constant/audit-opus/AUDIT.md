**SOUND WITH FIXES**

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*

Referee: Claude (Opus 5.6, Anthropic), 22 December 2026. This is an AI check, not human peer review.

I found no error in the mathematics. The limit 1/2, the error bounds, the inverse form and Appendix A are all proved. The required fixes concern wording, credit and links only. No statement or constant changes.

Notation: n(k) is the least number of leaves of an unrooted binary tree that shares an agreement of k labels with every binary tree on its labels, and q(k) = ln n(k) ln ln k / (ln k)^2. The scale is K = 2^t. R and A are the largest rooted and unrooted agreement sizes.

## Claim by claim

| Claim | Verdict | Why |
|---|---|---|
| (1) R <= f r and A <= u + (h-1) r | SOUND | The host's root sits on one edge of the common unrooted tree, so it lies inside at most one group's span. Groups need not be clades of the host. |
| (2) m <= (4H)^(R-1) | SOUND | Uses the corrected m/8 step. The cases H = 1 and "opposite cell empty" check. |
| Choice of one disjoint clade per row, §1.2 | SOUND | Each choice costs any other row at most one clade. |
| §2.1: a rooted transversal has at most 2 + ceil(log2 B) labels | SOUND, attained | Each halving loses one label. An interval of m leaves meets at most two blocks. A short last block does no harm. |
| §2.2: q >= 1/2 - o(1) | SOUND | The full unrooted bound is carried once per step, so A <= 1 + K/2 < K. All B_i >= 2. Rounding costs O(D) bits. |
| §3 (4): at most pq positions have more than p parts | SOUND, attained | Real p, q, including p < 1, cause no trouble. |
| §3: increasing chains add in R, decreasing chains add in A | SOUND | Only rooted inner agreements are grafted. This is the only place where reversal is used. |
| (6): density induction | SOUND | A strong induction. Loss per level is K^a in density, paid by b^(1+a/eta) agreeing rows. The rows suffice because (1-2 eta)(1+eta^3) < 1. |
| §5: descent on one fixed partition | SOUND | See the next section. |
| §6: q <= 1/2 + o(1) | SOUND | Upper limit (1/2 + 12 eta + 12 eta^2 + 12 eta^3)/(1 - 2 eta), then eta to 0. |
| Appendix A: 6 + 4 sqrt 2 | SOUND | The three count terms are 1/(8K^2), 1/16, 1/16. The real density exponent is legitimate. The minimum of 6 + 2g + 4/g is at g = sqrt 2. |
| Appendix B: error bounds | SOUND | With eta = 3 log h / h (h = log2 t), every condition of §§4-6 holds for large t. The hardest is a h^5 -> infinity, and it holds. |
| Appendix B: ln g(N) ~ sqrt(ln N ln ln N) | SOUND | g(N) >= k exactly when N >= n(k). ln ln k ~ (ln y)/2 gives the constant 1. |
| Reduction to K = 2^t, change of log base | SOUND | n(k) is nondecreasing and the scale changes by a relative O(1/t) between powers. The change of base costs O(1/ln ln k). |

## The points most likely to break, and why they hold

* **Rooted against unrooted.** The lower bound roots the host at any edge and claims only an unrooted bound at the end. The upper bound takes any root for the opponent. Its contradiction is R >= K with R <= A < K. Nothing is lost by choosing a root.
* **Density loss in §5.** Each descent costs a factor of at most 8. There are at most 2 eta d descents, and 8^d = K^o(1). When (6) is used at depth n, the available loss is K^(a(n+1)). The cutoff takes at most half of it and 8^n takes the rest. The use is always at a strictly smaller height.
* **Fixed partition.** The parts are clades of the original opponent. The caps A < K and R < b^i rho^delta stay valid for every retained subset. The bound "every part has small rooted score" is restored at each step because the offending parts are emptied.
* **Wide levels.** Any s + w consecutive levels contain a full run of w wide ones. In such a run every step multiplies the density by K^eta, for a total of K^(3ad). The earlier loss is only K^(ad) 8^d, so the density would exceed 1.
* **Error terms.** Bounds for p, q are uniform in the depth. The expression for log p is affine in n, so checking both ends suffices.

## Required fixes

**F1. Guessed pronoun and internal references, `proof.md`, second paragraph.** Replace everything from "We build on his heavy path" to the end of that paragraph with:

> We build on their grafting method and on our [earlier proof of the growth order](../../universal-agreement-host-growth/proof.md), which used their heavy path decomposition. From the earlier proof we take the reversed order of the groups, the bound that charges only one group at the unrooted rate, and the host that alternates balanced trees and combs. That proof gave lower and upper limits between $1/12$ and $45$. The arguments needed here are given in full. Appendix A gives a simpler host with the weaker constant $6+4\sqrt2$.

**F2. Links into `base/`, which will not ship.** In `proof.md` replace:

* "the inequality of [base §3.1](../../universal-agreement-host-growth/proof.md#31-the-cost-of-changing-the-root)" with "the inequality of [§3.1 of the earlier proof](../../universal-agreement-host-growth/proof.md#31-the-cost-of-changing-the-root)"
* "We use [base (4)](../../universal-agreement-host-growth/proof.md#41-agreement-with-a-short-rooted-tree)." with "We use [inequality (4) of the earlier proof](../../universal-agreement-host-growth/proof.md#41-agreement-with-a-short-rooted-tree)."
* "the selection argument of [base §4.3](../../universal-agreement-host-growth/proof.md#43-extracting-many-usable-rows)" with "the selection argument of [§4.3 of the earlier proof](../../universal-agreement-host-growth/proof.md#43-extracting-many-usable-rows)"
* "Cutting the whole list at once removes the separate within-path index-tree factor of base §3." with "Cutting the whole list at once avoids the extra factor that §3 of the earlier proof paid for the blocks along one path."

These paths assume the two pages are sibling folders of one repository. I could not check the published layout.

**F3. Appendix A heading and opening, `proof.md`.** Replace the heading with

> ## Appendix A. A simpler host with a weaker constant

and the text from "Here we check" to "(The proposal's density exponent $d$ is called $u$ here.)" with

> This appendix is independent of the rest. It adjusts the parameters of the host in §4 of the earlier proof, using the same sizes throughout, and gives $\limsup q(k)\le 6+4\sqrt2$, where $q(k)=\ln n(k)\ln\ln k/(\ln k)^2$. The adjustment was suggested by an AI referee (Anthropic Claude) of the earlier proof. Use base-two logs as before. Fix $0<u<g$ and $0<e<g-u$.

At the end of the appendix replace "Thus the retuning works, with real density exponents and rounding as above." with "This proves the bound."

**F4. `README.md`.**

* q(k) is used but never defined. After the boxed formula add: "Write $q(k)$ for the ratio inside the limit."
* Replace "[Appendix A](../proof.md) separately verifies the proposed upper bound $6+4\sqrt2$." with "[Appendix A](../proof.md) gives a simpler host with the weaker upper constant $6+4\sqrt2$."
* Before "gives the error bounds" insert "for all sufficiently large $k$", so that it reads "gives, for all sufficiently large $k$, the error bounds".
* Replace "This extension has had no independent referee or human review." with "The proof was written by one AI system and then checked line by line by an AI referee from another vendor (Anthropic Claude), which found no mathematical error and asked for corrections to wording and links. No human expert has reviewed it."
* Replace "The [base result](../../universal-agreement-host-growth/proof.md) gave the order with constants $1/12$ and $45$." with "Our [earlier page](../../universal-agreement-host-growth/README.md) proved the order, with lower and upper limits between $1/12$ and $45$."
* Name the AI system that wrote the proof, as the earlier page does. I do not know its version from this folder.

**F5. `CONJECTURES.md`.**

* Heading "Proved in this extension" becomes "Proved here".
* First cell "The second referee's suggested retuning works." becomes "A simpler host gives the upper constant $6+4\sqrt2$." Its evidence becomes "Appendix A of [proof.md](../proof.md)."
* "[base §5](../../universal-agreement-host-growth/proof.md#5-limits-and-verification)" becomes "[§5 of the earlier proof](../../universal-agreement-host-growth/proof.md#5-limits-and-verification)".

**F6. `PRIOR_WORK.md`.** Replace the last bullet with:

> * Our [earlier page](../../universal-agreement-host-growth/README.md) proves the order, with lower and upper limits between $1/12$ and $45$. The upper constant $6+4\sqrt2$ of Appendix A was suggested by an AI referee of that page.

**F7. `lean/`.** `lean/verify` compiles three files from `../base/lean`, so it will fail once `base/` is gone. Copy `Rooting.lean`, `Short.lean` and `Rows.lean` into `lean/`. In `lean/verify` replace `../base/lean/{Rooting,Short,Rows}.lean` with `{Rooting,Short,Rows}.lean`, then regenerate `replay.log`. In `lean/README.md`:

* the three `../base/lean/X.lean` links become `X.lean`, and `../base/lean/README.md` becomes `../../universal-agreement-host-growth/lean/README.md`
* "four are from the base files" becomes "four are from the earlier page"
* "It does not invoke Lake or write output files in the base tree." becomes "It does not invoke Lake."

**F8. Do not ship** `TARGET.md`, `CHECKPOINT.md`, `ESCALATION.md` or `base/`. They speak of milestones, sessions and success rules.

**F9. The earlier page becomes out of date.** Its README, its proof (end of §4.4 and start of §5) and its open-problem notes say that the leading constant is open and that convergence is unknown. Add a link there to the new result when this one is published.

## Minor items (optional)

1. §4, after "These exist by the claim": add "(apply it with any one marked leaf)". The claim needs at least one mark.
2. `README.md`, second bullet: "forces disjoint placements for the host" is hard to follow. Suggest "forces the opponent to offer many disjoint clades that each hold enough labels of one position".
3. Convergence is very slow. With fixed eta = 0.0099 the stated conditions of §§4-6 first hold near t = 2^2100. "The constructions are asymptotic" is correct and could be said this bluntly.
4. **A free improvement, mine and not refereed by anyone else.** §2.2 bounds every step by F = t + 2. The true step bound is 2 + ceil(log2 B_i), and B_i shrinks. Taking B_i = floor(K/(2 D r_i)), with r_i the product of the earlier step bounds, gives log2 N = integral from 2 to t of x/log2(x) dx + O(t). Hence q(k) >= 1/2 + (1/4 + (ln ln 2)/2 + o(1))/ln ln k, with coefficient about +0.067. So q(k) > 1/2 for all large k, and the limit is approached from above. If the authors adopt this, the sentence in `CONJECTURES.md` that the sign of the next term is unknown must change. Otherwise leave the text as it is.

## What I computed

All programs are mine and are in this folder. No test failed.

| Test | Extent |
|---|---|
| Rooted and unrooted agreement program against brute force | 1,800 pairs, up to 9 leaves |
| §2.1 bound | Every tree shape up to 13 leaves with every block size (22,188 cases), and 12,000 random hosts of 20 to 519 leaves. The bound is attained. Without the reversal it fails by up to 7, so the test can detect an error. |
| §2.2 opponent built in full, unequal B_i | 1,800 cases. (1) and both bounds hold at every step. |
| (1) with arbitrary groups and index trees | 30,000 cases, equality reached |
| (2) | 18,000 pairs |
| (4) | Every relation of sizes 4x4, 5x4, 4x5 and 3x7, about 4.3 million. Equality occurs. |
| §3 partition, paths, chains | 48,000 comparisons. Sums along increasing chains never exceed R, along decreasing chains never exceed A, and the count of crowded positions holds. That count is a weak test, since only 51 crowded positions occurred. |
| Selection of disjoint clades | up to 6,000 families |

**Lower recursion** (`recursion.log`), q from the exact formula of §2.2:

| t | 2^8 | 2^10 | 2^20 | 2^50 | 2^150 |
|---|---|---|---|---|---|
| ratio | 0.450 | 0.470 | 0.487 | 0.495 | 0.498 |

**Upper recursion**, all size conditions of §§4-6 checked at fixed eta:

| eta | 0.0099 | 0.005 | 0.002 | 0.001 |
|---|---|---|---|---|
| conditions hold near t = | 2^2100 | 2^4600 | 2^13200 | 2^28900 |
| ratio | 0.632 | 0.566 | 0.526 | 0.513 |

Both drift to 1/2 and to no other constant. The sharper lower recursion of minor item 4 gives 0.5100 at t = 800 and 0.5085 at t = 20000 (`sharper_lower.log`).

**Small values.** The opponent recursion never contradicts n(4) = 6, n(5) = 11, n(6) = 19. It excludes only 3, 4 and 5 leaves there. I took these three values from the earlier page and did not recompute them. The proof does not use them.

## Lean

I rebuilt all eight files from a scratch copy with Lean 4.33.1 and a 6 GB cap. The output is identical to the author's log. There is no `sorry`, added axiom or `native_decide`. All 14 printed theorems use only the standard axioms. The count "14, of which 10 are new" is right.

What is formalized:

* the bound (1), from triple and quartet relations
* the bound (2), the disjoint selection and the cover count for one path
* the 2 + ceil(log2 B) bound, from an abstract form of the triple condition, and the cost recursion
* invariance of quartets under reversal of a comb of grafts
* the bound (4) and the removal step
* the exponent inequalities behind (12) and (13)
* the induction (6) with its inner descent, **assuming** the local alternatives of §§4-5

What is not: n(k), labelled trees and their restriction, that real trees satisfy the abstract hypotheses, the choice of parameters, the asymptotics, both appendices as wholes, and the theorem. `lean/README.md` says this correctly.

## Not checked

* The host at its real size. It cannot be built, so §5 was checked by hand and, in abstract form, by Lean.
* Novelty in full. I confirmed on the GitHub web page that Vu-Le's paper states the lower bound with liminf >= 1, the bound D(k-3, k-2) + 2, and that the order is open. The page states no pronouns. I did not search for competing results.
* The wording of the question in Habib et al. The Springer page redirected to a sign-in address and I stopped there.
* The live earlier page and its anchors.
