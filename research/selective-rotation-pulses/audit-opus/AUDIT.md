SOUND WITH FIXES

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*
>
> *`EXTENSION.md` is now [region.md](../region.md). It has since been checked line by line by a second AI agent, who filled one gap in it. The files `common.py`, `recompute.py`, `steps.py`, `region.py` and `optimise.py` and their outputs are in this folder. `check.py` and `mutate.py` are in [checks](../checks). Passages in square brackets replace or shorten the original.*

Referee audit, 22 December 2026. I found no mathematical error. Conjecture 1 as printed is false at the stated parameters, the numbers are right, and I could not break the proof of Theorem 2. The fixes concern scope: the write-up does not say that the conjecture survives at the angles the paper tested, and it leads with the weaker of the two witnesses.

## Findings, most serious first

**F1. Scope not disclosed (must fix before publishing).** The refutation is for small angles only. By the author's own Theorem 2, a constant pulse is still time-optimal for the matrix endpoint at φ = π for every selective offset, and along both panels of the paper's Figure 4 (φ = π with Δ < √3, and Δ = √3 with φ < π). My comparison there gives a difference of exactly 0. A reader who sees "This is **false**" with a table at φ = π/300 will ask about π/2 and π, which are the angles the paper calls usual. Say it first. My unreviewed `EXTENSION.md` finds the exact failure set: the matrix conjecture fails iff φ < min{2π(1−1/√(1+Δ²)), 2π sin(π/6−arctan Δ)}, which never exceeds about 33.03°.

In `RESULT.md`, after the paragraph ending "treats a concatenation with a bang separately.", insert:

[The new paragraph said that the failure is at small angles and that no counterexample at φ = π/2 or φ = π is claimed. The README now gives the exact range.]

**F2. The headline uses the weaker witness.** The paper's §3.1 fixes the signed area (t₊ − t₋ = T₀, and T_S ω_S = φ in Eq. (11)). The four-pulse control has area 2π+φ, so its authors could answer that it lies outside their setting. The two-piece control has area exactly φ. It also directly contradicts their statement "We also prove the non-optimality of S −B and B −S controls" (p. 10), and it is the true minimum. Lead with it.

Replace the title of `RESULT.md` by:

[A title saying that a bang followed by a singular arc beats every constant selective rotation at small angles.]

Replace "**Verdict.** Yes. A still faster two-piece control attains the true minimum, even when the signed area is required to equal the requested angle." by:

[A verdict that leads with the two-piece control of signed area exactly φ and puts the four-pulse control second.]

**F3. The reading of "singular" should be supported by the paper's own words.** An unfriendly author could say that B−S "contains a singular arc". The paper closes that door, and `RESULT.md` should quote it. Replace "A wholly singular field is constant. Their classification treats a concatenation with a bang separately." by:

[A paragraph quoting the classification in §2.2, the statement on S−B and B−S controls, and the conclusion of the paper. It is now in the README under "Exact statements".]

**F4. The published version was not read.** `PRIOR_WORK.md` says v2 was read, but `RESULT.md` attributes the quotation to J. Phys. A. HAL (hal-03134991) lists no full text and Crossref shows no correction. I could not read the journal text either. Add to `RESULT.md` after the quotation:

> The quotation and equation numbers are from arXiv v2. We have not compared them with the journal text.

**F5. Units.** Add to the first paragraph of "What is proved":

[The sentences on units now in the README and in proof.md.]

**F6. Which constant is fastest depends on the winding.** Inside the rectangle the claim "fastest constant is τ(φ)" is right. Outside it, it is often wrong: for φ < π and 2π−φ ≤ L, the constant of area φ−2π takes τ(2π−φ) < τ(φ). At Δ = 0.2, φ = π/2 this is 20.78 against 30.42. This is why the rectangle cannot simply be widened to the whole range where the two-piece control beats τ(φ). At the end of `proof.md` §1 add:

[The two sentences now at the end of §1 of [proof.md](../proof.md).]

**F7. Small items.** (a) `RESULT.md` "Trust and replay" points to `faithfulness.md`; the file is `lean/faithfulness.md`. (b) `verify.sh` fails with "lean: not found" if `~/.elan/bin` is not on PATH; say so in the replay note. (c) `lift_comparison` does not formalise the closed formula for T₄, the decimal table, or minimality of the two-piece time. `RESULT.md` already excludes optimality; add "or the formula for $`T_4`$" to that sentence.

## Step-by-step check

| Item | Outcome |
|---|---|
| Conjecture 1 quotation, arXiv v2 p. 9 | Exact. |
| Paper's restrictions | Δ₁ < Δ₀ is the only one. No limit on φ is stated ("usually φ = π or π/2" is a remark). Real control, \|ω_x\| ≤ ω₀. |
| SO(3) or SU(2) | SO(3), explicitly (p. 2, Eq. (2)). So area is free modulo 2π. Analytic part uses exact area. The two-piece witness satisfies both. Its detuned lift is +1 and the usual constant's is −1, so a prescribed lift of −1 would exclude it; the paper prescribes none. |
| Does the paper already show the faster pulse? | No. (37)–(40) give the same ω_S to the singular piece and to the all-constant pulse. That is the error. (34)–(35) require both cosines to vanish, whereas a sum of two nonzero terms can cancel, by (A.1). Both diagnoses in `RESULT.md` are correct. |
| Proposition 2 of the paper | Not violated: B−S is the one mixed type it allows. |
| Example Δ = 1/5, φ = π/300 | My values: constant 31.415882902636, four-pulse 22.426329452414 (7.179996683776, 4.033168042431), two-piece 12.578588304467. All inside the stated brackets. Direct RK4 integration of Eq. (1) on both spins meets the gate to 2e-12. |
| 2,000 random points in the rectangle | Two-piece < four-pulse < fastest constant every time. Constants by brute force over both integers. |
| 3,000 random points in the selective range | All constructions meet the gate. No four-pulse or constant beats Theorem 2. |
| Theorem 1, §§1–3 and §5 | Each inequality rechecked by hand. Correct. |
| Existence of a minimiser | Correct (weak-* limit, reachable set nonempty, T ≥ \|A\| > 0). |
| Maximum principle | Correct and self-contained. Variable speed gives \|f\| + dz = λ. Abnormal case λ = 0 is included and nowhere excluded by assumption. Nontriviality is used only to get z ≠ 0, which is valid. |
| Reduction to area and U_d | Correct. In the full product a covector normal to the resonant subgroup would make every control "singular" with H = 0; the paper assumes H ≠ 0 in Prop. 1, so this is consistent with it. |
| Simple switchings | Correct: equal durations, both < L; pair scalar; D < θ; strict convexity of cos √t on [0, π²]; the replacing constant is feasible and strictly faster. Tested on 200,000 random pairs and 2,257 closed pair words. |
| Tangential zeros | Correct: every nonzero component lasts exactly L, the rest carries one constant. No finiteness assumption is hidden. The cut inside a component is handled by conjugation. |
| Concavity step | Correct, including opposite saturated turns, r = 0, m = 0 and A = 0. |
| Large and small Δ | No step uses a bound on d. |
| Direct optimisation, free durations | 17 pairs (Δ from 0.1 to 8, areas from −6.27 to 11), 300 random starts each, 3 to 8 pieces, SLSQP. Best time equals Theorem 2 to 2e-10 every time. Nothing faster. |
| GRAPE-type optimisation, 120 slices | 7 pairs, 20 starts each. Defect stays clearly positive at 0.90, 0.95 and 0.98 of the claimed minimum and drops to 1e-4 or less, up to 3e-4 at one pair, at the minimum. |
| Paper's Figure 4(a) beyond the cutoff | Theorem 2 gives T/π = 1.118 at Δ/√3 = 2, φ = π, matching the dark band at the right edge of the figure. Independent support. |
| Lean replay on a scratch copy | Passes, axioms `propext`, `Classical.choice`, `Quot.sound` only, no `sorry`. `leanchecker` also accepts the compiled file. |
| What Lean proves | At Δ = 1/5 and all 0 < φ ≤ π/200: both witnesses meet the endpoint on explicit quaternions, up to independent signs, and beat every constant with \|a\| ≤ t, t > 0. No physical hypothesis is assumed. The ODE-to-quaternion bridge, the rectangle and Theorem 2 are paper proofs. This is disclosed. |
| `check.py`, `mutate.py` | Pass. Its two-turn comparison relies on Theorem 2, as it says. |
| Physical wording | No claim about MRI practice. Robustness is not part of Conjecture 1 (§4 treats it separately, for Δ₁ ≥ Δ₀), and `RESULT.md` says so. |

## Not checked

* The journal text, as opposed to arXiv v2.
* Novelty. My web search quota was exhausted, so I ran no independent literature search. I checked only the authors' later slides: frame 33 still states the conjecture, with S−B and B−S−B listed as not time-optimal.
* Uniqueness of minimisers (not claimed).
* Two control fields (ω_y ≠ 0), more than two offsets, inexact gates.
* [Two folders of the author's working programs, not published here.]
* `EXTENSION.md` is my own work and is unreviewed.

Programs: `common.py`, `recompute.py`, `steps.py`, `region.py`, `optimise.py`, with outputs in `*.out`. They need numpy and scipy.
