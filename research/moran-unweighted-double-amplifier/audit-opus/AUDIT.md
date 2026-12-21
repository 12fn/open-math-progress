# Hostile referee audit: "one unweighted graph amplifies both Moran updates"

Auditor: Opus 5.5 (independent re-derivation). Date: 2026-12-21. Offline (no network
except pip), so anything that needs the source paper's text is marked unverified.

## Verdict: **SOUND WITH GAPS**

The **mathematics is sound.** I independently re-derived both first-order
coefficients, the barrier lemma and the certificate check. I also brute-force
tested the barrier lemma itself on small graphs. Every number in README.md/proof.md
that I checked reproduces. The gaps are about **what was answered**, not
correctness. It answers a scout-formulated local question built from a one-clause
research suggestion, not a stated open problem. It says nothing about "fast". The
amplification is microscopic. Novelty and the source quote can't be checked
offline. The Lean build was not re-run by me.

## 1. Exact question (scope)

* The only source text quoted is a clause from the Discussion of Svoboda, Joshi,
  Tkadlec and Chatterjee (arXiv:2401.14914 / PLoS CB 2024): *"A possible approach to
  identify structures that serve as **fast amplifiers in both worlds** would be to
  find unweighted amplifiers"*. README.md admits that this is a clause of a longer
  sentence and that the paper "suggests a research direction". NOTES.md 14:26 also says "not
  this precise quantified open problem". **I could not verify the quote or the rest
  of the sentence offline.**
* What the source points at is **fast** simultaneous amplifiers, with unweighted
  graphs offered as a route. The settled statement comes from
  `scout/CANDIDATE.md`, not from the paper: there exists a connected simple
  unweighted graph beating K_n under both Bd and dB on *some* interval
  1 < r < 1+ε. That is strictly weaker on three axes:
  1. **No speed claim at all.** Fixation/absorption time is never computed or bounded.
     The witness is a 128-vertex near-path, so the absorption time is polynomial but
     certainly not "fast" in any optimized sense.
  2. **The window is microscopic:** r ≤ 1 + 3.03·10⁻⁶. The paper's weighted
     construction (their Theorem 3, per README.md; unverified) works on a macroscopic
     r-window. Nothing here is size-uniform. CONJECTURES/ESCALATION concede that the
     uniform-window version is open and rate it LOW.
  3. It is not "amplifier for all r > 1". Under dB that is impossible anyway for
     large r (Tkadlec et al. 2020 limits), so the local version is the only sensible
     unweighted target. That's fine, but it should be stated as a weak-selection
     ("transient") simultaneous amplifier.
* **Fair characterization:** it is the first explicit, rigorously certified
  *weak-selection/transient* simultaneous Bd+dB amplifier on a simple unweighted
  graph (as far as the authors searched). It is **not** "an answer to the question
  posed by Svoboda et al.". The RESULT headline "Yes. One unweighted graph amplifies
  both Moran updates" oversells this. The body's caveats are honest.

## 2. Near-neutral expansion: independent recomputation

My own code (`indep.py`, written from the model and not reading the authors'
solver) uses discrete-time chains with these neutral update probabilities:
Bd p(v←u)=1/(n d_u) and dB p(v←u)=1/(n d_v). π is the neutral fixation-probability
vector, solved numerically. The source g(x)=∂_s E[Δ π·X] is derived by hand:

* Bd: a_uv = π_v /(n d_u) on edges u→v
* dB: g = (1/n)Σ_v π_v p_v(1−p_v), so a_uw = (1/n)Σ_{v∼u,w} π_v/d_v²

These were checked against a complex-step derivative of the exact one-step drift
on random states (error < 10⁻¹²). Then ρ'(1)=Σ a_ij Z_ij, where Z is the
time-summed neutral pair occupation from the pair recursion Y_{t+1}=MY_t on
16,256 ordered pairs, solved sparsely.

**Validation against exact 2^n brute force** (4th-order finite differences of the
true fixation probability) covered K5, star, path, cycle, lollipop, a 10-vertex mini-witness and 4
random graphs, both rules. The worst error was 1.0·10⁻¹¹ (`validate_small.log`).

**Results on n = 128** (`run128.log`):

| Rule | ρ'_G(1) | ρ'_K128(1) (pair solve / closed form) | advantage | authors' enclosure ×10⁻⁹ |
|---|---|---|---|---|
| Bd | 0.496659119070 | 0.496093750014 / 127/256 | **+5.6537·10⁻⁴** | [565367, 565371] ✔ |
| dB | 0.492382764971 | 0.492187500014 / 126/256 | **+1.9527·10⁻⁴** | [195263, 195267] ✔ |

Both advantages are strictly positive and agree with the authors to all printed
digits. The float error is about 1.4·10⁻¹¹, roughly 10⁷ times smaller than the advantages.

**Sign conventions / the "negative dB derivative" point.** For pure dB on K_N
without self-replacement, ρ'(1) = (N−2)/(2N). That is ≥ 0, and zero only at N = 2.
It is not negative for any N ≥ 2. (Confirmed: K5 gives 0.3 by brute force. Cycle7 gives
5/14, so regular graphs tie K_N at first order under both rules.) What *is* true is that
dB on K_N is below the well-mixed Bd/Moran slope (N−1)/(2N). **This is the load-bearing
convention:**
the claim compares against K_128 under the **same** rule. If someone benchmarks
dB against the classical Moran formula (1−1/r)/(1−1/r^N), the witness's dB slope
0.49238 < 0.49609 and **the dB claim fails**. Same-rule K_N is the standard baseline
(Tkadlec et al. 2020; RESULT says it is Svoboda et al.'s Model definition, pp. 3–4,
which I could not re-read offline). Uniform placement is used. Temperature
initialization would change the numbers and was not examined.

**Novelty/difficulty probe** (`small_census.log`): over all 994 connected graphs on
3–7 vertices (networkx atlas) and 1,084 random sparse graphs on 8–16 vertices, **zero** have
both weak-selection advantages positive. The best atlas case is a regular graph
tying at 0. So the result is not trivially realized by tiny graphs.

## 3. The explicit radius 1 + 1/330000: rigorous, not extrapolated

The radius comes from a quadratic-barrier sub/supermartingale argument, not a Taylor
remainder estimate. I checked each step by hand:

* Optional-stopping lemma: L_s f ≥ 0 with correct boundary values gives ρ ≥ f, and the
  embedded jump chain has the same absorption law as the rate form.
* D_sF = A for Bd. For dB, D_sF = Σ6w_v p_v(1−p_v)/(1+sp_v) ∈ [A/(1+s), A].
* |D_sH| ≤ B·D_sF. For dB this holds because Σ_u q_vu(x_u−p_v)(x_u−x_v) = 6p_v(1−p_v) ≥ 0,
  even though some individual extra rates are negative.
* The e_ij coefficient identity, and the algebra for f_s = (F + sH/(1+(B+1)s))/W
  and g_s = (F + sH/(1−Bs))/W.

**Brute-force test of the lemma itself** (`cert_check.py lemma`, `lemma.log`): on 6 small
graphs, for both rules, both lower (e > 0) and upper (e < 0) tables, and s up to 1, the lower
bound was checked over **all** 2^n states against exact ρ_s. The upper bound was checked
for Bs < 1. There were zero violations.

**Independent exact certificate check** (`cert_check.py cert`, own code, Fractions/ints):
cert/H.txt is symmetric, nonnegative and has a zero diagonal. All off-diagonal
S·e_ij lie in [39, 61] (Bd) and [42, 60] (dB), so all are > 0. The row bounds actually
needed are 64.12 (Bd) and 63.15 (dB), both ≤ 65. m − b = 5.647·10⁻⁴ (Bd) and
1.943·10⁻⁴ (dB). The endpoint margins are exactly the RESULT values,
467840444705813/1267200000000000000 and 11909805199/30960000000000000. The
complete-graph side uses h constant with e = 0 and B_K = 64 ≥ (n−c)/2. **The radius
the certificate supports is s* = 1/329347 (dB-limited), so 1/330000 is inside by only
0.2%.** That's thin but legitimate, because everything is exact rational arithmetic.
The authors' `check.py` also PASSes.

## 4. Sanity values (`sanity.log`)

K_128 is exact (a 1-D chain at 60 digits). For G, "rigorous" means the certified lower
bound and "est." means the two-sided barrier with my ρ'_G and the measured row bounds.

| s = r−1 | rule | ρ_K exact | rigorous ρ_G − ρ_K ≥ | est. ρ_G − ρ_K | s·ρ'-advantage |
|---|---|---|---|---|---|
| 10⁻⁶ | Bd | 0.0078129961039 | 5.22·10⁻¹⁰ | [5.23, 5.87]·10⁻¹⁰ | 5.65·10⁻¹⁰ |
| 10⁻⁶ | dB | 0.0078129921975 | 1.52·10⁻¹⁰ | [1.54, 2.16]·10⁻¹⁰ | 1.95·10⁻¹⁰ |
| 10⁻⁷ | Bd | 0.0078125496095 | 5.60·10⁻¹¹ | [5.61, 5.68]·10⁻¹¹ | 5.65·10⁻¹¹ |
| 10⁻⁷ | dB | 0.0078125492189 | 1.90·10⁻¹¹ | [1.91, 1.97]·10⁻¹¹ | 1.95·10⁻¹¹ |
| 1/330000 | dB | 0.0078139915692 | 1.99·10⁻¹⁰ | [2.1, 7.9]·10⁻¹⁰ | 5.9·10⁻¹⁰ |

The advantages are consistent with first order. The absolute effect is about 10⁻¹⁰.
Monte Carlo is useless at this resolution, and I didn't run it. Against the *exact*
K value the certified dB margin at the endpoint is still 2·10⁻¹⁰, so the true
window is very likely much wider than 1/330000. The barrier over-estimates ρ_K.

## 5. Graph properties (`run128.log`)

The graph has 128 vertices, 129 edges, no loops and no multi-edges. It is connected.
The degree histogram is {1: 1, 2: 124, 3: 3} (degree 3 at hub 0 and attachments 62 and 125),
so the max degree is 3. There are 60 internal vertices per arm. It is identical to the edge
list in check.py and the description in proof.md.

## Issue table

| # | Severity | Issue |
|---|---|---|
| 1 | **Major (framing)** | It answers a scout-reformulated *local existence* question, not a posed open problem. The source asks for **fast** amplifiers in both worlds, with unweighted graphs as a suggested route. Speed is untouched. The headline "answers a question posed by Svoboda et al." overstates it. |
| 2 | Moderate (scope) | The window r ≤ 1+3·10⁻⁶ is graph-specific and microscopic. The slope advantage is 0.11% (Bd) / 0.04% (dB) of baseline, about 10⁻¹⁰ in absolute fixation probability. There is no size-uniform window. |
| 3 | Moderate (convention) | The dB claim holds only against same-rule K_128. It fails against the classical Moran baseline. This needs an explicit sentence in RESULT, with the paper's definition quoted verbatim. |
| 4 | Moderate (unverified) | Source quote, full sentence context and the paper's amplifier definition were not re-checked (offline). Novelty rests on the authors' search. Allen et al. 2020/2021 (weak-selection dB/Bd) and Correia (Zenodo 25261092, clique-ended paths under dB) are close. The prior-art risk is real. |
| 5 | Minor | The certified radius has only 0.2% slack (s* = 1/329347). It is exact and therefore fine, but the "1/330000" constant is tuned, not natural. |
| 6 | Minor | The Lean build (`Moran.interval`) was not rebuilt by me. I inspected the statement and definitions: rates, `fixProb` as a sup of finite-horizon hitting, `Avg` over seeds, K with i ≠ j. They look faithful, and grep shows no `sorry`/extra axioms. The build log is the authors'. |
| 7 | Minor | The survey/102-vertex claim and conjectures were not audited. They are outside the main claim. |

## Verified vs unverified

**Verified independently (own code):**
* graph properties
* Bd and dB first-derivative formulas, validated against exact brute force
* ρ'_G and ρ'_K128 for both rules, with strictly positive advantages
* K_n closed forms (n−1)/(2n) and (n−2)/(2n)
* the barrier lemma, by hand and by exhaustive brute force on small graphs
* the exact certificate (e_ij signs, row bounds, m, endpoint margins)
* the radius derivation, which is rigorous and Taylor-free
* sanity enclosures at 10⁻⁶ and 10⁻⁷
* no small (≤ 7 vertices) simultaneous weak-selection amplifier

**Unverified:**
* the source quote and its context
* the paper's exact amplifier definition (same-rule K_N baseline, uniform placement)
* the Lean rebuild
* the prior-art/novelty search
* the 102-vertex survey and the conjectures

## Significance (honest)

This is a correct, carefully certified small theorem. A 128-vertex subcubic unweighted
graph is a transient simultaneous Bd+dB amplifier on an explicit (tiny) r-window. The
certification method (an exact quadratic barrier with a row-sum bound, giving a
Taylor-free explicit radius) is nice and reusable. But it is a weak-selection
existence result with an effect of about 10⁻¹⁰. It does not deliver the "fast amplifiers
in both worlds" the source is after, and it gives no uniform window. Publishable as
a short note or certified example, framed as a "transient simultaneous amplifier among
unweighted graphs", after a verbatim re-check of the paper's definition and quote and a
proper prior-art pass on Allen et al.'s weak-selection censuses. Don't market it as
settling an open problem from Svoboda et al.

## Reproduce

```sh
cd audit-opus
python3 -m venv .venv && .venv/bin/pip install numpy scipy mpmath networkx
.venv/bin/python validate_small.py   # derivative code vs 2^n brute force
.venv/bin/python run128.py           # graph props + derivatives (≈6 min)
.venv/bin/python cert_check.py lemma cert
.venv/bin/python sanity.py           # needs run128.json
.venv/bin/python small_census.py
```
